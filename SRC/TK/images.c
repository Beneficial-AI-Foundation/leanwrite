/* Pictures for the Linux and Windows front end.

   Tk draws PNG and GIF by itself but not JPEG, and it can only shrink a picture by whole
   factors. This file adds two commands:

     lw_image_jpeg PHOTO BYTES WANT
         decode a JPEG into the Tk photo PHOTO. The result may be smaller than the original,
         but never narrower or lower than WANT pixels unless the original is.
     lw_image_place TARGET SOURCE WIDTH HEIGHT ROTATION LEFT TOP RIGHT BOTTOM
         draw SOURCE into TARGET at WIDTH x HEIGHT pixels after cutting LEFT, TOP, RIGHT and
         BOTTOM per cent off its sides and turning it ROTATION degrees clockwise (0, 90, 180
         or 270). These are the settings the Lean engine stores with an image.

   The JPEG decoder is libjpeg-turbo (linked statically) on Linux and the Windows Imaging
   Component, which is part of Windows, on Windows. */
#include <tcl.h>
#include <tk.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define LW_MAX_SIDE 12000   /* the same limit as the macOS app */

static int put_rgba(Tcl_Interp *ip, const char *name, unsigned char *pixels, int width, int height) {
    Tk_PhotoHandle photo = Tk_FindPhoto(ip, name);
    if (!photo) { Tcl_SetObjResult(ip, Tcl_ObjPrintf("no such image: %s", name)); return TCL_ERROR; }
    Tk_PhotoImageBlock block = { pixels, width, height, width * 4, 4, {0, 1, 2, 3} };
    if (Tk_PhotoSetSize(ip, photo, width, height) != TCL_OK) return TCL_ERROR;
    return Tk_PhotoPutBlock(ip, photo, &block, 0, 0, width, height, TK_PHOTO_COMPOSITE_SET);
}

/* ---- JPEG ------------------------------------------------------------------------- */

/* Each version returns malloc'ed RGBA pixels, or NULL with a message. */
#ifndef _WIN32
#include <jpeglib.h>
#include <setjmp.h>

typedef struct { struct jpeg_error_mgr base; jmp_buf back; } Failure;
static void jpeg_fail(j_common_ptr info) { longjmp(((Failure *)info->err)->back, 1); }
static void jpeg_quiet(j_common_ptr info) { (void)info; }

static unsigned char *decode_jpeg(const unsigned char *data, size_t size, int want, int *width, int *height, const char **message) {
    struct jpeg_decompress_struct info;
    Failure failure;
    unsigned char *volatile pixels = NULL;
    unsigned char *volatile row = NULL;
    info.err = jpeg_std_error(&failure.base);
    failure.base.error_exit = jpeg_fail;
    failure.base.output_message = jpeg_quiet;
    *message = "the JPEG image cannot be read";
    if (setjmp(failure.back)) {
        jpeg_destroy_decompress(&info);
        free(pixels);
        free(row);
        return NULL;
    }
    jpeg_create_decompress(&info);
    jpeg_mem_src(&info, data, (unsigned long)size);
    jpeg_read_header(&info, TRUE);
    if (info.image_width > LW_MAX_SIDE || info.image_height > LW_MAX_SIDE) {
        *message = "the image is larger than 12000 pixels";
        longjmp(failure.back, 1);
    }
    int smaller = (int)(info.image_width < info.image_height ? info.image_width : info.image_height);
    info.scale_num = 1;
    info.scale_denom = 1;
    while (info.scale_denom < 8 && smaller / (int)(info.scale_denom * 2) >= want) info.scale_denom *= 2;
    int cmyk = info.jpeg_color_space == JCS_CMYK || info.jpeg_color_space == JCS_YCCK;
    info.out_color_space = cmyk ? JCS_CMYK : JCS_RGB;
    jpeg_start_decompress(&info);
    *width = (int)info.output_width;
    *height = (int)info.output_height;
    int channels = info.output_components;
    pixels = malloc((size_t)*width * (size_t)*height * 4);
    row = malloc((size_t)*width * (size_t)channels);
    if (!pixels || !row) { *message = "not enough memory for the image"; longjmp(failure.back, 1); }
    while (info.output_scanline < info.output_height) {
        unsigned char *out = pixels + (size_t)info.output_scanline * (size_t)*width * 4, *in = row;
        JSAMPROW rows[1] = { row };
        jpeg_read_scanlines(&info, rows, 1);
        for (int x = 0; x < *width; x++, in += channels, out += 4) {
            if (cmyk) {
                /* Adobe stores inverted values: 255 is no ink. */
                for (int i = 0; i < 3; i++)
                    out[i] = (unsigned char)(info.saw_Adobe_marker ? in[i] * in[3] / 255 : (255 - in[i]) * (255 - in[3]) / 255);
            } else { out[0] = in[0]; out[1] = in[1]; out[2] = in[2]; }
            out[3] = 255;
        }
    }
    jpeg_finish_decompress(&info);
    jpeg_destroy_decompress(&info);
    free(row);
    return pixels;
}
#else
#define WIN32_LEAN_AND_MEAN
#define COBJMACROS
#define INITGUID
#include <windows.h>
#include <objbase.h>
#include <wincodec.h>

static unsigned char *decode_jpeg(const unsigned char *data, size_t size, int want, int *width, int *height, const char **message) {
    IWICImagingFactory *factory = NULL;
    IWICStream *stream = NULL;
    IWICBitmapDecoder *decoder = NULL;
    IWICBitmapFrameDecode *frame = NULL;
    IWICBitmapScaler *scaler = NULL;
    IWICFormatConverter *converter = NULL;
    unsigned char *pixels = NULL;
    UINT w = 0, h = 0;
    int good = 0;
    *message = "the JPEG image cannot be read";
    HRESULT started = CoInitializeEx(NULL, COINIT_APARTMENTTHREADED);
    if (SUCCEEDED(CoCreateInstance(&CLSID_WICImagingFactory, NULL, CLSCTX_INPROC_SERVER, &IID_IWICImagingFactory, (void **)&factory))
        && SUCCEEDED(IWICImagingFactory_CreateStream(factory, &stream))
        && SUCCEEDED(IWICStream_InitializeFromMemory(stream, (BYTE *)data, (DWORD)size))
        && SUCCEEDED(IWICImagingFactory_CreateDecoderFromStream(factory, (IStream *)stream, NULL, WICDecodeMetadataCacheOnDemand, &decoder))
        && SUCCEEDED(IWICBitmapDecoder_GetFrame(decoder, 0, &frame))
        && SUCCEEDED(IWICBitmapFrameDecode_GetSize(frame, &w, &h)) && w > 0 && h > 0) {
        if (w > LW_MAX_SIDE || h > LW_MAX_SIDE) *message = "the image is larger than 12000 pixels";
        else {
            UINT smaller = w < h ? w : h, divide = 1;
            while (divide < 8 && smaller / (divide * 2) >= (UINT)want) divide *= 2;
            UINT sw = w / divide, sh = h / divide;
            if (SUCCEEDED(IWICImagingFactory_CreateBitmapScaler(factory, &scaler))
                && SUCCEEDED(IWICBitmapScaler_Initialize(scaler, (IWICBitmapSource *)frame, sw, sh, WICBitmapInterpolationModeFant))
                && SUCCEEDED(IWICImagingFactory_CreateFormatConverter(factory, &converter))
                && SUCCEEDED(IWICFormatConverter_Initialize(converter, (IWICBitmapSource *)scaler, &GUID_WICPixelFormat32bppRGBA,
                                                           WICBitmapDitherTypeNone, NULL, 0.0, WICBitmapPaletteTypeCustom))) {
                pixels = malloc((size_t)sw * sh * 4);
                if (!pixels) *message = "not enough memory for the image";
                else if (SUCCEEDED(IWICFormatConverter_CopyPixels(converter, NULL, sw * 4, sw * sh * 4, pixels))) {
                    *width = (int)sw;
                    *height = (int)sh;
                    good = 1;
                }
            }
        }
    }
    if (converter) IWICFormatConverter_Release(converter);
    if (scaler) IWICBitmapScaler_Release(scaler);
    if (frame) IWICBitmapFrameDecode_Release(frame);
    if (decoder) IWICBitmapDecoder_Release(decoder);
    if (stream) IWICStream_Release(stream);
    if (factory) IWICImagingFactory_Release(factory);
    if (SUCCEEDED(started)) CoUninitialize();
    if (!good) { free(pixels); return NULL; }
    return pixels;
}
#endif

static int jpeg_cmd(void *unused, Tcl_Interp *ip, Tcl_Size argc, Tcl_Obj *const argv[]) {
    (void)unused;
    if (argc != 4) { Tcl_WrongNumArgs(ip, 1, argv, "photo bytes want"); return TCL_ERROR; }
    Tcl_Size size;
    int want, width = 0, height = 0;
    const unsigned char *data = Tcl_GetBytesFromObj(ip, argv[2], &size);
    if (!data || Tcl_GetIntFromObj(ip, argv[3], &want) != TCL_OK) return TCL_ERROR;
    if (want < 1) want = 1;
    const char *message = NULL;
    unsigned char *pixels = decode_jpeg(data, (size_t)size, want, &width, &height, &message);
    if (!pixels) { Tcl_SetObjResult(ip, Tcl_NewStringObj(message, -1)); return TCL_ERROR; }
    int code = put_rgba(ip, Tcl_GetString(argv[1]), pixels, width, height);
    free(pixels);
    return code;
}

/* ---- Size, crop and rotation ------------------------------------------------------- */

/* The part a..b (0 to 1) of a side that keeps n pixels from pixel `from`. */
static void span(double a, double b, double from, double n, int limit, int *first, int *last) {
    if (a > b) { double t = a; a = b; b = t; }
    int i = (int)(from + a * n + 1e-6), j = (int)(from + b * n + 0.999999);
    if (i < 0) i = 0;
    if (i >= limit) i = limit - 1;
    if (j > limit) j = limit;
    if (j <= i) j = i + 1;
    *first = i;
    *last = j;
}

static int place_cmd(void *unused, Tcl_Interp *ip, Tcl_Size argc, Tcl_Obj *const argv[]) {
    (void)unused;
    if (argc != 10) { Tcl_WrongNumArgs(ip, 1, argv, "target source width height rotation left top right bottom"); return TCL_ERROR; }
    int v[7];
    for (int i = 0; i < 7; i++) if (Tcl_GetIntFromObj(ip, argv[3 + i], &v[i]) != TCL_OK) return TCL_ERROR;
    int width = v[0], height = v[1], rotation = v[2], left = v[3], top = v[4], right = v[5], bottom = v[6];
    if (width < 1 || height < 1 || width > LW_MAX_SIDE || height > LW_MAX_SIDE || left < 0 || top < 0 || right < 0 || bottom < 0
        || left + right > 99 || top + bottom > 99 || (rotation != 0 && rotation != 90 && rotation != 180 && rotation != 270)) {
        Tcl_SetObjResult(ip, Tcl_NewStringObj("invalid image settings", -1));
        return TCL_ERROR;
    }
    Tk_PhotoHandle source = Tk_FindPhoto(ip, Tcl_GetString(argv[2]));
    Tk_PhotoImageBlock in;
    if (!source || !Tk_PhotoGetImage(source, &in) || in.width < 1 || in.height < 1) {
        Tcl_SetObjResult(ip, Tcl_NewStringObj("empty source image", -1));
        return TCL_ERROR;
    }
    unsigned char *pixels = malloc((size_t)width * (size_t)height * 4);
    if (!pixels) { Tcl_SetObjResult(ip, Tcl_NewStringObj("not enough memory for the image", -1)); return TCL_ERROR; }
    double x0 = in.width * left / 100.0, y0 = in.height * top / 100.0;
    double wide = in.width * (100 - left - right) / 100.0, high = in.height * (100 - top - bottom) / 100.0;
    unsigned char *out = pixels;
    for (int y = 0; y < height; y++) for (int x = 0; x < width; x++, out += 4) {
        double a = (double)x / width, b = (double)(x + 1) / width, c = (double)y / height, d = (double)(y + 1) / height;
        double u0, u1, w0, w1;
        switch (rotation) {
        case 90: u0 = c; u1 = d; w0 = 1 - b; w1 = 1 - a; break;
        case 180: u0 = 1 - b; u1 = 1 - a; w0 = 1 - d; w1 = 1 - c; break;
        case 270: u0 = 1 - d; u1 = 1 - c; w0 = a; w1 = b; break;
        default: u0 = a; u1 = b; w0 = c; w1 = d;
        }
        int i0, i1, j0, j1;
        span(u0, u1, x0, wide, in.width, &i0, &i1);
        span(w0, w1, y0, high, in.height, &j0, &j1);
        /* The average of the source pixels under this one, weighted by how opaque they are. */
        unsigned long long sum[3] = {0, 0, 0}, alpha = 0, count = 0;
        for (int j = j0; j < j1; j++) for (int i = i0; i < i1; i++) {
            const unsigned char *p = in.pixelPtr + (size_t)j * (size_t)in.pitch + (size_t)i * (size_t)in.pixelSize;
            unsigned opaque = in.offset[3] >= 0 && in.offset[3] < in.pixelSize ? p[in.offset[3]] : 255;
            for (int k = 0; k < 3; k++) sum[k] += (unsigned long long)p[in.offset[k]] * opaque;
            alpha += opaque;
            count++;
        }
        for (int k = 0; k < 3; k++) out[k] = (unsigned char)(alpha ? (sum[k] + alpha / 2) / alpha : 0);
        out[3] = (unsigned char)((alpha + count / 2) / count);
    }
    int code = put_rgba(ip, Tcl_GetString(argv[1]), pixels, width, height);
    free(pixels);
    return code;
}

void lw_images_init(Tcl_Interp *ip) {
    Tcl_CreateObjCommand2(ip, "lw_image_jpeg", jpeg_cmd, NULL, NULL);
    Tcl_CreateObjCommand2(ip, "lw_image_place", place_cmd, NULL, NULL);
}
