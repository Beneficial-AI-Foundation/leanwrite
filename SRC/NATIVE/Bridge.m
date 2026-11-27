#import "Bridge.h"
#include <signal.h>
#include <unistd.h>

NSError *LWError(NSString *message) {
    return [NSError errorWithDomain:@"LeanWrite" code:1
                          userInfo:@{NSLocalizedDescriptionKey: message ?: @"Unknown error"}];
}

@implementation LWCore {
    NSTask *_task;
    FILE *_writer;
    FILE *_reader;
}
- (instancetype)initWithExecutable:(NSString *)path error:(NSError **)error {
    self = [super init];
    if (!self) return nil;
    signal(SIGPIPE, SIG_IGN);
    _task = [NSTask new];
    _task.executableURL = [NSURL fileURLWithPath:path];
    NSPipe *input = [NSPipe pipe], *output = [NSPipe pipe];
    _task.standardInput = input;
    _task.standardOutput = output;
    _task.standardError = [NSFileHandle fileHandleWithStandardError];
    if (![_task launchAndReturnError:error]) return nil;
    _writer = fdopen(dup(input.fileHandleForWriting.fileDescriptor), "w");
    _reader = fdopen(dup(output.fileHandleForReading.fileDescriptor), "r");
    if (!_writer || !_reader) {
        if (error) *error = LWError(@"Could not connect to the Lean engine.");
        return nil;
    }
    // The engine receives font metadata, never a native parse of document RTF.
    // Lossless aliases let a bold PostScript face become an editable family
    // plus explicit traits, so turning Bold off changes the saved RTF too.
    if (![self send:@{@"op":@"configureFonts",@"fonts":LWFontCatalog()} error:error]) return nil;
    return self;
}
- (NSDictionary *)send:(NSDictionary *)command error:(NSError **)error {
    NSData *data = [NSJSONSerialization dataWithJSONObject:command options:0 error:error];
    if (!data) return nil;
    if (fwrite(data.bytes, 1, data.length, _writer) != data.length ||
        fputc('\n', _writer) == EOF || fflush(_writer) != 0) {
        if (error) *error = LWError(@"The Lean engine stopped. Your file has not been overwritten.");
        return nil;
    }
    char *line = NULL;
    size_t capacity = 0;
    ssize_t size = getline(&line, &capacity, _reader);
    if (size <= 0) {
        free(line);
        if (error) *error = LWError(@"The Lean engine did not return a response.");
        return nil;
    }
    NSData *reply = [NSData dataWithBytesNoCopy:line length:(NSUInteger)size freeWhenDone:YES];
    id result = [NSJSONSerialization JSONObjectWithData:reply options:0 error:error];
    if (![result isKindOfClass:[NSDictionary class]]) {
        if (error && !*error) *error = LWError(@"Invalid response from the Lean engine.");
        return nil;
    }
    if (![result[@"ok"] boolValue]) {
        if (error) *error = LWError(result[@"error"]);
        return nil;
    }
    return result;
}
- (void)dealloc {
    if (_writer) fclose(_writer);
    if (_reader) fclose(_reader);
    if (_task.running) [_task terminate];
}
@end

NSDictionary *LWFontCatalog(void) {
    static NSDictionary *catalog;
    static dispatch_once_t once;
    dispatch_once(&once, ^{
        NSMutableDictionary *result = [NSMutableDictionary dictionary];
        NSFontManager *manager = [NSFontManager sharedFontManager];
        NSCharacterSet *controls = NSCharacterSet.controlCharacterSet;
        for (NSString *name in [manager.availableFonts sortedArrayUsingSelector:@selector(compare:)]) {
            NSFont *font = [NSFont fontWithName:name size:12];
            NSString *family = font.familyName;
            if (!font || !family || name.length == 0 || family.length == 0 || name.length > 128 || family.length > 128 ||
                [name rangeOfCharacterFromSet:controls].location != NSNotFound ||
                [family rangeOfCharacterFromSet:controls].location != NSNotFound) continue;
            NSFontTraitMask traits = [manager traitsOfFont:font] & (NSBoldFontMask | NSItalicFontMask);
            NSFont *rebuilt = [manager fontWithFamily:family traits:traits weight:5 size:12];
            if (![rebuilt.fontName isEqualToString:font.fontName]) continue;
            if ([name isEqualToString:family] && traits == 0) continue;
            result[name] = @{@"font":family,@"bold":@((BOOL)((traits & NSBoldFontMask) != 0)),@"italic":@((BOOL)((traits & NSItalicFontMask) != 0))};
            if (result.count >= 16384) break;
        }
        catalog = [result copy];
    });
    return catalog;
}

NSUInteger LWScalarIndex(NSString *text, NSUInteger utf16) {
    NSUInteger result = 0, i = 0;
    utf16 = MIN(utf16, text.length);
    while (i < utf16) {
        unichar c = [text characterAtIndex:i++];
        if (CFStringIsSurrogateHighCharacter(c) && i < text.length &&
            CFStringIsSurrogateLowCharacter([text characterAtIndex:i])) i++;
        result++;
    }
    return result;
}
NSUInteger LWUTF16Index(NSString *text, NSUInteger scalar) {
    NSUInteger i = 0, count = 0;
    while (i < text.length && count < scalar) {
        unichar c = [text characterAtIndex:i++];
        if (CFStringIsSurrogateHighCharacter(c) && i < text.length &&
            CFStringIsSurrogateLowCharacter([text characterAtIndex:i])) i++;
        count++;
    }
    return i;
}
NSDictionary *LWAttributes(NSDictionary *style) {
    NSFontTraitMask traits = 0;
    if ([style[@"bold"] boolValue]) traits |= NSBoldFontMask;
    if ([style[@"italic"] boolValue]) traits |= NSItalicFontMask;
    NSString *family = style[@"font"] ?: @"Helvetica";
    CGFloat size = style[@"size"] ? [style[@"size"] doubleValue] / 2.0 : 12;
    NSFont *named = [NSFont fontWithName:family size:size];
    NSFont *font = named ? [[NSFontManager sharedFontManager] convertFont:named toHaveTrait:traits] : nil;
    if (!font) font = [[NSFontManager sharedFontManager] fontWithFamily:family
                     traits:traits weight:5 size:size];
    if (!font) {
        NSFont *base = [NSFont fontWithName:family size:size] ?: [NSFont fontWithName:@"Helvetica" size:size];
        font = [[NSFontManager sharedFontManager] convertFont:base toHaveTrait:traits];
    }
    // A word-processing canvas is white even in dark mode. Automatic ink is
    // black; explicit document colors are never silently contrast-adjusted.
    NSColor *color = [NSColor colorWithSRGBRed:0 green:0 blue:0 alpha:1];
    NSString *hex = style[@"color"];
    if ([hex hasPrefix:@"#"] && hex.length == 7) {
        unsigned int rgb = 0;
        if ([[NSScanner scannerWithString:[hex substringFromIndex:1]] scanHexInt:&rgb]) {
            CGFloat red = ((rgb >> 16) & 255) / 255.0, green = ((rgb >> 8) & 255) / 255.0, blue = (rgb & 255) / 255.0;
            if ([style[@"colorSpace"] isEqualToString:@"generic"]) color = [NSColor colorWithCalibratedRed:red green:green blue:blue alpha:1];
            else color = [NSColor colorWithSRGBRed:red green:green blue:blue alpha:1];
        }
    }
    NSMutableParagraphStyle *paragraph = [NSMutableParagraphStyle new];
    NSString *alignment = style[@"alignment"] ?: @"left";
    paragraph.alignment = [alignment isEqualToString:@"center"] ? NSTextAlignmentCenter :
        [alignment isEqualToString:@"right"] ? NSTextAlignmentRight :
        [alignment isEqualToString:@"justify"] ? NSTextAlignmentJustified : NSTextAlignmentLeft;
    paragraph.headIndent = [style[@"indent"] doubleValue] / 20.0;
    paragraph.firstLineHeadIndent = ([style[@"indent"] doubleValue] + [style[@"firstIndent"] doubleValue]) / 20.0;
    paragraph.tailIndent = -[style[@"rightIndent"] doubleValue] / 20.0;
    paragraph.paragraphSpacingBefore = [style[@"spaceBefore"] doubleValue] / 20.0;
    paragraph.paragraphSpacing = [style[@"spaceAfter"] doubleValue] / 20.0;
    CGFloat spacing = style[@"lineSpacing"] ? [style[@"lineSpacing"] doubleValue] : 240;
    BOOL multiple = style[@"lineMultiple"] ? [style[@"lineMultiple"] boolValue] : YES;
    if (multiple) paragraph.lineHeightMultiple = spacing / 240.0;
    else if (spacing > 0) paragraph.minimumLineHeight = spacing / 20.0;
    return @{NSFontAttributeName:font ?: [NSFont systemFontOfSize:size],
             NSForegroundColorAttributeName:color, NSParagraphStyleAttributeName:paragraph,
             NSUnderlineStyleAttributeName: @([style[@"underline"] boolValue] ? NSUnderlineStyleSingle : 0)};
}
NSAttributedString *LWAttributedDocument(NSDictionary *state) {
    NSMutableAttributedString *result = [[NSMutableAttributedString alloc] initWithString:@""];
    for (NSDictionary *run in state[@"runs"]) {
        [result appendAttributedString:[[NSAttributedString alloc] initWithString:run[@"text"]
                                           attributes:LWAttributes(run[@"style"])]];
    }
    NSString *text=result.string;
    for (NSDictionary *m in state[@"annotations"]) {
        NSUInteger a=LWUTF16Index(text,[m[@"first"] unsignedIntegerValue]);
        NSUInteger b=LWUTF16Index(text,[m[@"last"] unsignedIntegerValue]);
        NSRange range=NSMakeRange(a,b-a);
        NSString *kind=m[@"kind"];
        if ([kind isEqual:@"link"] && range.length) [result addAttribute:NSLinkAttributeName value:m[@"text"] range:range];
        if ([kind isEqual:@"footnote"] && range.length) {
            [result addAttribute:NSBaselineOffsetAttributeName value:@3 range:range];
            [result addAttribute:NSToolTipAttributeName value:m[@"text"] range:range];
        }
        if ([kind isEqual:@"comment"] && range.length) {
            [result addAttribute:NSBackgroundColorAttributeName value:[NSColor colorWithSRGBRed:1 green:0.95 blue:0.65 alpha:1] range:range];
            [result addAttribute:NSToolTipAttributeName value:m[@"text"] range:range];
        }
        if ([kind isEqual:@"image"] && range.length==1) {
            NSData *data=[[NSData alloc] initWithBase64EncodedString:m[@"data"] options:0];
            NSImage *image=[[NSImage alloc] initWithData:data];
            if(image && image.size.height>0 && image.size.width>0) {
                CGFloat width=MIN(480,[m[@"level"] doubleValue]);
                NSSize size=NSMakeSize(width,MIN(600,width*image.size.height/image.size.width));
                image.size=size;
                NSTextAttachment *attachment=[NSTextAttachment new];
                NSTextAttachmentCell *cell=[[NSTextAttachmentCell alloc] initImageCell:image];
                attachment.attachmentCell=cell;
                [cell setAccessibilityLabel:m[@"text"]?:@"Image"];
                [result addAttribute:NSAttachmentAttributeName value:attachment range:range];
                [result addAttribute:NSToolTipAttributeName value:m[@"text"]?:@"Image" range:range];
            }
        }
        if ([kind isEqual:@"table"] && range.length) {
            NSUInteger columns=MAX(1,MIN(20,[m[@"level"] unsignedIntegerValue]));
            NSTextTable *table=[NSTextTable new]; table.numberOfColumns=columns; table.layoutAlgorithm=NSTextTableFixedLayoutAlgorithm;
            [table setValue:100 type:NSTextBlockPercentageValueType forDimension:NSTextBlockWidth];
            NSUInteger start=a, cellIndex=0;
            while(start<b) {
                NSRange line=[text paragraphRangeForRange:NSMakeRange(start,0)];
                line=NSIntersectionRange(line,range);
                if(!line.length) break;
                NSTextTableBlock *block=[[NSTextTableBlock alloc] initWithTable:table startingRow:cellIndex/columns rowSpan:1 startingColumn:cellIndex%columns columnSpan:1];
                [block setWidth:1 type:NSTextBlockAbsoluteValueType forLayer:NSTextBlockBorder];
                [block setBorderColor:NSColor.grayColor];
                [block setWidth:4 type:NSTextBlockAbsoluteValueType forLayer:NSTextBlockPadding];
                NSMutableParagraphStyle *style=[[result attribute:NSParagraphStyleAttributeName atIndex:start effectiveRange:NULL] mutableCopy];
                style.textBlocks=@[block];
                [result addAttribute:NSParagraphStyleAttributeName value:style range:line];
                start=NSMaxRange(line); cellIndex++;
            }
        }
    }
    for(NSDictionary *r in state[@"revisions"]) {
        NSUInteger a=LWUTF16Index(text,[r[@"first"] unsignedIntegerValue]), b=LWUTF16Index(text,[r[@"last"] unsignedIntegerValue]);
        if(b>a) [result addAttribute:NSBackgroundColorAttributeName value:[NSColor colorWithSRGBRed:0.8 green:1 blue:0.8 alpha:1] range:NSMakeRange(a,b-a)];
    }
    return result;
}
BOOL LWReadRTF(NSURL *url, NSString **result, NSError **error) {
    NSNumber *size = nil;
    if (![url getResourceValue:&size forKey:NSURLFileSizeKey error:error]) return NO;
    if (size.unsignedLongLongValue > 2000000) {
        if (error) *error = LWError(@"LeanWrite opens RTF files up to 2 MB.");
        return NO;
    }
    // Bound the read even if the file changes after checking its metadata.
    NSFileHandle *file = [NSFileHandle fileHandleForReadingFromURL:url error:error];
    if (!file) return NO;
    NSData *data = [file readDataUpToLength:2000001 error:error];
    [file closeAndReturnError:NULL];
    if (!data) return NO;
    if (data.length > 2000000) {
        if (error) *error = LWError(@"LeanWrite opens RTF files up to 2 MB.");
        return NO;
    }
    *result = [[NSString alloc] initWithData:data encoding:NSISOLatin1StringEncoding];
    if (!*result && error) *error = LWError(@"Could not decode RTF bytes.");
    return *result != nil;
}
BOOL LWWriteRTF(NSURL *url, NSString *rtf, NSError **error) {
    NSData *data = [rtf dataUsingEncoding:NSASCIIStringEncoding allowLossyConversion:NO];
    if (!data) {
        if (error) *error = LWError(@"The Lean RTF writer returned invalid non-ASCII output.");
        return NO;
    }
    if (data.length > 2000000) {
        if (error) *error = LWError(@"This document's RTF exceeds the limit of 2 MB. Shorten it before saving.");
        return NO;
    }
    // Foundation writes a sibling temporary file, then replaces the destination.
    // Only callers that observe success may mark the Lean snapshot as saved.
    return [data writeToURL:url options:NSDataWritingAtomic error:error];
}

BOOL LWCopySelection(LWCore *core, NSPasteboard *pasteboard, NSError **error) {
    NSDictionary *selection = [core send:@{@"op":@"exportSelection"} error:error];
    if (!selection) return NO;
    NSData *rtf = [selection[@"rtf"] dataUsingEncoding:NSASCIIStringEncoding];
    if (!rtf || ![selection[@"text"] isKindOfClass:NSString.class]) {
        if (error) *error = LWError(@"The Lean engine did not return a clipboard selection.");
        return NO;
    }
    [pasteboard clearContents];
    NSPasteboardItem *item = [NSPasteboardItem new];
    [item setData:rtf forType:NSPasteboardTypeRTF];
    [item setString:selection[@"text"] forType:NSPasteboardTypeString];
    if (![pasteboard writeObjects:@[item]]) {
        if (error) *error = LWError(@"The clipboard could not be written.");
        return NO;
    }
    return YES;
}

NSDictionary *LWPasteCommand(NSPasteboard *pasteboard, BOOL plain, NSUInteger first, NSUInteger last, NSError **error) {
    NSData *rich = plain ? nil : [pasteboard dataForType:NSPasteboardTypeRTF];
    if (rich) {
        if (rich.length > 2000000) {
            if (error) *error = LWError(@"Clipboard RTF exceeds 2 MB. Try Paste and Match Style for plain text.");
            return nil;
        }
        NSString *rtf = [[NSString alloc] initWithData:rich encoding:NSISOLatin1StringEncoding];
        return @{@"op":@"pasteRtf",@"rtf":rtf,@"first":@(first),@"last":@(last)};
    }
    NSString *text = [pasteboard stringForType:NSPasteboardTypeString];
    if (!text) {
        if (error) *error = LWError(@"The clipboard does not contain text or supported RTF.");
        return nil;
    }
    return @{@"op":@"replace",@"text":text,@"first":@(first),@"last":@(last)};
}
