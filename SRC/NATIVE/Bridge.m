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
// One word per line: the list bundled with the application, or the file named
// by LEANWRITE_WORDS (used by tests). Read once.
static NSString *LWSpellingWords(void) {
    static NSString *words; static dispatch_once_t once;
    dispatch_once(&once, ^{
        const char *named = getenv("LEANWRITE_WORDS");
        NSString *path = named ? @(named) : [NSBundle.mainBundle pathForResource:@"words" ofType:@"txt"];
        if (path) words = [NSString stringWithContentsOfFile:path encoding:NSUTF8StringEncoding error:NULL];
    });
    return words;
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
// Give this engine the spelling word list, once, when spelling checks are first
// turned on. Returns the engine's reply (a full view) if the list was sent now.
- (NSDictionary *)loadSpellingWords {
    if (_spellingWordsSent) return nil;
    NSString *words = LWSpellingWords();
    if (!words) return nil;
    NSDictionary *reply = [self send:@{@"op":@"configureDictionary",@"words":words} error:NULL];
    if (reply) _spellingWordsSent = YES;
    return reply;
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

void LWClearSystemSettings(void) {
    static BOOL clearing = NO;
    NSString *domain = NSBundle.mainBundle.bundleIdentifier;
    if (clearing || !domain) return;
    clearing = YES;
    NSUserDefaults *defaults = NSUserDefaults.standardUserDefaults;
    if ([defaults persistentDomainForName:domain].count) [defaults removePersistentDomainForName:domain];
    clearing = NO;
}
// The folder Open and Save panels start in: that of the file last opened or
// saved in this run of the app. It is kept in memory only, never on disk.
static NSURL *LWPanelFolder = nil;
void LWNotePanelFolder(NSURL *file) {
    NSURL *folder = file.isFileURL ? file.URLByDeletingLastPathComponent : nil;
    if (folder) LWPanelFolder = folder;
}
NSModalResponse LWRunPanel(NSSavePanel *panel) {
    if (LWPanelFolder) {
        panel.directoryURL = LWPanelFolder;
        // macOS may still open the panel in the folder it last used for this
        // app, or in Documents; ask again once the panel is on screen.
        // A Save panel has been seen on screen in Documents although it had
        // been given the folder, and asking again only when it reported a
        // different folder did not help. So do not ask it: once it is on screen,
        // send it to the folder above and then to the folder itself, which
        // it cannot mistake for "no change". An Open panel does not need this.
        if (![panel isKindOfClass:NSOpenPanel.class]) {
            NSURL *folder = LWPanelFolder, *above = folder.URLByDeletingLastPathComponent;
            __block NSInteger looks = 0, step = 0;
            NSTimer *insist = [NSTimer timerWithTimeInterval:0.1 repeats:YES block:^(NSTimer *timer){
                if (++looks > 30 || step > 1) { [timer invalidate]; return; }
                if (!panel.visible) return;
                panel.directoryURL = step == 0 ? above : folder;
                step++;
            }];
            [[NSRunLoop mainRunLoop] addTimer:insist forMode:NSRunLoopCommonModes];
        }
    }
    NSModalResponse response = [panel runModal];
    if (response == NSModalResponseOK) {
        // The chosen file's folder; a panel that chose a folder reports that folder itself.
        NSNumber *isFolder = nil; [panel.URL getResourceValue:&isFolder forKey:NSURLIsDirectoryKey error:NULL];
        if (panel.URL && isFolder.boolValue) LWPanelFolder = panel.URL;
        else if (panel.URL) LWNotePanelFolder(panel.URL);
        else if (panel.directoryURL) LWPanelFolder = panel.directoryURL;
    }
    LWClearSystemSettings();
    return response;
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
    NSFont *full = font ?: [NSFont systemFontOfSize:size];
    NSMutableDictionary *attributes = [@{NSFontAttributeName:full,
             NSForegroundColorAttributeName:color, NSParagraphStyleAttributeName:paragraph,
             NSUnderlineStyleAttributeName: @([style[@"underline"] boolValue] ? NSUnderlineStyleSingle : 0)} mutableCopy];
    if ([style[@"strike"] boolValue]) attributes[NSStrikethroughStyleAttributeName] = @(NSUnderlineStyleSingle);
    NSInteger position = [style[@"position"] integerValue];
    if (position == 1 || position == 2) {
        // Superscript and subscript are drawn smaller and shifted. The full-size
        // font is kept beside it for export, where the other application
        // does its own shrinking.
        attributes[NSSuperscriptAttributeName] = @(position == 1 ? 1 : -1);
        attributes[LWFullFontAttributeName] = full;
        attributes[NSFontAttributeName] = [[NSFontManager sharedFontManager] convertFont:full toSize:MAX(1.0,full.pointSize*0.7)];
    }
    NSColor *highlight = LWHighlightColor([style[@"highlight"] integerValue]);
    if (highlight) attributes[NSBackgroundColorAttributeName] = highlight;
    return attributes;
}
NSString *const LWTableRowAttributeName = @"LWTableRow";
NSString *const LWListMarkerAttributeName = @"LWListMarker";
NSString *const LWDeletedTextAttributeName = @"LWDeletedText";
static NSDictionary *LWDeletedAttributes(NSDictionary *around) {
    NSFont *font = around[NSFontAttributeName] ?: [NSFont fontWithName:@"Helvetica" size:12];
    NSColor *red = [NSColor colorWithSRGBRed:0.75 green:0.05 blue:0.05 alpha:1];
    return @{NSFontAttributeName:font,NSForegroundColorAttributeName:red,NSStrikethroughStyleAttributeName:@(NSUnderlineStyleSingle),NSStrikethroughColorAttributeName:red};
}
static BOOL LWIsShownDeletion(NSDictionary *r) {
    return [r[@"first"] isEqual:r[@"last"]] && [r[@"deleted"] isKindOfClass:NSString.class] && [r[@"deleted"] length];
}
// The deleted text of one tracked deletion, with the text of every earlier
// deletion that it ran across put back where it stood inside it.
static NSString *LWDeletedTextWithin(NSDictionary *r, NSDictionary<NSNumber *, NSArray *> *inside) {
    NSString *own = r[@"deleted"];
    NSMutableString *whole = [own mutableCopy];
    // From the end of the text backwards, so that the places already filled do not move.
    NSArray *held = [inside[r[@"id"]] sortedArrayUsingComparator:^NSComparisonResult(NSArray *x, NSArray *y) {
        NSComparisonResult byPlace = [y[1] compare:x[1]];
        return byPlace != NSOrderedSame ? byPlace : [x[0][@"id"] compare:y[0][@"id"]];
    }];
    for (NSArray *entry in held)
        [whole insertString:LWDeletedTextWithin(entry[0],inside) atIndex:LWUTF16Index(own,[entry[1] unsignedIntegerValue])];
    return whole;
}
void LWShowTrackedDeletions(NSMutableAttributedString *result, NSDictionary *state) {
    NSString *text = result.string;
    NSArray<NSDictionary *> *revisions = state[@"revisions"];
    NSMutableDictionary<NSNumber *, NSDictionary *> *byID = [NSMutableDictionary dictionary];
    for (NSDictionary *r in revisions) if (r[@"id"]) byID[r[@"id"]] = r;
    // A deletion that a later deletion ran across is shown inside that one's text.
    NSMutableDictionary<NSNumber *, NSMutableArray *> *inside = [NSMutableDictionary dictionary];
    NSMutableSet *held = [NSMutableSet set];
    for (NSDictionary *r in revisions) {
        if (!LWIsShownDeletion(r) || ![r[@"parked"] isKindOfClass:NSArray.class]) continue;
        for (NSArray *note in [r[@"parked"] reverseObjectEnumerator]) {
            if (![note isKindOfClass:NSArray.class] || note.count != 2) continue;
            NSDictionary *later = byID[note[0]];
            if (!later) continue;                       // that change was accepted
            if (LWIsShownDeletion(later) && [later[@"first"] isEqual:r[@"first"]]) {
                if (!inside[note[0]]) inside[note[0]] = [NSMutableArray array];
                [inside[note[0]] addObject:@[r,note[1]]];
                [held addObject:r[@"id"]];
            }
            break;
        }
    }
    // Of several deletions at one place, the latest removed the text that stood first.
    for (NSDictionary *r in revisions.reverseObjectEnumerator) {
        if (!LWIsShownDeletion(r) || !text.length || [held containsObject:r[@"id"]]) continue;
        NSUInteger at = LWUTF16Index(text,[r[@"first"] unsignedIntegerValue]);
        // Line breaks and pictures are shown by a sign; long text is cut short.
        NSString *shown = [[LWDeletedTextWithin(r,inside) stringByReplacingOccurrencesOfString:@"\n" withString:@"¶"] stringByReplacingOccurrencesOfString:@"\uFFFC" withString:@"▢"];
        if (shown.length > 60) shown = [[shown substringToIndex:[shown rangeOfComposedCharacterSequenceAtIndex:59].location] stringByAppendingString:@"…"];
        // Beside which character? The one before, unless the place is at the start of a line.
        BOOL before = at == 0 || [text characterAtIndex:at-1] == '\n';
        if (before && at >= text.length) continue;   // a last, empty line has no character to carry it
        NSRange holder = [text rangeOfComposedCharacterSequenceAtIndex:before ? at : at-1];
        NSDictionary *around = [result attributesAtIndex:holder.location effectiveRange:NULL];
        NSDictionary *already = around[LWDeletedTextAttributeName];
        if (already && [already[@"before"] boolValue] == before) shown = [already[@"text"] stringByAppendingString:shown];
        CGFloat width = ceil([shown sizeWithAttributes:LWDeletedAttributes(around)].width) + 4;
        CGFloat grown = width - (already && [already[@"before"] boolValue] == before ? [already[@"width"] doubleValue] : 0);
        [result addAttribute:LWDeletedTextAttributeName value:@{@"text":shown,@"width":@(width),@"before":@(before)} range:holder];
        if (!before) {
            [result addAttribute:NSKernAttributeName value:@([around[NSKernAttributeName] doubleValue] + grown) range:holder];
        } else if ([text characterAtIndex:at] != '\n') {
            // At the start of a line with text: move the line's start to the right.
            NSRange paragraph = [text paragraphRangeForRange:NSMakeRange(at,0)];
            NSMutableParagraphStyle *style = [(around[NSParagraphStyleAttributeName] ?: NSParagraphStyle.defaultParagraphStyle) mutableCopy];
            style.firstLineHeadIndent += grown;
            [result addAttribute:NSParagraphStyleAttributeName value:style range:paragraph];
        }
    }
}
NSString *LWDeletedTextShownAt(NSAttributedString *text, NSUInteger at) {
    if (at > 0) { NSDictionary *d = [text attribute:LWDeletedTextAttributeName atIndex:at-1 effectiveRange:NULL]; if (d && ![d[@"before"] boolValue]) return d[@"text"]; }
    if (at < text.length) { NSDictionary *d = [text attribute:LWDeletedTextAttributeName atIndex:at effectiveRange:NULL]; if (d && [d[@"before"] boolValue]) return d[@"text"]; }
    return nil;
}
static NSDictionary *LWMarkerAttributes(NSDictionary *from) {
    NSFont *font = from[LWFullFontAttributeName] ?: from[NSFontAttributeName] ?: [NSFont systemFontOfSize:12];
    return @{NSFontAttributeName:font, NSForegroundColorAttributeName:from[NSForegroundColorAttributeName] ?: NSColor.textColor};
}
@implementation LWListLayoutManager
- (void)drawGlyphsForGlyphRange:(NSRange)glyphs atPoint:(NSPoint)origin {
    [super drawGlyphsForGlyphRange:glyphs atPoint:origin];
    NSTextStorage *storage = self.textStorage;
    NSRange chars = [self characterRangeForGlyphRange:glyphs actualGlyphRange:NULL];
    [storage enumerateAttribute:LWListMarkerAttributeName inRange:chars options:0 usingBlock:^(NSDictionary *marker,NSRange range,BOOL *stop){
        if (!marker) return;
        NSString *text = marker[@"text"];
        NSUInteger glyph = [self glyphIndexForCharacterAtIndex:range.location];
        NSRect line = [self lineFragmentRectForGlyphAtIndex:glyph effectiveRange:NULL];
        NSPoint at = [self locationForGlyphAtIndex:glyph];
        NSDictionary *attributes = LWMarkerAttributes([storage attributesAtIndex:range.location effectiveRange:NULL]);
        NSFont *font = attributes[NSFontAttributeName];
        // The marker ends six points before the paragraph's text, on its baseline.
        CGFloat width = [text sizeWithAttributes:attributes].width;
        [text drawAtPoint:NSMakePoint(origin.x+line.origin.x+at.x-width-6,origin.y+line.origin.y+at.y-font.ascender) withAttributes:attributes];
    }];
    // Text removed by tracked deletions, struck through in the gaps kept for it.
    [storage enumerateAttribute:LWDeletedTextAttributeName inRange:chars options:0 usingBlock:^(NSDictionary *deleted,NSRange range,BOOL *stop){
        if (!deleted) return;
        NSUInteger glyph = [self glyphIndexForCharacterAtIndex:range.location];
        NSRect line = [self lineFragmentRectForGlyphAtIndex:glyph effectiveRange:NULL];
        NSPoint at = [self locationForGlyphAtIndex:glyph];
        NSDictionary *around = [storage attributesAtIndex:range.location effectiveRange:NULL];
        NSDictionary *attributes = LWDeletedAttributes(around);
        NSFont *font = attributes[NSFontAttributeName];
        BOOL before = [deleted[@"before"] boolValue];
        CGFloat width = [deleted[@"width"] doubleValue], x;
        if (before) {
            // In front of the character; an empty line needs no gap.
            BOOL emptyLine = [storage.string characterAtIndex:range.location] == '\n';
            x = emptyLine ? at.x : at.x - width;
        } else {
            // After the character: where its own glyph ends.
            NSMutableDictionary *plain = [around mutableCopy]; [plain removeObjectForKey:NSKernAttributeName];
            x = at.x + [[storage.string substringWithRange:range] sizeWithAttributes:plain].width;
        }
        [deleted[@"text"] drawAtPoint:NSMakePoint(origin.x+line.origin.x+x+2,origin.y+line.origin.y+at.y-font.ascender) withAttributes:attributes];
    }];
    if (self.trailingMarker.length && NSMaxRange(glyphs) >= self.numberOfGlyphs && self.extraLineFragmentTextContainer) {
        NSRect line = self.extraLineFragmentRect;
        NSDictionary *attributes = LWMarkerAttributes(self.trailingAttributes ?: @{});
        NSParagraphStyle *paragraph = self.trailingAttributes[NSParagraphStyleAttributeName];
        CGFloat x = origin.x+line.origin.x+self.extraLineFragmentTextContainer.lineFragmentPadding+paragraph.firstLineHeadIndent;
        CGFloat width = [self.trailingMarker sizeWithAttributes:attributes].width;
        [self.trailingMarker drawAtPoint:NSMakePoint(x-width-6,origin.y+line.origin.y) withAttributes:attributes];
    }
}
@end
NSImage *LWPlacedImage(NSDictionary *m, NSInteger *wrap) {
    if (wrap) *wrap = 0;
    if (![m[@"data"] isKindOfClass:NSString.class]) return nil;
    NSData *data=[[NSData alloc] initWithBase64EncodedString:m[@"data"] options:0];
    NSImage *source=data?[[NSImage alloc] initWithData:data]:nil;
    if (!source || source.size.height<=0 || source.size.width<=0) return nil;
    NSInteger v[6]={0,0,0,0,0,0};
    if ([m[@"options"] isKindOfClass:NSString.class]) {
        NSArray<NSString *> *parts=[m[@"options"] componentsSeparatedByString:@","];
        if (parts.count==6) for (int i=0;i<6;i++) v[i]=parts[i].integerValue;
    }
    if (wrap) *wrap=v[5];
    NSInteger rotation=v[0];
    CGFloat keepWide=(100-v[1]-v[3])/100.0, keepHigh=(100-v[2]-v[4])/100.0;
    if (keepWide<=0 || keepHigh<=0) { keepWide=1; keepHigh=1; v[1]=v[2]=0; }
    // The part of the picture that is kept, in the picture's own coordinates
    // (which count up from the bottom).
    NSRect kept=NSMakeRect(source.size.width*v[1]/100.0, source.size.height*v[4]/100.0, source.size.width*keepWide, source.size.height*keepHigh);
    BOOL turned=(rotation==90 || rotation==270);
    CGFloat width=MIN(480,MAX(1,[m[@"level"] doubleValue]));
    CGFloat shownWide=turned?kept.size.height:kept.size.width, shownHigh=turned?kept.size.width:kept.size.height;
    NSSize size=NSMakeSize(width,MIN(600,width*shownHigh/shownWide));
    if (rotation==0 && v[1]==0 && v[2]==0 && v[3]==0 && v[4]==0) { source.size=size; return source; }
    return [NSImage imageWithSize:size flipped:NO drawingHandler:^BOOL(NSRect area) {
        NSAffineTransform *turn=[NSAffineTransform transform];
        [turn translateXBy:NSMidX(area) yBy:NSMidY(area)];
        [turn rotateByDegrees:-(CGFloat)rotation];
        [turn concat];
        CGFloat w=turned?area.size.height:area.size.width, h=turned?area.size.width:area.size.height;
        [source drawInRect:NSMakeRect(-w/2,-h/2,w,h) fromRect:kept operation:NSCompositingOperationSourceOver fraction:1];
        return YES;
    }];
}
@implementation LWFloatCell
- (NSSize)cellSize { return NSMakeSize(0.01,0.01); }
- (void)drawWithFrame:(NSRect)frame inView:(NSView *)view {}
- (void)drawWithFrame:(NSRect)frame inView:(NSView *)view characterIndex:(NSUInteger)index layoutManager:(NSLayoutManager *)layout {}
@end
NSArray<NSDictionary *> *LWPlaceFloats(NSLayoutManager *layout, NSTextContainer *container) {
    NSTextStorage *storage=layout.textStorage;
    NSMutableArray<NSDictionary *> *anchors=[NSMutableArray array];
    [storage enumerateAttribute:NSAttachmentAttributeName inRange:NSMakeRange(0,storage.length) options:0 usingBlock:^(NSTextAttachment *attachment,NSRange range,BOOL *stop){
        if ([attachment.attachmentCell isKindOfClass:LWFloatCell.class]) [anchors addObject:@{@"index":@(range.location),@"cell":attachment.attachmentCell}];
    }];
    if (container.exclusionPaths.count) container.exclusionPaths=@[];
    NSMutableArray<NSDictionary *> *placed=[NSMutableArray array];
    if (!anchors.count) return placed;
    NSMutableArray<NSBezierPath *> *holes=[NSMutableArray array];
    CGFloat pad=container.lineFragmentPadding, wide=container.containerSize.width, high=container.containerSize.height;
    CGFloat below[3]={0,0,0};
    for (NSDictionary *anchor in anchors) {
        [layout ensureLayoutForTextContainer:container];
        NSRange glyphs=[layout glyphRangeForTextContainer:container];
        NSUInteger index=[anchor[@"index"] unsignedIntegerValue];
        NSUInteger glyph=[layout glyphIndexForCharacterAtIndex:index];
        if (!NSLocationInRange(glyph,glyphs)) continue;
        LWFloatCell *cell=anchor[@"cell"];
        NSSize size=cell.floatImage.size;
        NSInteger side=cell.side==2?2:1;
        NSRect line=[layout lineFragmentRectForGlyphAtIndex:glyph effectiveRange:NULL];
        // Start at the anchor's line, below any earlier image on the same
        // side, and stay inside the page.
        CGFloat y=MAX(NSMinY(line),below[side]);
        if (high<1e6 && y+size.height>high) y=MAX(0,high-size.height);
        CGFloat x=side==2?wide-pad-size.width:pad;
        NSRect rect=NSMakeRect(x,y,size.width,size.height);
        NSRect hole=side==2?NSMakeRect(x-10,y,size.width+10+pad,size.height+4):NSMakeRect(0,y,pad+size.width+10,size.height+4);
        below[side]=NSMaxY(hole);
        [holes addObject:[NSBezierPath bezierPathWithRect:hole]];
        container.exclusionPaths=holes;
        [placed addObject:@{@"image":cell.floatImage,@"rect":[NSValue valueWithRect:rect],@"index":@(index)}];
    }
    [layout ensureLayoutForTextContainer:container];
    return placed;
}
NSAttributedString *LWAttributedDocument(NSDictionary *state) {
    NSMutableAttributedString *result = [[NSMutableAttributedString alloc] initWithString:@""];
    for (NSDictionary *run in state[@"runs"]) {
        [result appendAttributedString:[[NSAttributedString alloc] initWithString:run[@"text"]
                                           attributes:LWAttributes(run[@"style"])]];
    }
    // The document's tab stops, if it has any; after the last one the usual
    // stops every 28 points continue.
    id tabs = state[@"page"][@"tabs"];
    if ([tabs isKindOfClass:NSString.class] && [tabs length]) {
        NSMutableArray<NSTextTab *> *stops = [NSMutableArray array];
        for (NSString *part in [tabs componentsSeparatedByString:@","]) if (part.integerValue > 0)
            [stops addObject:[[NSTextTab alloc] initWithTextAlignment:NSTextAlignmentLeft location:part.integerValue options:@{}]];
        [result enumerateAttribute:NSParagraphStyleAttributeName inRange:NSMakeRange(0,result.length) options:0 usingBlock:^(NSParagraphStyle *style,NSRange range,BOOL *stop){
            NSMutableParagraphStyle *changed = [style mutableCopy] ?: [NSMutableParagraphStyle new];
            changed.tabStops = stops; changed.defaultTabInterval = 28;
            [result addAttribute:NSParagraphStyleAttributeName value:changed range:range];
        }];
    }
    // Bullets and numbers of list items, worked out by the Lean engine.
    for (NSArray *marker in state[@"markers"]) {
        if (![marker isKindOfClass:NSArray.class] || marker.count != 2) continue;
        NSUInteger at = LWUTF16Index(result.string,[marker[0] unsignedIntegerValue]);
        if (at < result.length) [result addAttribute:LWListMarkerAttributeName value:@{@"text":marker[1],@"at":marker[0]} range:NSMakeRange(at,1)];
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
            NSInteger wrap=0;
            NSImage *image=LWPlacedImage(m,&wrap);
            if(image) {
                NSTextAttachment *attachment=[NSTextAttachment new];
                NSTextAttachmentCell *cell;
                if (wrap==1 || wrap==2) {
                    LWFloatCell *anchor=[[LWFloatCell alloc] initImageCell:nil];
                    anchor.floatImage=image; anchor.side=wrap; cell=anchor;
                } else cell=[[NSTextAttachmentCell alloc] initImageCell:image];
                attachment.attachmentCell=cell;
                [cell setAccessibilityLabel:m[@"text"]?:@"Image"];
                [result addAttribute:NSAttachmentAttributeName value:attachment range:range];
                [result addAttribute:NSToolTipAttributeName value:m[@"text"]?:@"Image" range:range];
            }
        }
        if ([kind isEqual:@"table"] && range.length) {
            NSUInteger columns=MAX(1,MIN(20,[m[@"level"] unsignedIntegerValue]));
            // The table's settings: header rows; border width; column widths; one number per cell.
            NSInteger header=0, border=1; NSArray<NSString *> *widths=@[], *cells=@[];
            if ([m[@"options"] isKindOfClass:NSString.class]) {
                NSArray<NSString *> *parts=[m[@"options"] componentsSeparatedByString:@";"];
                if (parts.count==4) {
                    header=parts[0].integerValue; border=MAX(0,MIN(8,parts[1].integerValue));
                    if (parts[2].length) widths=[parts[2] componentsSeparatedByString:@","];
                    if (parts[3].length) cells=[parts[3] componentsSeparatedByString:@","];
                }
            }
            CGFloat (^widthOf)(NSUInteger)=^CGFloat(NSUInteger column){ return widths.count==columns?MAX(1,widths[column].doubleValue):100; };
            CGFloat allWidths=0; for(NSUInteger c=0;c<columns;c++) allWidths+=widthOf(c);
            NSTextTable *table=[NSTextTable new]; table.numberOfColumns=columns; table.layoutAlgorithm=NSTextTableFixedLayoutAlgorithm;
            [table setValue:100 type:NSTextBlockPercentageValueType forDimension:NSTextBlockWidth];
            NSUInteger start=a, cellIndex=0;
            NSTextTableBlock *block=nil;
            while(start<b) {
                NSRange line=[text paragraphRangeForRange:NSMakeRange(start,0)];
                line=NSIntersectionRange(line,range);
                if(!line.length) break;
                NSUInteger column=cellIndex%columns, row=cellIndex/columns;
                NSInteger code=cellIndex<cells.count?cells[cellIndex].integerValue:0;
                // A cell joined to the one on its left shares that cell's box.
                BOOL joined=column>0 && code/10==1 && block!=nil;
                if(!joined) {
                    NSUInteger span=1;
                    while(column+span<columns && cellIndex+span<cells.count && cells[cellIndex+span].integerValue/10==1) span++;
                    CGFloat share=0; for(NSUInteger c=column;c<column+span;c++) share+=widthOf(c);
                    block=[[NSTextTableBlock alloc] initWithTable:table startingRow:row rowSpan:1 startingColumn:column columnSpan:span];
                    [block setWidth:border type:NSTextBlockAbsoluteValueType forLayer:NSTextBlockBorder];
                    [block setBorderColor:NSColor.grayColor];
                    [block setWidth:4 type:NSTextBlockAbsoluteValueType forLayer:NSTextBlockPadding];
                    // A joined cell is as wide as the cells it replaces, with their padding and borders,
                    // so that the cells after it line up with the rows above and below.
                    if(span>1)[block setWidth:4+(span-1)*(8+2*border) type:NSTextBlockAbsoluteValueType forLayer:NSTextBlockPadding edge:NSRectEdgeMaxX];
                    [block setValue:100.0*share/allWidths type:NSTextBlockPercentageValueType forDimension:NSTextBlockWidth];
                    if(code%10>0 && code%10<=7) block.backgroundColor=LWHighlightColor(code%10);
                }
                NSMutableParagraphStyle *style=[[result attribute:NSParagraphStyleAttributeName atIndex:start effectiveRange:NULL] mutableCopy];
                style.textBlocks=@[block];
                // An empty joined cell takes no room of its own.
                if(joined && line.length==1) { style.maximumLineHeight=1; style.paragraphSpacing=0; style.paragraphSpacingBefore=0; }
                [result addAttribute:NSParagraphStyleAttributeName value:style range:line];
                [result addAttribute:LWTableRowAttributeName value:@{@"id":m[@"id"]?:@0,@"row":@(row),@"column":@(column),@"header":@(header)} range:line];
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
    if (size.unsignedLongLongValue > 200000000) {
        if (error) *error = LWError(@"LeanWrite opens RTF files up to 200 MB.");
        return NO;
    }
    // Bound the read even if the file changes after checking its metadata.
    NSFileHandle *file = [NSFileHandle fileHandleForReadingFromURL:url error:error];
    if (!file) return NO;
    NSData *data = [file readDataUpToLength:200000001 error:error];
    [file closeAndReturnError:NULL];
    if (!data) return NO;
    if (data.length > 200000000) {
        if (error) *error = LWError(@"LeanWrite opens RTF files up to 200 MB.");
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
    if (data.length > 200000000) {
        if (error) *error = LWError(@"This document's RTF exceeds the limit of 200 MB. Shorten it before saving.");
        return NO;
    }
    // Foundation writes a sibling temporary file, then replaces the destination.
    // Only callers that observe success may mark the Lean snapshot as saved.
    return [data writeToURL:url options:NSDataWritingAtomic error:error];
}

NSString *const LWStructurePasteboardType = @"org.leanwrite.structure";
NSString *const LWFullFontAttributeName = @"LWFullFont";

// The seven highlight colours, numbered as in the Lean engine (0 is none).
NSArray<NSString *> *LWHighlightNames(void) { return @[@"No Highlight",@"Yellow",@"Green",@"Blue",@"Pink",@"Orange",@"Purple",@"Gray"]; }
static const unsigned LWHighlightRGB[8] = {0,0xffff00,0xa8f0a8,0xa8d8ff,0xffb3d9,0xffd08a,0xd9b3ff,0xd9d9d9};
NSColor *LWHighlightColor(NSInteger index) {
    if (index < 1 || index > 7) return nil;
    unsigned rgb = LWHighlightRGB[index];
    return [NSColor colorWithSRGBRed:((rgb>>16)&255)/255.0 green:((rgb>>8)&255)/255.0 blue:(rgb&255)/255.0 alpha:1];
}
// The highlight nearest to a background colour from another application;
// 0 when there is none or it is white or clear.
NSInteger LWNearestHighlight(NSColor *color) {
    NSColor *c = [color colorUsingColorSpace:NSColorSpace.sRGBColorSpace];
    if (!c || c.alphaComponent < 0.5 || (c.redComponent > 0.97 && c.greenComponent > 0.97 && c.blueComponent > 0.97)) return 0;
    NSInteger best = 1; double distance = 1e9;
    for (NSInteger i = 1; i <= 7; i++) {
        unsigned rgb = LWHighlightRGB[i];
        double dr = c.redComponent-((rgb>>16)&255)/255.0, dg = c.greenComponent-((rgb>>8)&255)/255.0, db = c.blueComponent-(rgb&255)/255.0;
        double d = dr*dr+dg*dg+db*db;
        if (d < distance) { distance = d; best = i; }
    }
    return best;
}

NSDictionary *LWCopySelectionInternal(LWCore *core, NSError **error) {
    // "system":false tells Lean the text stays inside LeanWrite; Lean permits this in Private mode.
    NSDictionary *selection = [core send:@{@"op":@"exportStructured",@"system":@NO} error:error];
    if (!selection) return nil;
    if (![selection[@"rtf"] isKindOfClass:NSString.class] || ![selection[@"text"] isKindOfClass:NSString.class]) {
        if (error) *error = LWError(@"The Lean engine did not return a clipboard selection.");
        return nil;
    }
    return @{@"rtf":selection[@"rtf"],@"text":selection[@"text"],@"marks":[selection[@"marks"] isKindOfClass:NSArray.class] ? selection[@"marks"] : @[]};
}

NSDictionary *LWPasteInternalCommand(NSDictionary *buffer, BOOL plain, NSUInteger first, NSUInteger last) {
    if (plain) return @{@"op":@"replace",@"text":buffer[@"text"],@"first":@(first),@"last":@(last)};
    if ([buffer[@"marks"] count]) return @{@"op":@"pasteStructured",@"rtf":buffer[@"rtf"],@"marks":buffer[@"marks"],@"first":@(first),@"last":@(last)};
    return @{@"op":@"pasteRtf",@"rtf":buffer[@"rtf"],@"first":@(first),@"last":@(last)};
}

BOOL LWCopySelection(LWCore *core, NSPasteboard *pasteboard, NSError **error) {
    // "system":true: Lean refuses this request while Private mode is on.
    // Copy with structure: the text, and the tables, notes, comments, images
    // and other items attached inside the selection. Other applications read
    // the RTF or plain text; LeanWrite windows also read the items.
    NSDictionary *selection = [core send:@{@"op":@"exportStructured",@"system":@YES} error:error];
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
    if ([selection[@"marks"] isKindOfClass:NSArray.class] && [selection[@"marks"] count]) {
        NSData *marks = [NSJSONSerialization dataWithJSONObject:selection[@"marks"] options:0 error:NULL];
        if (marks) [item setData:marks forType:LWStructurePasteboardType];
    }
    if (![pasteboard writeObjects:@[item]]) {
        if (error) *error = LWError(@"The clipboard could not be written.");
        return NO;
    }
    return YES;
}

NSDictionary *LWPasteCommand(NSPasteboard *pasteboard, BOOL plain, NSUInteger first, NSUInteger last, NSError **error) {
    NSData *rich = plain ? nil : [pasteboard dataForType:NSPasteboardTypeRTF];
    if (rich) {
        if (rich.length > 200000000) {
            if (error) *error = LWError(@"Clipboard RTF exceeds 200 MB. Try Paste and Match Style for plain text.");
            return nil;
        }
        NSString *rtf = [[NSString alloc] initWithData:rich encoding:NSISOLatin1StringEncoding];
        NSData *structure = [pasteboard dataForType:LWStructurePasteboardType];
        id marks = structure && structure.length <= 200000000 ? [NSJSONSerialization JSONObjectWithData:structure options:0 error:NULL] : nil;
        if ([marks isKindOfClass:NSArray.class] && [marks count])
            return @{@"op":@"pasteStructured",@"rtf":rtf,@"marks":marks,@"first":@(first),@"last":@(last)};
        return @{@"op":@"pasteRtf",@"rtf":rtf,@"first":@(first),@"last":@(last)};
    }
    NSString *text = [pasteboard stringForType:NSPasteboardTypeString];
    if (!text) {
        if (error) *error = LWError(@"The clipboard does not contain text or supported RTF.");
        return nil;
    }
    return @{@"op":@"replace",@"text":text,@"first":@(first),@"last":@(last)};
}

NSAttributedString *LWAttributedDocumentWithMarkers(NSDictionary *state) {
    NSMutableAttributedString *result = [LWAttributedDocument(state) mutableCopy];
    NSMutableArray<NSArray *> *found = [NSMutableArray array];
    [result enumerateAttribute:LWListMarkerAttributeName inRange:NSMakeRange(0,result.length) options:0 usingBlock:^(NSDictionary *marker,NSRange range,BOOL *stop){
        if (marker) [found addObject:@[@(range.location),marker[@"text"]]];
    }];
    // Last first, so that earlier places stay where they are.
    for (NSArray *entry in found.reverseObjectEnumerator) {
        NSUInteger at = [entry[0] unsignedIntegerValue];
        NSMutableDictionary *attributes = [[result attributesAtIndex:at effectiveRange:NULL] mutableCopy];
        [attributes removeObjectForKey:LWListMarkerAttributeName];
        [attributes removeObjectForKey:NSAttachmentAttributeName];
        [attributes removeObjectForKey:NSLinkAttributeName];
        NSMutableParagraphStyle *paragraph = [attributes[NSParagraphStyleAttributeName] mutableCopy] ?: [NSMutableParagraphStyle new];
        // The marker hangs 18 points to the left of the text, then a tab to the text.
        CGFloat indent = paragraph.headIndent;
        paragraph.firstLineHeadIndent = MAX(0,indent-18);
        paragraph.tabStops = @[[[NSTextTab alloc] initWithTextAlignment:NSTextAlignmentLeft location:indent options:@{}]];
        attributes[NSParagraphStyleAttributeName] = paragraph;
        [result removeAttribute:LWListMarkerAttributeName range:NSMakeRange(at,1)];
        [result insertAttributedString:[[NSAttributedString alloc] initWithString:[entry[1] stringByAppendingString:@"\t"] attributes:attributes] atIndex:at];
        NSRange whole = [result.string paragraphRangeForRange:NSMakeRange(at,0)];
        [result addAttribute:NSParagraphStyleAttributeName value:paragraph range:whole];
    }
    return result;
}
