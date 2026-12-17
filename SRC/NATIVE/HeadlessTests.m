#import "Bridge.h"

// Deterministic fixture for the actual clipboard adapter. This avoids touching
// the user's clipboard and does not require the system pasteboard service.
@interface LWTestPasteboard : NSObject
@property NSMutableDictionary<NSPasteboardType, NSData *> *items;
@end
@implementation LWTestPasteboard
- (instancetype)init { self = [super init]; if (self) self.items = [NSMutableDictionary dictionary]; return self; }
- (NSInteger)clearContents { [self.items removeAllObjects]; return 1; }
- (BOOL)writeObjects:(NSArray<id<NSPasteboardWriting>> *)objects {
    for (NSPasteboardItem *item in objects) for (NSPasteboardType type in item.types)
        self.items[type] = [item dataForType:type];
    return YES;
}
- (NSData *)dataForType:(NSPasteboardType)type { return self.items[type]; }
- (NSString *)stringForType:(NSPasteboardType)type {
    return [[NSString alloc] initWithData:self.items[type] encoding:NSUTF8StringEncoding];
}
@end

static NSUInteger checks;
static void check(BOOL value, NSString *name) {
    if (!value) { fprintf(stderr, "FAIL: %s\n", name.UTF8String); exit(1); }
    printf("PASS: %s\n", name.UTF8String);
    checks++;
}
static NSDictionary *requestCore(LWCore *core, NSDictionary *command) {
    NSError *error = nil;
    NSDictionary *reply = [core send:command error:&error];
    if (!reply) { fprintf(stderr, "FAIL: %s\n", error.localizedDescription.UTF8String); exit(1); }
    return reply;
}
int main(int argc, const char *argv[]) {
    @autoreleasepool {
        if (argc != 3) return 2;
        NSError *error = nil;
        LWCore *core = [[LWCore alloc] initWithExecutable:[NSString stringWithUTF8String:argv[1]] error:&error];
        if (!core) fprintf(stderr,"Engine startup error: %s\n",error.localizedDescription.UTF8String);
        check(core != nil, @"native bridge launches compiled Lean core");
        NSURL *dir = [NSURL fileURLWithPath:[NSString stringWithUTF8String:argv[2]] isDirectory:YES];
        check([[NSFileManager defaultManager] createDirectoryAtURL:dir withIntermediateDirectories:YES attributes:nil error:&error], @"create test directory");
        NSString *text = @"Hello, café 😀 世界!\nTab:\there. {}\\";
        NSDictionary *state = requestCore(core, @{@"op":@"replace",@"first":@0,@"last":@0,@"text":text});
        check([state[@"dirty"] boolValue], @"native bridge receives modified state");
        requestCore(core, @{@"op":@"select",@"first":@0,@"last":@5});
        requestCore(core, @{@"op":@"format",@"kind":@"bold"});
        requestCore(core, @{@"op":@"format",@"kind":@"italic"});
        state = requestCore(core, @{@"op":@"format",@"kind":@"underline"});
        NSAttributedString *rendered = LWAttributedDocument(state);
        check([rendered.string isEqualToString:text], @"native attributed text matches Lean document");
        check([[rendered attribute:NSUnderlineStyleAttributeName atIndex:0 effectiveRange:NULL] intValue] == 1, @"native renderer applies underline");
        NSFont *font = [rendered attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        check(([[NSFontManager sharedFontManager] traitsOfFont:font] & (NSBoldFontMask | NSItalicFontMask)) == (NSBoldFontMask | NSItalicFontMask), @"native renderer applies bold and italic");
        NSString *rtf = requestCore(core, @{@"op":@"export"})[@"rtf"];
        NSURL *file = [dir URLByAppendingPathComponent:@"roundtrip.rtf"];
        check(LWWriteRTF(file, rtf, &error), @"atomic save succeeds");
        check(![requestCore(core,@{@"op":@"saved"})[@"dirty"] boolValue], @"successful save acknowledged to Lean");
        NSData *bytes = [NSData dataWithContentsOfURL:file];
        NSAttributedString *apple = [[NSAttributedString alloc] initWithRTF:bytes documentAttributes:NULL];
        check([apple.string isEqualToString:text], @"Apple RTF reader preserves Unicode, paragraphs, tabs, escaping");
        font = [apple attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        check(([[NSFontManager sharedFontManager] traitsOfFont:font] & (NSBoldFontMask | NSItalicFontMask)) == (NSBoldFontMask | NSItalicFontMask), @"Apple RTF reader preserves bold and italic");
        check([[apple attribute:NSUnderlineStyleAttributeName atIndex:0 effectiveRange:NULL] intValue] == 1, @"Apple RTF reader preserves underline");
        check([[apple attribute:NSUnderlineStyleAttributeName atIndex:6 effectiveRange:NULL] intValue] == 0, @"Apple RTF reader observes formatting reset");
        NSString *loaded = nil;
        check(LWReadRTF(file, &loaded, &error), @"native byte-preserving RTF read succeeds");
        requestCore(core, @{@"op":@"new"});
        NSDictionary *opened = requestCore(core, @{@"op":@"open",@"rtf":loaded});
        check([LWAttributedDocument(opened) isEqualToAttributedString:rendered], @"save and reopen preserve all supported attributes");
        requestCore(core, @{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"Changed "});
        NSString *changedRTF = requestCore(core,@{@"op":@"export"})[@"rtf"];
        error = nil;
        check(!LWWriteRTF(dir, changedRTF, &error) && error != nil, @"directory destination rejects save");
        check([requestCore(core,@{@"op":@"state"})[@"dirty"] boolValue], @"failed save leaves document modified");
        check([[NSData dataWithContentsOfURL:file] isEqualToData:bytes], @"failed save preserves original file");
        NSURL *badChild = [file URLByAppendingPathComponent:@"child.rtf"];
        error = nil;
        check(!LWWriteRTF(badChild, changedRTF, &error), @"invalid parent rejects save");
        check([[NSData dataWithContentsOfURL:file] isEqualToData:bytes], @"invalid-parent failure preserves original bytes");
        NSURL *protectedDir = [dir URLByAppendingPathComponent:@"protected" isDirectory:YES];
        [[NSFileManager defaultManager] createDirectoryAtURL:protectedDir withIntermediateDirectories:YES attributes:nil error:NULL];
        NSURL *protectedFile = [protectedDir URLByAppendingPathComponent:@"original.rtf"];
        [bytes writeToURL:protectedFile atomically:YES];
        [[NSFileManager defaultManager] setAttributes:@{NSFilePosixPermissions:@0500} ofItemAtPath:protectedDir.path error:NULL];
        @try {
            error = nil;
            check(!LWWriteRTF(protectedFile, changedRTF, &error) && error != nil, @"permission-denied overwrite fails at original destination");
            check([[NSData dataWithContentsOfURL:protectedFile] isEqualToData:bytes], @"permission-denied overwrite leaves original bytes intact");
        } @finally {
            [[NSFileManager defaultManager] setAttributes:@{NSFilePosixPermissions:@0700} ofItemAtPath:protectedDir.path error:NULL];
        }
        check(LWWriteRTF(file, changedRTF, &error), @"atomic overwrite succeeds");
        check(![[NSData dataWithContentsOfURL:file] isEqualToData:bytes], @"successful overwrite contains the new document");
        NSString *tooLarge = [@"x" stringByPaddingToLength:200000001 withString:@"x" startingAtIndex:0];
        NSData *before = [NSData dataWithContentsOfURL:file];
        check(!LWWriteRTF(file, tooLarge, &error) && [[NSData dataWithContentsOfURL:file] isEqualToData:before], @"oversized export rejected before touching destination");
        NSURL *largeFile = [dir URLByAppendingPathComponent:@"large.rtf"];
        [tooLarge writeToURL:largeFile atomically:YES encoding:NSASCIIStringEncoding error:NULL];
        check(!LWReadRTF(largeFile, &loaded, &error), @"oversized file rejected by native reader");
        NSMutableDictionary *externalAttributes = [LWAttributes(@{@"bold":@YES,@"italic":@NO,@"underline":@YES}) mutableCopy];
        [externalAttributes removeObjectForKey:NSForegroundColorAttributeName];
        NSMutableParagraphStyle *paragraph = [NSMutableParagraphStyle new];
        paragraph.tabStops = @[];
        externalAttributes[NSParagraphStyleAttributeName] = paragraph;
        NSAttributedString *external = [[NSAttributedString alloc] initWithString:@"From Cocoa: café 😀"
            attributes:externalAttributes];
        NSData *externalRTF = [external RTFFromRange:NSMakeRange(0, external.length) documentAttributes:@{}];
        [externalRTF writeToURL:[dir URLByAppendingPathComponent:@"cocoa.rtf"] atomically:YES];
        opened = requestCore(core, @{@"op":@"open",@"rtf":[[NSString alloc] initWithData:externalRTF encoding:NSISOLatin1StringEncoding]});
        check([LWAttributedDocument(opened).string isEqualToString:external.string] &&
              [opened[@"runs"][0][@"style"][@"bold"] boolValue] &&
              [opened[@"runs"][0][@"style"][@"underline"] boolValue], @"Lean imports independently generated Cocoa RTF with formatting");
        NSAttributedString *defaults = [[NSAttributedString alloc] initWithString:@"Default tabs:\tblack text 😀"
            attributes:LWAttributes(@{@"bold":@NO,@"italic":@YES,@"underline":@YES})];
        NSData *defaultRTF = [defaults RTFFromRange:NSMakeRange(0, defaults.length) documentAttributes:@{}];
        opened = requestCore(core, @{@"op":@"open", @"rtf":[[NSString alloc] initWithData:defaultRTF encoding:NSISOLatin1StringEncoding]});
        NSAttributedString *defaultImported = LWAttributedDocument(opened);
        NSFont *defaultImportedFont = [defaultImported attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        NSColor *defaultImportedColor = [[defaultImported attribute:NSForegroundColorAttributeName atIndex:0 effectiveRange:NULL] colorUsingColorSpace:NSColorSpace.sRGBColorSpace];
        check([defaultImported.string isEqualToString:defaults.string] &&
              ([[NSFontManager sharedFontManager] traitsOfFont:defaultImportedFont] & NSItalicFontMask) != 0 &&
              [[defaultImported attribute:NSUnderlineStyleAttributeName atIndex:0 effectiveRange:NULL] intValue] == 1 &&
              defaultImportedColor.redComponent < 0.01 && defaultImportedColor.greenComponent < 0.01 && defaultImportedColor.blueComponent < 0.01,
              @"ordinary Cocoa default tabs and explicit black colors import faithfully");
        NSDictionary *beforeBadOpen = requestCore(core, @{@"op":@"state"});
        error = nil;
        check([core send:@{@"op":@"open",@"rtf":@"{\\rtf1{\\pict 00}}"} error:&error] == nil && error != nil, @"native bridge reports unsupported import");
        check([beforeBadOpen isEqual:requestCore(core,@{@"op":@"state"})], @"unsupported import is transactional");
        check(LWScalarIndex(@"A😀é界", 3) == 2 && LWUTF16Index(@"A😀é界", 2) == 3, @"UTF-16 surrogate mapping");
        check(LWScalarIndex(@"é", 2) == 2 && LWUTF16Index(@"é", 2) == 2, @"combining characters are separate Lean scalars");
        requestCore(core, @{@"op":@"new"});
        requestCore(core, @{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"Red title\nA second paragraph."});
        requestCore(core, @{@"op":@"select",@"first":@0,@"last":@9});
        requestCore(core, @{@"op":@"setStyle",@"font":@"Times New Roman",@"size":@36,@"color":@"#cc2233"});
        state = requestCore(core, @{@"op":@"paragraph",@"alignment":@"center",@"indent":@720,@"firstIndent":@(-240),
            @"rightIndent":@360,@"lineSpacing":@360,@"lineMultiple":@YES,@"spaceBefore":@120,@"spaceAfter":@240});
        rendered = LWAttributedDocument(state);
        font = [rendered attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        check([font.familyName isEqualToString:@"Times New Roman"] && fabs(font.pointSize-18)<0.01, @"font family and half-point size reach AppKit");
        NSColor *red = [[rendered attribute:NSForegroundColorAttributeName atIndex:0 effectiveRange:NULL] colorUsingColorSpace:NSColorSpace.sRGBColorSpace];
        check(fabs(red.redComponent-0.8)<0.005 && fabs(red.greenComponent-34.0/255)<0.005, @"RGB text color reaches AppKit");
        NSParagraphStyle *para = [rendered attribute:NSParagraphStyleAttributeName atIndex:0 effectiveRange:NULL];
        check(para.alignment == NSTextAlignmentCenter && para.headIndent == 36 && para.firstLineHeadIndent == 24 && para.tailIndent == -18, @"alignment and relative hanging indent render in points");
        check(fabs(para.lineHeightMultiple-1.5)<0.001 && para.paragraphSpacingBefore == 6 && para.paragraphSpacing == 12, @"line multiple and paragraph spacing render correctly");
        rtf = requestCore(core,@{@"op":@"export"})[@"rtf"];
        apple = [[NSAttributedString alloc] initWithRTF:[rtf dataUsingEncoding:NSASCIIStringEncoding] documentAttributes:NULL];
        NSFont *appleFont = [apple attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        NSParagraphStyle *applePara = [apple attribute:NSParagraphStyleAttributeName atIndex:0 effectiveRange:NULL];
        check([appleFont.familyName isEqualToString:font.familyName] && fabs(appleFont.pointSize-18)<0.01, @"Apple independently reads Stage 2 font and size");
        check(applePara.alignment == NSTextAlignmentCenter && fabs(applePara.headIndent-36)<0.01 && fabs(applePara.firstLineHeadIndent-24)<0.01, @"Apple independently reads paragraph alignment and indents");
        NSColor *appleRed = [[apple attribute:NSForegroundColorAttributeName atIndex:0 effectiveRange:NULL] colorUsingColorSpace:NSColorSpace.sRGBColorSpace];
        if (fabs(appleRed.redComponent-red.redComponent)>=0.005 || fabs(appleRed.blueComponent-red.blueComponent)>=0.005)
            fprintf(stderr,"Color diagnostic: source=%s apple=%s raw=%s\n",red.description.UTF8String,appleRed.description.UTF8String,[[apple attribute:NSForegroundColorAttributeName atIndex:0 effectiveRange:NULL] description].UTF8String);
        check(fabs(appleRed.redComponent-red.redComponent)<0.005 && fabs(appleRed.blueComponent-red.blueComponent)<0.005, @"Apple independently reads RGB text color");
        NSData *richExternal = [rendered RTFFromRange:NSMakeRange(0,rendered.length) documentAttributes:@{}];
        [richExternal writeToURL:[dir URLByAppendingPathComponent:@"cocoa-stage2.rtf"] atomically:YES];
        opened = requestCore(core,@{@"op":@"open",@"rtf":[[NSString alloc] initWithData:richExternal encoding:NSISOLatin1StringEncoding]});
        check([LWAttributedDocument(opened).string isEqualToString:rendered.string], @"Lean imports independently produced Stage 2 RTF text");
        para = [LWAttributedDocument(opened) attribute:NSParagraphStyleAttributeName atIndex:0 effectiveRange:NULL];
        check(para.alignment == NSTextAlignmentCenter && para.headIndent == 36 && para.firstLineHeadIndent == 24, @"Lean imports independent paragraph formatting");
        NSColor *importedRed = [[LWAttributedDocument(opened) attribute:NSForegroundColorAttributeName atIndex:0 effectiveRange:NULL] colorUsingColorSpace:NSColorSpace.sRGBColorSpace];
        check(fabs(importedRed.redComponent-red.redComponent)<0.005 && fabs(importedRed.greenComponent-red.greenComponent)<0.005 && fabs(importedRed.blueComponent-red.blueComponent)<0.005,
              @"Lean imports Cocoa sRGB color without calibrated-color drift");
        LWCore *secondCore = [[LWCore alloc] initWithExecutable:[NSString stringWithUTF8String:argv[1]] error:&error];
        check(secondCore != nil, @"second document launches an independent Lean engine");
        requestCore(secondCore,@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"Other document"});
        NSDictionary *firstUnchanged = requestCore(core,@{@"op":@"state"});
        check([LWAttributedDocument(firstUnchanged).string isEqualToString:rendered.string], @"editing a second document leaves the first unchanged");
        requestCore(core,@{@"op":@"select",@"first":@0,@"last":@9});
        // NSPasteboard forbids subclass allocation; this duck-typed test double
        // implements precisely the clipboard messages used by the adapter.
        NSPasteboard *clipboard = (NSPasteboard *)(id)[LWTestPasteboard new];
        check(LWCopySelection(core,clipboard,&error), @"clipboard adapter publishes Lean-generated RTF and plain text");
        check([[clipboard stringForType:NSPasteboardTypeString] isEqualToString:@"Red title"], @"clipboard contains only the selected plain text");
        NSDictionary *paste = LWPasteCommand(clipboard,NO,0,5,&error);
        check([paste[@"op"] isEqualToString:@"pasteRtf"], @"regular Paste selects the rich-text path");
        NSDictionary *pasted = requestCore(secondCore,paste);
        check([LWAttributedDocument(pasted).string isEqualToString:@"Red title document"], @"rich paste replaces only the target selection");
        NSFont *pastedFont = [LWAttributedDocument(pasted) attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        check(fabs(pastedFont.pointSize-18)<0.01, @"rich clipboard retains the source font size");
        paste = LWPasteCommand(clipboard,YES,0,9,&error);
        check([paste[@"op"] isEqualToString:@"replace"] && [paste[@"text"] isEqualToString:@"Red title"], @"Paste and Match Style uses plain text explicitly");
        NSDictionary *secondBefore = requestCore(secondCore,@{@"op":@"state"});
        requestCore(core,@{@"op":@"undo"});
        check([secondBefore isEqual:requestCore(secondCore,@{@"op":@"state"})], @"undo histories are isolated between documents");
        check([LWFontCatalog()[@"Helvetica-Bold"][@"font"] isEqualToString:@"Helvetica"] &&
              [LWFontCatalog()[@"Helvetica-Bold"][@"bold"] boolValue], @"platform catalog recognizes a lossless bold-face alias");
        opened = requestCore(core,@{@"op":@"open",@"rtf":@"{\\rtf1\\ansi{\\fonttbl{\\f0 Helvetica-Bold;}}\\f0 Text}"});
        check([opened[@"runs"][0][@"style"][@"font"] isEqualToString:@"Helvetica"] &&
              [opened[@"runs"][0][@"style"][@"bold"] boolValue] && ![opened[@"dirty"] boolValue],
              @"native font metadata normalizes intrinsic bold on import without dirtying");
        requestCore(core,@{@"op":@"select",@"first":@0,@"last":@4});
        state = requestCore(core,@{@"op":@"format",@"kind":@"bold"});
        NSFont *unbold = [LWAttributedDocument(state) attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        check(([[NSFontManager sharedFontManager] traitsOfFont:unbold] & NSBoldFontMask) == 0, @"Bold toggle removes an imported intrinsic bold face");
        rtf = requestCore(core,@{@"op":@"export"})[@"rtf"];
        apple = [[NSAttributedString alloc] initWithRTF:[rtf dataUsingEncoding:NSASCIIStringEncoding] documentAttributes:NULL];
        unbold = [apple attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        check(([[NSFontManager sharedFontManager] traitsOfFont:unbold] & NSBoldFontMask) == 0, @"saved RTF also loses bold in Apple's independent reader");
        NSColor *generic = LWAttributes(@{@"color":@"#cc2233",@"colorSpace":@"generic"})[NSForegroundColorAttributeName];
        check([generic.colorSpace isEqual:NSColorSpace.genericRGBColorSpace] && fabs(generic.redComponent-0.8)<0.001,
              @"generic RGB documents retain their calibrated color space");
        printf("All %lu native headless integration checks passed.\n", (unsigned long)checks);
    }
    return 0;
}
