#import "App.h"

static NSUInteger checks = 0;
static void check(BOOL condition, NSString *name) {
    if (!condition) {
        fprintf(stderr, "FAIL: %s\n", name.UTF8String);
        exit(1);
    }
    checks++;
    printf("PASS: %s\n", name.UTF8String);
}

@implementation LWController (Smoke)
- (void)runSmoke {
    @try {
        NSError *error = nil;
        NSURL *dir = [NSURL fileURLWithPath:self.smokeDirectory isDirectory:YES];
        check([[NSFileManager defaultManager] createDirectoryAtURL:dir withIntermediateDirectories:YES attributes:nil error:&error], @"create smoke output directory");
        check(self.window.visible && self.textView.editable, @"native editable window is visible");
        NSClipView *clip=self.textView.enclosingScrollView.contentView;
        check(self.textView.textContainerOrigin.x>=48 && clip.bounds.origin.x==0, @"opening retains the visible left writing margin");
        NSRect originalFrame=self.window.frame,smallFrame=originalFrame;smallFrame.size.width=720;
        [self.window setFrame:smallFrame display:YES];[self.window.contentView layoutSubtreeIfNeeded];
        [self.textView scrollRangeToVisible:NSMakeRange(0,0)];
        check(self.textView.textContainerOrigin.x>=48 && clip.bounds.origin.x==0 && self.textView.textContainer.containerSize.width<=clip.bounds.size.width, @"resize and caret scrolling retain the margin and wrap width");
        [self.window setFrame:originalFrame display:YES];
        [self.textView insertText:@"LeanWrite\nA small word processor, written in Lean.\n\nEdit rich text. Save RTF. Keep it simple.\n\nUnicode works too: café, 世界, 😀.\n" replacementRange:NSMakeRange(NSNotFound, 0)];
        NSString *original = self.textView.string;
        check([original hasPrefix:@"LeanWrite\n"], @"native typing reaches the Lean document");
        check([self.state[@"dirty"] boolValue], @"typing marks the document modified");
        [self.textView setSelectedRange:NSMakeRange(0, [@"LeanWrite" length])];
        // Drive the real font control action with a pending selection sync.
        NSUInteger scalarEnd=LWScalarIndex(self.textView.string,self.textView.string.length);
        [self command:@{@"op":@"select",@"first":@(scalarEnd),@"last":@(scalarEnd)} render:NO];
        self.fontChooser.stringValue=@"Georgia";
        [self.fontChooser sendAction:self.fontChooser.action to:self.fontChooser.target];
        check([[[self.textView.textStorage attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL] familyName] isEqual:@"Georgia"], @"font control action preserves the chosen family across selection sync");
        check([self.fontChooser.stringValue isEqual:@"Georgia"], @"font chooser displays the applied family");
        [self undoEdit:nil];
        check([self.textView.string isEqualToString:original], @"undo font change preserves text");
        [self bold:nil];
        NSFont *font = [self.textView.textStorage attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        check(([[NSFontManager sharedFontManager] traitsOfFont:font] & NSBoldFontMask) != 0, @"bold rendered from Lean state");
        [self italic:nil];
        [self underline:nil];
        check([[self.textView.textStorage attribute:NSUnderlineStyleAttributeName atIndex:0 effectiveRange:NULL] intValue] == 1, @"underline rendered from Lean state");
        [self undoEdit:nil];
        check([[self.textView.textStorage attribute:NSUnderlineStyleAttributeName atIndex:0 effectiveRange:NULL] intValue] == 0, @"native Undo restores previous style");
        [self redoEdit:nil];
        check([[self.textView.textStorage attribute:NSUnderlineStyleAttributeName atIndex:0 effectiveRange:NULL] intValue] == 1, @"native Redo restores style");
        NSUInteger end = self.textView.string.length;
        [self.textView setSelectedRange:NSMakeRange(end, 0)];
        [self bold:nil];
        [self.textView insertText:@"A bold final line." replacementRange:NSMakeRange(NSNotFound, 0)];
        font = [self.textView.textStorage attribute:NSFontAttributeName atIndex:end effectiveRange:NULL];
        check(([[NSFontManager sharedFontManager] traitsOfFont:font] & NSBoldFontMask) != 0, @"insertion style persists at an unchanged caret");
        [self undoEdit:nil];
        check([self.textView.string isEqualToString:original], @"undo restores text and cursor");
        NSURL *file = [dir URLByAppendingPathComponent:@"smoke.rtf"];
        check([self saveURL:file error:&error], @"save through real atomic file writer");
        check(![self.state[@"dirty"] boolValue], @"successful save clears modified state");
        NSData *saved = [NSData dataWithContentsOfURL:file];
        NSAttributedString *independent = [[NSAttributedString alloc] initWithRTF:saved documentAttributes:NULL];
        check([independent.string isEqualToString:original], @"Apple RTF reader independently reads Lean output");
        font = [independent attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        check(([[NSFontManager sharedFontManager] traitsOfFont:font] & (NSBoldFontMask | NSItalicFontMask)) == (NSBoldFontMask | NSItalicFontMask), @"independent reader preserves bold and italic");
        check([[independent attribute:NSUnderlineStyleAttributeName atIndex:0 effectiveRange:NULL] intValue] == 1, @"independent reader preserves underline");
        [self command:@{@"op":@"new"} render:YES];
        check([self openURL:file error:&error] && [self.textView.string isEqualToString:original], @"native reopen restores saved content");
        [self.textView setSelectedRange:NSMakeRange(0, 0)];
        [self.textView insertText:@"Changed " replacementRange:NSMakeRange(NSNotFound, 0)];
        error = nil;
        check(![self saveURL:dir error:&error] && error != nil, @"failed save is reported");
        check([self.state[@"dirty"] boolValue], @"failed save keeps document modified");
        check([[NSData dataWithContentsOfURL:file] isEqualToData:saved], @"failed save preserves existing file bytes");
        NSString *before = self.textView.string;
        NSURL *unsupported = [dir URLByAppendingPathComponent:@"unsupported.rtf"];
        [@"{\\rtf1{\\pict 00}}" writeToURL:unsupported atomically:YES encoding:NSASCIIStringEncoding error:&error];
        error = nil;
        check(![self openURL:unsupported error:&error] && [self.textView.string isEqualToString:before], @"unsupported open leaves current document intact");
        check([self.state[@"dirty"] boolValue], @"unsupported open preserves dirty state");
        NSAttributedString *external = [[NSAttributedString alloc] initWithString:@"From Cocoa: café 😀" attributes:LWAttributes(@{@"bold":@YES,@"italic":@NO,@"underline":@YES})];
        NSData *externalRTF = [external RTFFromRange:NSMakeRange(0, external.length) documentAttributes:@{}];
        NSURL *externalURL = [dir URLByAppendingPathComponent:@"cocoa.rtf"];
        [externalRTF writeToURL:externalURL atomically:YES];
        error = nil;
        BOOL imported = [self openURL:externalURL error:&error];
        if (!imported) fprintf(stderr, "Cocoa import error: %s\n", error.localizedDescription.UTF8String);
        check(imported && [self.textView.string isEqualToString:external.string], @"import RTF produced independently by Cocoa");
        check([self.state[@"runs"][0][@"style"][@"bold"] boolValue], @"external RTF bold imported into Lean");
        check(LWScalarIndex(@"A😀B", 3) == 2 && LWUTF16Index(@"A😀B", 2) == 3, @"UTF-16 and Lean scalar position conversion");
        [self.textView setSelectedRange:[self.textView.string rangeOfString:@"😀"]];
        [self.textView insertText:@"世界" replacementRange:NSMakeRange(NSNotFound, 0)];
        check([self.textView.string isEqualToString:@"From Cocoa: café 世界"], @"native Unicode selection replacement");
        [self.textView setSelectedRange:NSMakeRange(0,self.textView.string.length)];
        check([self command:@{@"op":@"setStyle",@"font":@"Times New Roman",@"size":@36,@"color":@"#cc2233"} render:YES], @"Stage 2 native formatting command");
        font = [self.textView.textStorage attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        check(fabs(font.pointSize-18)<0.01 && [font.familyName isEqualToString:@"Times New Roman"], @"native text view renders selected font and size");
        check([self command:@{@"op":@"paragraph",@"alignment":@"center",@"lineSpacing":@360} render:YES], @"Stage 2 native paragraph command");
        NSParagraphStyle *paragraph = [self.textView.textStorage attribute:NSParagraphStyleAttributeName atIndex:0 effectiveRange:NULL];
        check(paragraph.alignment == NSTextAlignmentCenter && fabs(paragraph.lineHeightMultiple-1.5)<0.01, @"native text view renders paragraph alignment and spacing");
        [self showFind:nil];
        self.findField.stringValue = @"Cocoa";
        [self findNext:nil];
        check([self.state[@"found"] boolValue] && [[self.textView.string substringWithRange:self.textView.selectedRange] isEqualToString:@"Cocoa"], @"find panel selects match through Lean");
        self.replaceField.stringValue = @"LeanWrite";
        [self replaceMatch:nil];
        check([self.textView.string isEqualToString:@"From LeanWrite: café 世界"], @"replace panel updates selected match");
        [self undoEdit:nil];
        check([self.textView.string isEqualToString:@"From Cocoa: café 世界"], @"undo reverses replacement");
        [self.findPanel close];
        [self.textView setSelectedRange:NSMakeRange(0,self.textView.string.length)];
        NSPasteboard *clipboard = [NSPasteboard pasteboardWithUniqueName];
        check(LWCopySelection(self.core,clipboard,&error), @"rich clipboard publishes selection to isolated test pasteboard");
        LWController *other = [self.application newController];
        [other show];
        check(other.window.visible && self.application.documents.count == 2, @"two document windows coexist");
        check([other pasteFromPasteboard:clipboard plain:NO], @"second document pastes rich selection");
        font = [other.textView.textStorage attribute:NSFontAttributeName atIndex:0 effectiveRange:NULL];
        check(fabs(font.pointSize-18)<0.01, @"rich paste preserves source size across windows");
        [other.textView setSelectedRange:NSMakeRange(0,0)];
        [other.textView insertText:@"Other: " replacementRange:NSMakeRange(NSNotFound,0)];
        check([self.textView.string isEqualToString:@"From Cocoa: café 世界"], @"typing in second window preserves first window");
        error = nil;
        check(![other saveURL:self.fileURL error:&error] && error != nil, @"Save As cannot overwrite a file open in another window");
        [other command:@{@"op":@"saved"} render:NO];
        [other.window performClose:nil];
        check(self.application.documents.count == 1 && self.window.visible, @"closing second window preserves first window");
        [clipboard releaseGlobally];
        [self command:@{@"op":@"new"} render:YES];
        check([self command:@{@"op":@"insertTable",@"rows":@2,@"columns":@2} render:YES], @"native structured table insertion");
        NSURL *structured=[dir URLByAppendingPathComponent:@"structured.leanwrite"];
        check([self saveURL:structured error:&error] && [self openURL:structured error:&error], @"native structured save and reopen");
        check([self.state[@"annotations"] count]==1, @"native reopen retains table metadata");
        [self command:@{@"op":@"page",@"header":@"Smoke header"} render:YES];
        [self previewDocument:nil];
        check(self.window.childWindows.count>0, @"PDF print preview opens a child window");
        for(NSWindow *child in self.window.childWindows)[child close];
        self.recoveryURL=[dir URLByAppendingPathComponent:@"recovery.leanwrite"];
        [self writeRecovery];
        check([[NSFileManager defaultManager] fileExistsAtPath:self.recoveryURL.path], @"dirty document writes a recovery snapshot");
        [self toggleSpelling:nil];
        check(self.textView.continuousSpellCheckingEnabled, @"system spelling toggle enabled");
        // Leave a representative document on screen for rendering verification.
        check([self openURL:file error:&error], @"restore showcase document");
        [self.textView setSelectedRange:NSMakeRange(0, 0)];
        [self.window displayIfNeeded];
        NSView *view = self.window.contentView;
        NSBitmapImageRep *rep = [view bitmapImageRepForCachingDisplayInRect:view.bounds];
        [view cacheDisplayInRect:view.bounds toBitmapImageRep:rep];
        NSData *png = [rep representationUsingType:NSBitmapImageFileTypePNG properties:@{}];
        check([png writeToURL:[dir URLByAppendingPathComponent:@"window.png"] atomically:YES], @"render native editor screenshot");
        printf("All %lu native integration checks passed.\n", (unsigned long)checks);
        fflush(stdout);
        exit(0);
    } @catch (NSException *exception) {
        fprintf(stderr, "FAIL: exception %s\n", exception.description.UTF8String);
        exit(1);
    }
}
@end
