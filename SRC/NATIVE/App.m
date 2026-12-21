#import "App.h"
#import "Layout.h"
#import "Interchange.h"
#import <UniformTypeIdentifiers/UniformTypeIdentifiers.h>
#include <math.h>
static __weak LWController *LWColorPanelOwner;

static NSArray<UTType *> *LWOpenTypes(void) {
    NSMutableArray *types=[NSMutableArray arrayWithObject:UTTypeRTF];
    for(NSString *ext in @[@"leanwrite",@"leanword",@"lword",@"docx",@"odt",@"pages",@"txt"]){
        UTType *type=[UTType typeWithFilenameExtension:ext];if(type)[types addObject:type];
    }return types;
}


// This editor wraps to its viewport. Horizontal scrolling must not consume the
// writing inset when AppKit reveals the insertion point during initial layout.
@interface LWEditorClipView : NSClipView @end
@implementation LWEditorClipView
- (NSRect)constrainBoundsRect:(NSRect)rect {
    rect=[super constrainBoundsRect:rect];rect.origin.x=0;return rect;
}
@end

@implementation LWTextView
- (NSPoint)textContainerOrigin { return NSMakePoint(48,30); }
- (LWController *)editor { return (LWController *)self.delegate; }
- (void)copy:(id)sender { [[self editor] copySelection:sender]; }
- (void)cut:(id)sender { [[self editor] cutSelection:sender]; }
- (void)paste:(id)sender { [[self editor] pasteSelection:sender]; }
// The text view takes no graphics of its own accord, so by itself it would
// keep Paste switched off while the clipboard holds only a picture. Pictures
// are pasted by LeanWrite (see pasteFromPasteboard:plain:).
- (NSArray<NSPasteboardType> *)readablePasteboardTypes {
    return [[super readablePasteboardTypes] arrayByAddingObjectsFromArray:@[NSPasteboardTypePNG,NSPasteboardTypeTIFF,NSPasteboardTypeFileURL]];
}
- (BOOL)validateUserInterfaceItem:(id<NSValidatedUserInterfaceItem>)item {
    if (item.action == @selector(paste:) && self.editable && [NSPasteboard.generalPasteboard availableTypeFromArray:@[NSPasteboardTypePNG,NSPasteboardTypeTIFF,NSPasteboardTypeFileURL]]) return YES;
    return [super validateUserInterfaceItem:item];
}
- (void)pasteAsPlainText:(id)sender { [[self editor] pastePlain:sender]; }
- (void)pasteAsRichText:(id)sender { [[self editor] pasteSelection:sender]; }
- (BOOL)readSelectionFromPasteboard:(NSPasteboard *)pasteboard type:(NSPasteboardType)type {
    return [[self editor] pasteFromPasteboard:pasteboard plain:[type isEqualToString:NSPasteboardTypeString]];
}
// Private mode: AppKit must not hand the selection to any pasteboard on its own.
// These cover dragging text out of the window, the Services menu, and Look Up.
- (BOOL)writeSelectionToPasteboard:(NSPasteboard *)pasteboard types:(NSArray<NSPasteboardType> *)types {
    if ([[self editor] privateMode]) return NO;
    return [super writeSelectionToPasteboard:pasteboard types:types];
}
- (NSArray<NSPasteboardType> *)writablePasteboardTypes {
    if ([[self editor] privateMode]) return @[];
    return [super writablePasteboardTypes];
}
- (id)validRequestorForSendType:(NSPasteboardType)sendType returnType:(NSPasteboardType)returnType {
    if (sendType && [[self editor] privateMode]) return nil;
    return [super validRequestorForSendType:sendType returnType:returnType];
}
- (BOOL)dragSelectionWithEvent:(NSEvent *)event offset:(NSSize)mouseOffset slideBack:(BOOL)slideBack {
    if ([[self editor] privateMode]) return NO;
    return [super dragSelectionWithEvent:event offset:mouseOffset slideBack:slideBack];
}
- (void)quickLookWithEvent:(NSEvent *)event {
    if ([[self editor] privateMode]) return;
    [super quickLookWithEvent:event];
}
- (void)changeFont:(id)sender {
    NSFont *font = [[NSFontManager sharedFontManager] convertFont:self.typingAttributes[NSFontAttributeName]];
    if (font) [[self editor] command:@{@"op":@"setStyle",@"font":font.familyName,@"size":@(lround(font.pointSize * 2))} render:YES];
}
- (void)changeAttributes:(id)sender { NSBeep(); }
- (void)changeColor:(id)sender { [[self editor] chooseTextColor:sender]; }
- (void)alignLeft:(id)sender { [[self editor] alignLeft:sender]; }
- (void)alignRight:(id)sender { [[self editor] alignRight:sender]; }
- (void)alignCenter:(id)sender { [[self editor] alignCenter:sender]; }
- (void)alignJustified:(id)sender { [[self editor] alignJustified:sender]; }
- (void)toggleRuler:(id)sender { }
- (void)toggleBoldface:(id)sender { [[self editor] bold:sender]; }
- (void)toggleItalics:(id)sender { [[self editor] italic:sender]; }
- (void)toggleUnderline:(id)sender { [[self editor] underline:sender]; }
// A single click on a picture selects it, so that Cut, Copy and the image
// commands apply to it.
- (void)mouseDown:(NSEvent *)event {
    if (event.clickCount == 1 && !(event.modifierFlags & (NSEventModifierFlagShift|NSEventModifierFlagCommand|NSEventModifierFlagControl)) && self.textStorage.length) {
        NSPoint point = [self convertPoint:event.locationInWindow fromView:nil];
        point.x -= self.textContainerOrigin.x; point.y -= self.textContainerOrigin.y;
        NSUInteger glyph = [self.layoutManager glyphIndexForPoint:point inTextContainer:self.textContainer];
        NSUInteger index = [self.layoutManager characterIndexForGlyphAtIndex:glyph];
        if (index < self.textStorage.length && [self.textStorage attribute:NSAttachmentAttributeName atIndex:index effectiveRange:NULL]
            && NSPointInRect(point,[self.layoutManager boundingRectForGlyphRange:NSMakeRange(glyph,1) inTextContainer:self.textContainer])) {
            [self.window makeFirstResponder:self];
            self.selectedRange = NSMakeRange(index,1);
            return;
        }
    }
    [super mouseDown:event];
}
- (NSMenu *)menuForEvent:(NSEvent *)event {
    // A right-click outside the selection first puts the cursor where the
    // click was, so that the menu's commands act on what was clicked.
    NSPoint clicked = [self convertPoint:event.locationInWindow fromView:nil];
    NSUInteger at = [self characterIndexForInsertionAtPoint:clicked];
    NSRange selected = self.selectedRange;
    if (at <= self.string.length && (at < selected.location || at > NSMaxRange(selected))) self.selectedRange = NSMakeRange(at,0);
    NSMenu *menu = [NSMenu new];
    [menu addItemWithTitle:@"Cut" action:@selector(cut:) keyEquivalent:@""];
    [menu addItemWithTitle:@"Copy" action:@selector(copy:) keyEquivalent:@""];
    [menu addItemWithTitle:@"Paste" action:@selector(paste:) keyEquivalent:@""];
    [menu addItemWithTitle:@"Paste and Match Style" action:@selector(pasteAsPlainText:) keyEquivalent:@""];
    [menu addItem:[NSMenuItem separatorItem]];
    [menu addItemWithTitle:@"Select All" action:@selector(selectAll:) keyEquivalent:@""];
    // Spelling suggestions from the Lean checker, when the click is on a marked word.
    [[self editor] addContextItemsToMenu:menu];
    NSPoint point = [self convertPoint:event.locationInWindow fromView:nil];
    [[self editor] addSpellingSuggestionsAt:[self characterIndexForInsertionAtPoint:point] toMenu:menu];
    return menu;
}
@end

@implementation LWController
- (instancetype)initWithApplication:(LWApplication *)application error:(NSError **)error {
    self = [super init];
    if (!self) return nil;
    self.application = application;
    application.nextUntitledNumber += 1;
    self.untitledName = application.nextUntitledNumber == 1 ? @"Untitled" : [NSString stringWithFormat:@"Untitled %lu",(unsigned long)application.nextUntitledNumber];
    NSString *engine = [[NSBundle mainBundle] pathForAuxiliaryExecutable:@"leanwriteCore"];
    self.core = [[LWCore alloc] initWithExecutable:engine error:error];
    if (!self.core) return nil;
    self.state = [self.core send:@{@"op":@"state"} error:error];
    if (!self.state) return nil;
    // A new document starts with the application's current preferences.
    if (application.preferences.count) {
        NSMutableDictionary *preferences = [application.preferences mutableCopy];
        preferences[@"op"] = @"preferences";
        self.state = [self.core send:preferences error:error];
        if (!self.state) return nil;
        // Start from the font, size and page layout chosen for new documents.
        self.state = [self.core send:@{@"op":@"new"} error:error];
        if (!self.state) return nil;
    }
    if ([self.state[@"preferences"][@"checkSpelling"] boolValue]) self.state = [self.core loadSpellingWords] ?: self.state;
    [self buildWindow];
    [self applyState];
    if (!self.application.smokeMode) {
        NSURL *directory=[[[NSFileManager defaultManager] URLsForDirectory:NSApplicationSupportDirectory inDomains:NSUserDomainMask].firstObject URLByAppendingPathComponent:@"LeanWrite/Recovery" isDirectory:YES];
        self.recoveryURL=[directory URLByAppendingPathComponent:[NSUUID.UUID.UUIDString stringByAppendingPathExtension:@"leanwrite"]];
        __weak LWController *weakSelf=self;
        self.recoveryTimer=[NSTimer scheduledTimerWithTimeInterval:10 repeats:YES block:^(NSTimer *timer){[weakSelf writeRecovery];}];
    }
    return self;
}
- (void)showError:(NSError *)error {
    if (self.smokeMode) { fprintf(stderr,"LeanWrite: %s\n",error.localizedDescription.UTF8String); return; }
    NSAlert *alert = [NSAlert new];
    alert.messageText = @"LeanWrite could not complete that action";
    alert.informativeText = error.localizedDescription ?: @"Unknown error";
    [alert runModal];
}
- (void)show {
    [self.window makeKeyAndOrderFront:nil];
    [self.window makeFirstResponder:self.textView];
    self.application.activeDocument = self;
}
- (void)buildWindow {
    self.window = [[NSWindow alloc] initWithContentRect:NSMakeRect(0,0,1040,740)
        styleMask:NSWindowStyleMaskTitled|NSWindowStyleMaskClosable|NSWindowStyleMaskMiniaturizable|NSWindowStyleMaskResizable
        backing:NSBackingStoreBuffered defer:NO];
    self.window.minSize = NSMakeSize(930,400);
    self.window.delegate = self;
    self.window.releasedWhenClosed = NO;
    // macOS must not keep a picture or description of this window for reopening later.
    self.window.restorable = NO;
    self.window.collectionBehavior |= NSWindowCollectionBehaviorFullScreenPrimary;
    [self.window center];
    // A lock at the right of the title bar, shown while Private mode is on.
    NSImage *lockImage = [NSImage imageWithSystemSymbolName:@"lock.fill" accessibilityDescription:@"Private mode is on"];
    if (lockImage) {
        NSImageView *lock = [NSImageView imageViewWithImage:lockImage];
        lock.frame = NSMakeRect(0,0,36,22);
        lock.contentTintColor = NSColor.systemGreenColor;
        lock.toolTip = @"Private mode is on: document content leaves LeanWrite only when you save or print.";
        lock.hidden = YES;
        // The accessory's own view is a plain fixed-size holder. Using the image
        // view itself made AppKit re-enter layout at launch and stop the app.
        NSView *holder = [[NSView alloc] initWithFrame:NSMakeRect(0,0,36,22)];
        lock.autoresizingMask = NSViewNotSizable;
        [holder addSubview:lock];
        NSTitlebarAccessoryViewController *accessory = [NSTitlebarAccessoryViewController new];
        accessory.view = holder; accessory.layoutAttribute = NSLayoutAttributeRight;
        [self.window addTitlebarAccessoryViewController:accessory];
        self.privateIcon = lock;
    }
    NSView *content = self.window.contentView;
    NSStackView *tools = [NSStackView new];
    tools.translatesAutoresizingMaskIntoConstraints = NO;
    tools.orientation = NSUserInterfaceLayoutOrientationHorizontal;
    tools.spacing = 8;
    self.styleChooser = [[NSPopUpButton alloc] initWithFrame:NSZeroRect pullsDown:NO];
    [self.styleChooser addItemsWithTitles:@[@"Body",@"Title",@"Heading 1",@"Heading 2",@"Heading 3",@"Heading 4",@"Heading 5",@"Heading 6"]];
    self.styleChooser.target = self; self.styleChooser.action = @selector(paragraphStyle:);
    self.styleChooser.toolTip = @"Paragraph style (⌘0 Body, ⌘1–⌘6 headings)";
    [self.styleChooser setAccessibilityLabel:@"Paragraph style"];
    [tools addArrangedSubview:self.styleChooser];
    self.fontChooser = [[NSComboBox alloc] initWithFrame:NSMakeRect(0,0,190,26)];
    [self.fontChooser addItemsWithObjectValues:[[[NSFontManager sharedFontManager] availableFontFamilies] sortedArrayUsingSelector:@selector(localizedCaseInsensitiveCompare:)]];
    self.fontChooser.completes = YES;
    self.fontChooser.delegate = self;
    self.fontChooser.target = self;
    self.fontChooser.action = @selector(changeFamily:);
    self.fontChooser.toolTip = @"Font family";
    [self.fontChooser setAccessibilityLabel:@"Font family"];
    [self.fontChooser.widthAnchor constraintEqualToConstant:150].active = YES;
    [tools addArrangedSubview:self.fontChooser];
    self.sizeChooser = [NSTextField textFieldWithString:@"12"];
    self.sizeChooser.target = self;
    self.sizeChooser.action = @selector(changeSize:);
    self.sizeChooser.toolTip = @"Font size in points (1–200)";
    [self.sizeChooser setAccessibilityLabel:@"Font size in points"];
    [self.sizeChooser.widthAnchor constraintEqualToConstant:50].active = YES;
    [tools addArrangedSubview:self.sizeChooser];
    self.formatButtons = [NSMutableArray array];
    NSArray *titles = @[@"B",@"I",@"U"];
    NSArray *actions = @[@"bold:",@"italic:",@"underline:"];
    NSArray *tips = @[@"Bold (⌘B)",@"Italic (⌘I)",@"Underline (⌘U)"];
    for (NSUInteger i=0;i<3;i++) {
        NSButton *button = [NSButton buttonWithTitle:titles[i] target:self action:NSSelectorFromString(actions[i])];
        button.bezelStyle = NSBezelStyleRounded;
        button.buttonType = NSButtonTypePushOnPushOff;
        button.toolTip = tips[i];
        [button setAccessibilityLabel:tips[i]];
        button.font = i == 1 ? [[NSFontManager sharedFontManager] convertFont:[NSFont systemFontOfSize:14] toHaveTrait:NSItalicFontMask] : [NSFont boldSystemFontOfSize:14];
        [tools addArrangedSubview:button];
        [self.formatButtons addObject:button];
    }
    self.colorWell = [[NSColorWell alloc] initWithFrame:NSMakeRect(0,0,38,26)];
    self.colorWell.target = self;
    self.colorWell.action = @selector(changeColor:);
    self.colorWell.toolTip = @"Text color";
    [self.colorWell setAccessibilityLabel:@"Text color"];
    [self.colorWell.widthAnchor constraintEqualToConstant:38].active = YES;
    [tools addArrangedSubview:self.colorWell];
    self.alignmentChooser = [NSSegmentedControl segmentedControlWithLabels:@[@"Left",@"Center",@"Right",@"Justify"]
        trackingMode:NSSegmentSwitchTrackingSelectOne target:self action:@selector(changeAlignment:)];
    [self.alignmentChooser setAccessibilityLabel:@"Paragraph alignment"];
    [tools addArrangedSubview:self.alignmentChooser];
    NSPopUpButton *lists = [[NSPopUpButton alloc] initWithFrame:NSZeroRect pullsDown:YES];
    [lists addItemWithTitle:@"Lists"];
    for (NSArray *entry in @[@[@"Bulleted List",@"bulletList:"],@[@"Numbered List",@"numberList:"],@[@"Remove List",@"removeList:"]]) {
        [lists addItemWithTitle:entry[0]];
        lists.lastItem.target = self;
        lists.lastItem.action = NSSelectorFromString(entry[1]);
    }
    [tools addArrangedSubview:lists];
    [tools addArrangedSubview:[NSButton buttonWithTitle:@"Paragraph…" target:self action:@selector(paragraphOptions:)]];
    [tools addArrangedSubview:[NSButton buttonWithTitle:@"Find…" target:self action:@selector(showFind:)]];
    [content addSubview:tools];
    self.toolbarView = tools;
    NSScrollView *scroll = [NSScrollView new];
    self.scrollView = scroll;
    scroll.allowsMagnification = YES; scroll.minMagnification = 0.5; scroll.maxMagnification = 4.0;
    scroll.translatesAutoresizingMaskIntoConstraints = NO;
    scroll.hasVerticalScroller = YES;
    scroll.hasHorizontalScroller = NO;
    scroll.contentView = [[LWEditorClipView alloc] initWithFrame:NSZeroRect];
    scroll.borderType = NSBezelBorder;
    self.textView = [[LWTextView alloc] initWithFrame:NSMakeRect(0,0,1000,640)];
    [self.textView.textContainer replaceLayoutManager:[LWLayoutManager new]];
    self.textView.delegate = self;
    self.textView.richText = YES;
    self.textView.backgroundColor = NSColor.whiteColor;
    self.textView.insertionPointColor = NSColor.blackColor;
    self.textView.importsGraphics = NO;
    self.textView.allowsUndo = NO;
    self.textView.usesFontPanel = YES;
    self.textView.usesRuler = NO;
    self.textView.horizontallyResizable = NO;
    self.textView.verticallyResizable = YES;
    self.textView.minSize = NSMakeSize(0,0);
    self.textView.maxSize = NSMakeSize(CGFLOAT_MAX,CGFLOAT_MAX);
    self.textView.autoresizingMask = NSViewWidthSizable;
    self.textView.textContainer.containerSize = NSMakeSize(1000,CGFLOAT_MAX);
    self.textView.textContainer.widthTracksTextView = YES;
    // Images beside the text are placed again when the text gets a new width.
    self.textView.postsFrameChangedNotifications = YES;
    [NSNotificationCenter.defaultCenter addObserverForName:NSViewFrameDidChangeNotification object:self.textView queue:nil usingBlock:^(NSNotification *note){
        if (!self.placingFloats && fabs(self.textView.textContainer.containerSize.width-self.floatWidth)>0.5) [self placeFloats];
    }];
    self.textView.textContainerInset = NSMakeSize(48,30);
    self.textView.textContainer.lineFragmentPadding = 5;
    self.textView.automaticQuoteSubstitutionEnabled = NO;
    self.textView.automaticDashSubstitutionEnabled = NO;
    self.textView.automaticTextReplacementEnabled = NO;
    self.textView.automaticSpellingCorrectionEnabled = NO;
    self.textView.automaticLinkDetectionEnabled = NO;
    self.textView.automaticDataDetectionEnabled = NO;
    self.textView.automaticTextCompletionEnabled = NO;
    self.textView.continuousSpellCheckingEnabled = NO;
    [self.textView setAccessibilityLabel:@"Document text"];
    scroll.documentView = self.textView;
    [content addSubview:scroll];
    self.status = [NSTextField labelWithString:@""];
    self.status.translatesAutoresizingMaskIntoConstraints = NO;
    self.status.font = [NSFont systemFontOfSize:11];
    self.status.textColor = NSColor.secondaryLabelColor;
    [content addSubview:self.status];
    self.status.toolTip = @"Click to choose which count is shown";
    [self.status addGestureRecognizer:[[NSClickGestureRecognizer alloc] initWithTarget:self action:@selector(showCountMenu:)]];
    self.scrollTopWithTools = [scroll.topAnchor constraintEqualToAnchor:tools.bottomAnchor constant:12];
    self.scrollTopBare = [scroll.topAnchor constraintEqualToAnchor:content.topAnchor constant:12];
    self.scrollBottomWithStatus = [scroll.bottomAnchor constraintEqualToAnchor:self.status.topAnchor constant:-9];
    self.scrollBottomBare = [scroll.bottomAnchor constraintEqualToAnchor:content.bottomAnchor constant:-12];
    // The ruler sits just above the text and is hidden until View > Show Ruler.
    self.rulerView = [[LWRulerView alloc] initWithFrame:NSZeroRect];
    self.rulerView.controller = self; self.rulerView.hidden = YES;
    self.rulerView.translatesAutoresizingMaskIntoConstraints = NO;
    [content addSubview:self.rulerView];
    [NSLayoutConstraint activateConstraints:@[
        [tools.topAnchor constraintEqualToAnchor:content.topAnchor constant:12],
        [tools.leadingAnchor constraintEqualToAnchor:content.leadingAnchor constant:16],
        [tools.trailingAnchor constraintLessThanOrEqualToAnchor:content.trailingAnchor constant:-16],
        [tools.heightAnchor constraintEqualToConstant:30],
        self.scrollTopWithTools,
        [self.rulerView.leadingAnchor constraintEqualToAnchor:scroll.leadingAnchor],
        [self.rulerView.trailingAnchor constraintEqualToAnchor:scroll.trailingAnchor],
        [self.rulerView.bottomAnchor constraintEqualToAnchor:scroll.topAnchor constant:-2],
        [self.rulerView.heightAnchor constraintEqualToConstant:22],
        [scroll.leadingAnchor constraintEqualToAnchor:content.leadingAnchor constant:16],
        [scroll.trailingAnchor constraintEqualToAnchor:content.trailingAnchor constant:-16],
        self.scrollBottomWithStatus,
        [self.status.leadingAnchor constraintEqualToAnchor:content.leadingAnchor constant:22],
        [self.status.bottomAnchor constraintEqualToAnchor:content.bottomAnchor constant:-10]
    ]];
    [content layoutSubtreeIfNeeded];
    [self.textView setFrameSize:NSMakeSize(MAX(120,scroll.contentSize.width),MAX(640,scroll.contentSize.height))];
}
- (BOOL)command:(NSDictionary *)command render:(BOOL)render {
    NSError *error = nil;
    // Fault-finding aid, off unless LEANWRITE_TRACE names a file: one line per
    // request sent to the engine (never the text, only its length) and per refusal.
    const char *trace = getenv("LEANWRITE_TRACE");
    // With Track Changes on, formatting the selection is recorded as a tracked
    // change: the engine has a tracked form of each formatting command.
    NSDictionary *tracked = @{@"format":@"formatTracked",@"setStyle":@"setStyleTracked",@"resize":@"resizeTracked"};
    if (tracked[command[@"op"]] && [self.state[@"tracking"] boolValue] && ![self.state[@"first"] isEqual:self.state[@"last"]]) {
        NSMutableDictionary *changed = [command mutableCopy]; changed[@"op"] = tracked[command[@"op"]]; command = changed;
    }
    NSDictionary *state = [self.core send:command error:&error];
    if (trace) {
        FILE *log = fopen(trace,"a");
        if (log) {
            fprintf(log,"%s first=%s last=%s textLength=%lu tracking=%d revisions=%lu selection=%s..%s -> %s\n",[command[@"op"] description].UTF8String,
                [command[@"first"] description].UTF8String ?: "-",[command[@"last"] description].UTF8String ?: "-",(unsigned long)[command[@"text"] length],
                [self.state[@"tracking"] boolValue],(unsigned long)[self.state[@"revisions"] count],[self.state[@"first"] description].UTF8String,[self.state[@"last"] description].UTF8String,
                state ? "ok" : (error.localizedDescription.UTF8String ?: "refused"));
            // For a formatting request: which settings it names, and who asked.
            if ([command[@"op"] hasPrefix:@"setStyle"] || [command[@"op"] hasPrefix:@"format"]) {
                fprintf(log,"    settings: %s\n",[[command.allKeys sortedArrayUsingSelector:@selector(compare:)] componentsJoinedByString:@" "].UTF8String);
                NSArray<NSString *> *stack = [NSThread callStackSymbols];
                for (NSUInteger i = 1; i < MIN(stack.count,(NSUInteger)14); i++) fprintf(log,"    %s\n",stack[i].UTF8String);
            }
            fclose(log);
        }
    }
    if (!state) { [self showError:error]; return NO; }
    // The engine has no clock and no user name. New tracked changes get the
    // time, and the name from the settings (never in Private mode).
    for (NSDictionary *revision in state[@"revisions"]) if (![revision[@"date"] length]) {
        NSDateFormatter *format = [NSDateFormatter new]; format.locale = [NSLocale localeWithLocaleIdentifier:@"en_US_POSIX"]; format.dateFormat = @"yyyy-MM-dd HH:mm";
        NSString *author = [self privateMode] ? @"" : (state[@"preferences"][@"author"] ?: @"");
        NSDictionary *stamped = [self.core send:@{@"op":@"stampRevisions",@"author":author,@"date":[format stringFromDate:NSDate.date]} error:NULL];
        if (stamped) state = stamped;
        break;
    }
    self.state = state;
    self.showingState++;
    if (render) [self applyState]; else [self updateStatus];
    self.showingState--;
    return YES;
}
- (void)updateStatus {
    BOOL dirty = [self.state[@"dirty"] boolValue];
    NSString *name = self.fileURL ? self.fileURL.lastPathComponent : self.untitledName;
    self.window.title = [NSString stringWithFormat:@"%@ — LeanWrite",name];
    self.window.documentEdited = dirty;
    self.window.representedURL = self.fileURL;
    [NSApp changeWindowsItem:self.window title:self.window.title filename:NO];
    // The last part names the kind of file the document is saved in.
    NSString *extension = self.fileURL.pathExtension.lowercaseString;
    NSDictionary *kinds = @{@"docx":@"Word file",@"odt":@"OpenDocument file",@"pages":@"Pages file",@"txt":@"Plain text file",@"rtf":@"Rich Text file",@"html":@"Web page",@"htm":@"Web page"};
    self.status.stringValue = [NSString stringWithFormat:@"%@   ·   %@   ·   %@",
        [self countSummary],dirty ? @"Unsaved changes" : (self.fileURL ? @"Saved" : @"New document"),kinds[extension ?: @""] ?: @"LeanWrite document"];
    if (self.scrollView && fabs(self.scrollView.magnification-1) > 0.01) self.status.stringValue = [self.status.stringValue stringByAppendingFormat:@"   ·   %ld%%",lround(self.scrollView.magnification*100)];
    [self schedulePageCount];
    if([self privateMode])self.status.stringValue=[self.status.stringValue stringByAppendingString:@"   ·   Private mode"];
    self.privateIcon.hidden = ![self privateMode];
    if(self.importedInterchange)self.status.stringValue=[self.status.stringValue stringByAppendingString:@"   ·   Imported"];
    if([self.status respondsToSelector:@selector(setToolTip:)])self.status.toolTip=self.importedInterchange?@"Imported: this file was converted from another program's format, so complex features may have been simplified. Save as a .leanwrite file to keep everything LeanWrite can do.":nil;
    self.rulerView.needsDisplay = YES;
    self.updatingControls = YES;
    NSDictionary *style = self.state[@"typing"];
    NSArray *keys = @[@"bold",@"italic",@"underline"];
    for (NSUInteger i=0;i<3;i++) self.formatButtons[i].state = [style[keys[i]] boolValue] ? NSControlStateValueOn : NSControlStateValueOff;
    self.fontChooser.stringValue = style[@"font"] ?: @"Helvetica";
    self.sizeChooser.stringValue = [NSString stringWithFormat:@"%g",style[@"size"] ? [style[@"size"] doubleValue]/2.0 : 12];
    self.colorWell.color = LWAttributes(style)[NSForegroundColorAttributeName];
    NSUInteger alignment = [@[@"left",@"center",@"right",@"justify"] indexOfObject:style[@"alignment"] ?: @"left"];
    self.alignmentChooser.selectedSegment = alignment == NSNotFound ? 0 : alignment;
    if ([self.styleChooser respondsToSelector:@selector(selectItemWithTitle:)]) [self.styleChooser selectItemWithTitle:[self currentParagraphStyle]];
    self.updatingControls = NO;
}
- (void)applyState {
    self.applying = YES;
    NSMutableAttributedString *shown = [LWAttributedDocument(self.state) mutableCopy];
    LWShowTrackedDeletions(shown,self.state);
    [self.textView.textStorage setAttributedString:shown];
    // Lay the whole text out afresh. Without this a table that comes back
    // (for example by undoing Delete Table) could be drawn with a row missing.
    if ([self.textView isKindOfClass:NSTextView.class]) {
        NSRange all = NSMakeRange(0,self.textView.textStorage.length);
        [self.textView.layoutManager invalidateLayoutForCharacterRange:all actualCharacterRange:NULL];
        [self.textView.layoutManager invalidateDisplayForCharacterRange:all];
        self.textView.needsDisplay = YES;
    }
    // A last, empty list item has no character to carry its bullet or number.
    if ([self.textView isKindOfClass:NSTextView.class] && [self.textView.layoutManager isKindOfClass:LWListLayoutManager.class]) {
        LWListLayoutManager *lists = (LWListLayoutManager *)self.textView.layoutManager;
        lists.trailingMarker = nil;
        for (NSArray *marker in self.state[@"markers"])
            if ([marker isKindOfClass:NSArray.class] && marker.count == 2 && [marker[0] isEqual:self.state[@"characters"]]) lists.trailingMarker = marker[1];
        lists.trailingAttributes = LWAttributes(self.state[@"typing"]);
    }
    [self placeFloats];
    NSString *text = self.textView.string;
    NSUInteger a = LWUTF16Index(text,[self.state[@"first"] unsignedIntegerValue]);
    NSUInteger b = LWUTF16Index(text,[self.state[@"last"] unsignedIntegerValue]);
    [self.textView setSelectedRange:NSMakeRange(a,b-a)];
    self.textView.typingAttributes = LWAttributes(self.state[@"typing"]);
    [self.textView scrollRangeToVisible:self.textView.selectedRange];
    self.applying = NO;
    [self applySpellingMarks];
    [self updateStatus];
}
// Underline the words the Lean checker reported. The marks are drawn over the
// text and are not part of it, so they are never saved, copied or printed.
- (void)applySpellingMarks {
    NSString *text = self.textView.string;
    NSMutableArray<NSValue *> *ranges = [NSMutableArray array];
    NSUInteger scalar = 0, i = 0;
    NSUInteger (^advance)(NSUInteger) = ^NSUInteger(NSUInteger at) {
        return at + ((CFStringIsSurrogateHighCharacter([text characterAtIndex:at]) && at+1 < text.length) ? 2 : 1);
    };
    for (NSArray *range in self.state[@"misspelled"]) {
        NSUInteger first = [range[0] unsignedIntegerValue], last = [range[1] unsignedIntegerValue];
        while (i < text.length && scalar < first) { i = advance(i); scalar++; }
        NSUInteger start = i;
        while (i < text.length && scalar < last) { i = advance(i); scalar++; }
        if (i > start) [ranges addObject:[NSValue valueWithRange:NSMakeRange(start,i-start)]];
    }
    self.spellingRanges = ranges;
    if (![self.textView respondsToSelector:@selector(layoutManager)]) return;
    NSLayoutManager *layout = self.textView.layoutManager;
    NSRange all = NSMakeRange(0,text.length);
    [layout removeTemporaryAttribute:NSUnderlineStyleAttributeName forCharacterRange:all];
    [layout removeTemporaryAttribute:NSUnderlineColorAttributeName forCharacterRange:all];
    NSDictionary *mark = @{NSUnderlineStyleAttributeName:@(NSUnderlineStyleThick|NSUnderlineStylePatternDot),
                           NSUnderlineColorAttributeName:NSColor.systemRedColor};
    for (NSValue *value in ranges) [layout addTemporaryAttributes:mark forCharacterRange:value.rangeValue];
}
- (void)addSpellingSuggestionsAt:(NSUInteger)index toMenu:(NSMenu *)menu {
    for (NSValue *value in self.spellingRanges) {
        NSRange range = value.rangeValue;
        if (index < range.location || index > NSMaxRange(range) || NSMaxRange(range) > self.textView.string.length) continue;
        NSString *word = [self.textView.string substringWithRange:range];
        NSArray *list = [self.core send:@{@"op":@"suggest",@"word":word} error:NULL][@"suggestions"];
        NSInteger at = 0;
        if (!list.count) {
            NSMenuItem *none = [[NSMenuItem alloc] initWithTitle:@"No spelling suggestions" action:nil keyEquivalent:@""];
            none.enabled = NO; [menu insertItem:none atIndex:at++];
        }
        for (NSString *suggestion in list) {
            NSMenuItem *item = [[NSMenuItem alloc] initWithTitle:suggestion action:@selector(useSuggestion:) keyEquivalent:@""];
            item.target = self; item.representedObject = @[value,suggestion];
            [menu insertItem:item atIndex:at++];
        }
        [menu insertItem:[NSMenuItem separatorItem] atIndex:at];
        return;
    }
}
- (void)useSuggestion:(NSMenuItem *)item {
    NSRange range = [item.representedObject[0] rangeValue];
    NSString *text = self.textView.string;
    if (NSMaxRange(range) > text.length) return;
    [self command:@{@"op":@"replace",@"first":@(LWScalarIndex(text,range.location)),@"last":@(LWScalarIndex(text,NSMaxRange(range))),@"text":item.representedObject[1]} render:YES];
}
- (void)syncSelection {
    if (self.applying) return;
    NSRange r = self.textView.selectedRange;
    NSUInteger a = LWScalarIndex(self.textView.string,r.location);
    NSUInteger b = LWScalarIndex(self.textView.string,NSMaxRange(r));
    if (a == [self.state[@"first"] unsignedIntegerValue] && b == [self.state[@"last"] unsignedIntegerValue]) return;
    [self command:@{@"op":@"select",@"first":@(a),@"last":@(b)} render:NO];
    self.textView.typingAttributes = LWAttributes(self.state[@"typing"]);
}
- (void)textViewDidChangeSelection:(NSNotification *)notification { [self syncSelection]; }
- (BOOL)textView:(NSTextView *)view shouldChangeTextInRange:(NSRange)range replacementString:(NSString *)replacement {
    if (self.applying) return YES;
    if (!replacement) return NO;
    [self syncSelection];
    NSString *text = view.string;
    if (range.location > 0 && range.location < text.length && CFStringIsSurrogateLowCharacter([text characterAtIndex:range.location])) { range.location--; range.length++; }
    if (NSMaxRange(range) < text.length && NSMaxRange(range) > 0 && CFStringIsSurrogateLowCharacter([text characterAtIndex:NSMaxRange(range)])) range.length++;
    // In a list item: Return on an empty item ends the list, and Tab at the
    // start of an item moves it a level deeper.
    if (range.length == 0 && [self.state[@"typing"][@"list"] integerValue]) {
        if ([replacement isEqual:@"\n"] && [self cursorInEmptyParagraph]) { [self list:@"none"]; return NO; }
        if ([replacement isEqual:@"\t"] && [self cursorAtParagraphStart]) { [self list:@"deeper"]; return NO; }
    }
    // "type" is a replacement to which the Lean engine applies smart quotes
    // and dashes when those are switched on. Nothing is substituted here.
    [self command:@{@"op":@"type",@"first":@(LWScalarIndex(text,range.location)),@"last":@(LWScalarIndex(text,NSMaxRange(range))),@"text":replacement} render:YES];
    return NO;
}
- (void)undoEdit:(id)sender { [self command:@{@"op":@"undo"} render:YES]; }
- (void)redoEdit:(id)sender { [self command:@{@"op":@"redo"} render:YES]; }
- (void)format:(NSString *)kind {
    [self syncSelection];
    [self command:@{@"op":@"format",@"kind":kind} render:YES];
    [self.window makeFirstResponder:self.textView];
}
- (void)bold:(id)sender { [self format:@"bold"]; }
- (void)italic:(id)sender { [self format:@"italic"]; }
- (void)underline:(id)sender { [self format:@"underline"]; }
- (void)strikethrough:(id)sender { [self format:@"strike"]; }
- (void)applyFontFamily:(NSString *)family {
    // Selection synchronization refreshes the toolbar. Capture its submitted
    // value before this call, otherwise the old selection's font replaces it.
    NSString *chosen = [family copy];
    [self syncSelection];
    [self command:@{@"op":@"setStyle",@"font":chosen} render:YES];
}
// Whether the event being handled is the Return or Enter key: the one way of
// leaving the font and size fields that is certainly a request.
- (BOOL)pressedReturn {
    NSEvent *event = NSApp.currentEvent;
    return event.type == NSEventTypeKeyDown && (event.keyCode == 36 || event.keyCode == 76);
}
- (void)changeFamily:(id)sender {
    if (self.updatingControls) return;
    NSString *chosen = [self.fontChooser.stringValue copy];
    // The field also reports when it merely stops being edited. With nothing
    // new chosen that is not a request to format anything.
    if (![self pressedReturn] && [chosen isEqual:self.state[@"typing"][@"font"] ?: @"Helvetica"]) return;
    [self applyFontFamily:chosen];
    [self.window makeFirstResponder:self.textView];
}
- (void)comboBoxSelectionDidChange:(NSNotification *)notification {
    if (notification.object != self.fontChooser || self.updatingControls || self.applying) return;
    // The popup's selected object is authoritative even before AppKit has
    // committed that selection to the editable field's stringValue.
    id chosen = self.fontChooser.objectValueOfSelectedItem;
    if ([chosen isKindOfClass:NSString.class]) [self applyFontFamily:chosen];
}
- (void)changeSize:(id)sender {
    double size = 0;
    NSScanner *scan = [NSScanner scannerWithString:self.sizeChooser.stringValue];
    if (![scan scanDouble:&size] || !scan.isAtEnd || !isfinite(size) || size < 1 || size > 200) { [self showError:LWError(@"Choose a font size from 1 to 200 points.")]; [self updateStatus]; return; }
    // As for the font: an unchanged size is not a request.
    if (self.updatingControls || (![self pressedReturn] && lround(size*2) == (self.state[@"typing"][@"size"] ? [self.state[@"typing"][@"size"] integerValue] : 24))) return;
    [self syncSelection];
    [self command:@{@"op":@"setStyle",@"size":@(lround(size*2))} render:YES];
    [self.window makeFirstResponder:self.textView];
}
- (void)changeColor:(id)sender {
    // Showing the current colour in the toolbar or the colour panel is not a
    // request to change it. Without this, an open colour panel turned
    // Automatic Text Color and Clear Formatting straight back into black.
    if (self.updatingControls || self.showingState > 0) return;
    NSColor *color = [sender color];
    color = [color colorUsingColorSpace:NSColorSpace.sRGBColorSpace];
    if (!color) return;
    NSString *hex = [NSString stringWithFormat:@"#%02x%02x%02x",(int)lround(color.redComponent*255),(int)lround(color.greenComponent*255),(int)lround(color.blueComponent*255)];
    [self syncSelection];
    [self command:@{@"op":@"setStyle",@"color":hex} render:YES];
}
- (void)chooseTextColor:(id)sender {
    NSColorPanel *panel = [NSColorPanel sharedColorPanel];
    panel.color = LWAttributes(self.state[@"typing"])[NSForegroundColorAttributeName];
    panel.showsAlpha = NO;
    panel.continuous = NO;
    panel.target = self;
    panel.action = @selector(changeColor:);
    LWColorPanelOwner = self;
    [panel orderFront:nil];
}
- (void)automaticTextColor:(id)sender {
    [self syncSelection];
    [self command:@{@"op":@"setStyle",@"color":@"auto"} render:YES];
}
- (void)align:(NSString *)alignment {
    [self syncSelection];
    [self command:@{@"op":@"paragraph",@"alignment":alignment} render:YES];
    [self.window makeFirstResponder:self.textView];
}
- (void)changeAlignment:(id)sender {
    NSInteger selected = self.alignmentChooser.selectedSegment;
    NSArray *alignments = @[@"left",@"center",@"right",@"justify"];
    if (selected < 0 || selected >= (NSInteger)alignments.count) return;
    [self align:alignments[selected]];
}
- (void)alignLeft:(id)sender { [self align:@"left"]; }
- (void)alignCenter:(id)sender { [self align:@"center"]; }
- (void)alignRight:(id)sender { [self align:@"right"]; }
- (void)alignJustified:(id)sender { [self align:@"justify"]; }
- (void)list:(NSString *)kind {
    [self syncSelection];
    // Automatic lists: the engine keeps the kind and level with each
    // paragraph and works out the bullets and numbers.
    [self command:@{@"op":@"setList",@"kind":kind} render:YES];
    [self.window makeFirstResponder:self.textView];
}
- (void)listDeeper:(id)sender { [self list:@"deeper"]; }
- (void)listShallower:(id)sender { [self list:@"shallower"]; }
// Whether the cursor stands at the start of its paragraph, with nothing selected.
- (BOOL)cursorAtParagraphStart {
    NSRange selection = self.textView.selectedRange;
    return selection.length == 0 && (selection.location == 0 || [self.textView.string characterAtIndex:selection.location-1] == '\n');
}
- (BOOL)cursorInEmptyParagraph {
    NSRange selection = self.textView.selectedRange; NSString *text = self.textView.string;
    return [self cursorAtParagraphStart] && (selection.location == text.length || [text characterAtIndex:selection.location] == '\n');
}
// Keys in a list item: Shift-Tab moves it a level up; Backspace at its start
// makes it an ordinary paragraph.
- (BOOL)textView:(NSTextView *)view doCommandBySelector:(SEL)selector {
    if (self.applying) return NO;
    [self syncSelection];
    // In a table, Tab and Shift+Tab go to the next and previous cell and select what is in it.
    if ((selector == @selector(insertTab:) || selector == @selector(insertBacktab:)) && [self currentTable])
        return [self moveToTableCell:selector == @selector(insertTab:) ? 1 : -1];
    if (![self.state[@"typing"][@"list"] integerValue]) return NO;
    if (selector == @selector(insertBacktab:)) { [self list:@"shallower"]; return YES; }
    if (selector == @selector(deleteBackward:) && [self cursorAtParagraphStart]) { [self list:@"none"]; return YES; }
    return NO;
}
- (void)bulletList:(id)sender { [self list:@"bullet"]; }
- (void)numberList:(id)sender { [self list:@"number"]; }
- (void)removeList:(id)sender { [self list:@"none"]; }
- (void)paragraphOptions:(id)sender {
    [self syncSelection];
    NSDictionary *style = self.state[@"typing"];
    NSAlert *alert = [NSAlert new];
    alert.messageText = @"Paragraph formatting";
    alert.informativeText = @"Applies to every paragraph touched by the selection. Indents and spacing are in points.";
    [alert addButtonWithTitle:@"Apply"];
    [alert addButtonWithTitle:@"Cancel"];
    NSView *view = [[NSView alloc] initWithFrame:NSMakeRect(0,0,390,250)];
    NSArray *labels = @[@"Left indent",@"First-line offset",@"Right indent",@"Space before",@"Space after"];
    NSArray *keys = @[@"indent",@"firstIndent",@"rightIndent",@"spaceBefore",@"spaceAfter"];
    NSMutableArray<NSTextField *> *fields = [NSMutableArray array];
    for (NSUInteger i=0;i<keys.count;i++) {
        CGFloat y = 216-i*34;
        NSTextField *label = [NSTextField labelWithString:labels[i]];
        label.frame = NSMakeRect(0,y,210,24); [view addSubview:label];
        NSTextField *field = [NSTextField textFieldWithString:[NSString stringWithFormat:@"%g",[style[keys[i]] doubleValue]/20.0]];
        field.frame = NSMakeRect(225,y,120,24); [view addSubview:field]; [fields addObject:field];
        [field setAccessibilityLabel:labels[i]];
    }
    NSPopUpButton *mode = [[NSPopUpButton alloc] initWithFrame:NSMakeRect(0,20,210,26) pullsDown:NO];
    [mode addItemsWithTitles:@[@"Line spacing: multiple",@"Line spacing: at least (pt)"]];
    BOOL multiple = style[@"lineMultiple"] ? [style[@"lineMultiple"] boolValue] : YES;
    [mode selectItemAtIndex:multiple ? 0 : 1];
    [view addSubview:mode];
    double spacing = style[@"lineSpacing"] ? [style[@"lineSpacing"] doubleValue] : 240;
    NSTextField *line = [NSTextField textFieldWithString:[NSString stringWithFormat:@"%g",spacing/(multiple ? 240.0 : 20.0)]];
    line.frame = NSMakeRect(225,20,120,24); [view addSubview:line];
    [line setAccessibilityLabel:@"Line spacing amount"];
    alert.accessoryView = view;
    if ([alert runModal] != NSAlertFirstButtonReturn) return;
    NSMutableDictionary *command = [@{@"op":@"paragraph"} mutableCopy];
    for (NSUInteger i=0;i<keys.count;i++) {
        NSScanner *scan = [NSScanner scannerWithString:fields[i].stringValue];
        double value = 0;
        if (![scan scanDouble:&value] || !scan.isAtEnd || !isfinite(value) || fabs(value)>720 || (i>1 && value<0)) {
            [self showError:LWError(@"Enter valid point values between -720 and 720; right indent and paragraph spacing cannot be negative.")]; return;
        }
        command[keys[i]] = @(lround(value*20));
    }
    NSScanner *scan = [NSScanner scannerWithString:line.stringValue];
    double value = 0;
    if (![scan scanDouble:&value] || !scan.isAtEnd || !isfinite(value) || value<=0 || value>720) {
        [self showError:LWError(@"Enter a positive line spacing value.")]; return;
    }
    multiple = mode.indexOfSelectedItem == 0;
    command[@"lineMultiple"] = @(multiple);
    command[@"lineSpacing"] = @(lround(value*(multiple ? 240 : 20)));
    [self command:command render:YES];
}
- (BOOL)privateMode { return [self.state[@"preferences"][@"privateMode"] boolValue]; }
// Called after a preference has been set in this document's Lean state.
- (void)preferencesChanged {
    if (([self privateMode] || !self.application.recoveryEnabled) && self.recoveryURL) [[NSFileManager defaultManager] removeItemAtURL:self.recoveryURL error:NULL];
    if ([self.state[@"preferences"][@"checkSpelling"] boolValue]) {
        NSDictionary *withWords = [self.core loadSpellingWords];
        if (withWords) self.state = withWords;
    }
    [self applySpellingMarks];
    [self updateStatus];
}
// Copy the selection. In Private mode it goes only to the application's own
// buffer; otherwise to the system clipboard, shared with other applications.
- (BOOL)copyToClipboard:(NSError **)error {
    if ([self privateMode]) {
        NSDictionary *buffer = LWCopySelectionInternal(self.core,error);
        if (!buffer) return NO;
        self.application.internalClipboard = buffer;
        self.application.internalClipboardChange = NSPasteboard.generalPasteboard.changeCount;
        return YES;
    }
    if (!LWCopySelection(self.core,NSPasteboard.generalPasteboard,error)) return NO;
    self.application.internalClipboard = nil;
    return YES;
}
- (void)copySelection:(id)sender {
    [self syncSelection];
    if (self.textView.selectedRange.length == 0) { NSBeep(); return; }
    NSError *error = nil;
    if (![self copyToClipboard:&error]) [self showError:error];
}
- (void)cutSelection:(id)sender {
    [self syncSelection];
    if (self.textView.selectedRange.length == 0) { NSBeep(); return; }
    NSError *error = nil;
    if (![self copyToClipboard:&error]) { [self showError:error]; return; }
    [self command:@{@"op":@"replace",@"first":self.state[@"first"],@"last":self.state[@"last"],@"text":@""} render:YES];
}
// Paste the most recent copy: the internal buffer, unless something has been
// copied to the system clipboard (in any application) since it was filled.
- (BOOL)pasteMostRecentPlain:(BOOL)plain {
    NSDictionary *buffer = self.application.internalClipboard;
    if (buffer && NSPasteboard.generalPasteboard.changeCount == self.application.internalClipboardChange) {
        [self syncSelection];
        return [self command:LWPasteInternalCommand(buffer,plain,[self.state[@"first"] unsignedIntegerValue],[self.state[@"last"] unsignedIntegerValue]) render:YES];
    }
    return [self pasteFromPasteboard:NSPasteboard.generalPasteboard plain:plain];
}
- (BOOL)pasteFromPasteboard:(NSPasteboard *)pasteboard plain:(BOOL)plain {
    [self syncSelection];
    // A picture on the clipboard with no text beside it is pasted as an image.
    if (!plain && ![pasteboard availableTypeFromArray:@[NSPasteboardTypeString,NSPasteboardTypeRTF]]) {
        NSData *picture = LWPasteboardPicture(pasteboard);
        if (picture) return [self insertImageData:picture caption:@"" width:0];
    }
    NSError *error = nil;
    NSDictionary *command = LWPasteCommand(pasteboard,plain,[self.state[@"first"] unsignedIntegerValue],[self.state[@"last"] unsignedIntegerValue],&error);
    if (!command) { [self showError:error]; return NO; }
    return [self command:command render:YES];
}
- (void)pasteSelection:(id)sender { [self pasteMostRecentPlain:NO]; }
- (void)pastePlain:(id)sender { [self pasteMostRecentPlain:YES]; }
- (void)buildFindPanel {
    self.findPanel = [[NSPanel alloc] initWithContentRect:NSMakeRect(0,0,560,195)
        styleMask:NSWindowStyleMaskTitled|NSWindowStyleMaskClosable|NSWindowStyleMaskUtilityWindow
        backing:NSBackingStoreBuffered defer:NO];
    self.findPanel.title = @"Find and Replace";
    self.findPanel.delegate = self;
    self.findPanel.releasedWhenClosed = NO;
    self.findPanel.floatingPanel = YES;
    NSView *view = self.findPanel.contentView;
    NSTextField *findLabel = [NSTextField labelWithString:@"Find"];
    findLabel.frame = NSMakeRect(18,151,70,24); [view addSubview:findLabel];
    self.findField = [NSTextField textFieldWithString:@""];
    self.findField.frame = NSMakeRect(95,151,440,24);
    self.findField.target = self; self.findField.action = @selector(findNext:);
    [self.findField setAccessibilityLabel:@"Find text"]; [view addSubview:self.findField];
    NSTextField *replaceLabel = [NSTextField labelWithString:@"Replace"];
    replaceLabel.frame = NSMakeRect(18,116,70,24); [view addSubview:replaceLabel];
    self.replaceField = [NSTextField textFieldWithString:@""];
    self.replaceField.frame = NSMakeRect(95,116,440,24);
    [self.replaceField setAccessibilityLabel:@"Replacement text"]; [view addSubview:self.replaceField];
    self.caseSensitive = [NSButton checkboxWithTitle:@"Match case" target:nil action:nil];
    self.caseSensitive.frame = NSMakeRect(95,83,115,24); self.caseSensitive.state = NSControlStateValueOn;
    [view addSubview:self.caseSensitive];
    self.wholeWords = [NSButton checkboxWithTitle:@"Whole words" target:nil action:nil];
    self.wholeWords.frame = NSMakeRect(215,83,120,24); [view addSubview:self.wholeWords];
    self.wildcards = [NSButton checkboxWithTitle:@"Wildcards (? and *)" target:nil action:nil];
    self.wildcards.frame = NSMakeRect(345,83,190,24);
    self.wildcards.toolTip = @"? stands for any one character and * for any run of characters on a line. Put a backslash before ? or * to search for the character itself.";
    [view addSubview:self.wildcards];
    NSArray *buttons = @[@[@"Previous",@"findPrevious:"],@[@"Next",@"findNext:"],@[@"Replace",@"replaceMatch:"],@[@"Replace All",@"replaceAll:"]];
    for (NSUInteger i=0;i<buttons.count;i++) {
        NSButton *button = [NSButton buttonWithTitle:buttons[i][0] target:self action:NSSelectorFromString(buttons[i][1])];
        button.frame = NSMakeRect(95+i*110,43,104,30); [view addSubview:button];
    }
    self.findStatus = [NSTextField labelWithString:@"Wraps at the end of the document. Wildcards: ? is any one character, * any run of characters."];
    self.findStatus.frame = NSMakeRect(18,10,520,24);
    self.findStatus.font = [NSFont systemFontOfSize:11]; self.findStatus.textColor = NSColor.secondaryLabelColor;
    [view addSubview:self.findStatus];
}
- (void)showFind:(id)sender {
    if (!self.findPanel) [self buildFindPanel];
    self.application.activeDocument = self;
    [self.findPanel center];
    [self.findPanel makeKeyAndOrderFront:nil];
    [self.findPanel makeFirstResponder:self.findField];
}
- (BOOL)canSearch {
    if (!self.findPanel || self.findField.stringValue.length == 0) { [self showFind:nil]; return NO; }
    [self syncSelection];
    return YES;
}
// A search request. With Whole Words or Wildcards on it names the engine's
// pattern search; otherwise the plain search, exactly as before.
- (NSDictionary *)searchCommand:(NSString *)plain fields:(NSDictionary *)fields {
    BOOL whole = self.wholeWords.state == NSControlStateValueOn, wild = self.wildcards.state == NSControlStateValueOn;
    NSMutableDictionary *command = [fields mutableCopy];
    command[@"query"] = self.findField.stringValue;
    command[@"caseSensitive"] = @((BOOL)(self.caseSensitive.state == NSControlStateValueOn));
    if (whole || wild) {
        command[@"op"] = [plain isEqual:@"find"] ? @"findWith" : [plain stringByAppendingString:@"With"];
        command[@"wholeWords"] = @(whole); command[@"wildcards"] = @(wild);
    } else command[@"op"] = plain;
    return command;
}
- (void)findBackwards:(BOOL)backwards {
    if (![self canSearch]) return;
    if ([self command:[self searchCommand:@"find" fields:@{@"backwards":@(backwards)}] render:YES]) {
        self.findStatus.stringValue = [self.state[@"found"] boolValue]
            ? [NSString stringWithFormat:@"%@ matches — selected the %@ match.",self.state[@"matchCount"] ?: @0,backwards ? @"previous" : @"next"]
            : @"No matches.";
    }
}
- (void)findNext:(id)sender { [self findBackwards:NO]; }
- (void)findPrevious:(id)sender { [self findBackwards:YES]; }
- (void)replaceMatch:(id)sender {
    if (![self canSearch]) return;
    if ([self command:[self searchCommand:@"replaceMatch" fields:@{@"replacement":self.replaceField.stringValue}] render:YES]) {
        NSUInteger count = [self.state[@"replaced"] unsignedIntegerValue];
        self.findStatus.stringValue = count ? @"Replaced the selected match. Use Next to continue." : @"Select a match with Next before replacing.";
    }
}
- (void)replaceAll:(id)sender {
    if (![self canSearch]) return;
    if ([self command:[self searchCommand:@"replaceAll" fields:@{@"replacement":self.replaceField.stringValue}] render:YES]) {
        self.findStatus.stringValue = [NSString stringWithFormat:@"Replaced %@ matches. Undo restores them together.",self.state[@"replaced"] ?: @0];
    }
}
- (BOOL)validateMenuItem:(NSMenuItem *)item {
    SEL action = NSSelectorFromString(item.representedObject ?: NSStringFromSelector(item.action));
    // Table commands need the cursor in a table.
    if ([NSStringFromSelector(action) hasPrefix:@"table"] && [self respondsToSelector:@selector(currentTable)]) return [self currentTable] != nil;
    // Image commands need an image: selected, or directly before the cursor.
    if (action == @selector(rotateImageRight:) || action == @selector(rotateImageLeft:) || action == @selector(imageSettings:)) return [self selectedImage] != nil;
    if (action == @selector(toggleTracking:)) item.state=[self.state[@"tracking"] boolValue]?NSControlStateValueOn:NSControlStateValueOff;
    if (action == @selector(toggleSpelling:)) item.state=[self.state[@"preferences"][@"checkSpelling"] boolValue]?NSControlStateValueOn:NSControlStateValueOff;
    if (action == @selector(toggleInvisibles:)) item.state=([self.textView.layoutManager isKindOfClass:LWLayoutManager.class] && ((LWLayoutManager *)self.textView.layoutManager).showInvisibles)?NSControlStateValueOn:NSControlStateValueOff;
    if (action == @selector(toggleRuler:)) item.title=self.rulerView.hidden?@"Show Ruler":@"Hide Ruler";
    if (action == @selector(toggleToolbar:)) item.title=self.toolbarView.hidden?@"Show Toolbar":@"Hide Toolbar";
    if (action == @selector(toggleStatusBar:)) item.title=self.status.hidden?@"Show Status Bar":@"Hide Status Bar";
    if (action == @selector(revertDocument:)) return self.fileURL != nil;
    if (action == @selector(pasteStyle:)) return self.application.copiedStyle != nil;
    if (action == @selector(strikethrough:)) item.state=[self.state[@"typing"][@"strike"] boolValue]?NSControlStateValueOn:NSControlStateValueOff;
    if (action == @selector(superscript:)) item.state=[self.state[@"typing"][@"position"] integerValue]==1?NSControlStateValueOn:NSControlStateValueOff;
    if (action == @selector(subscript:)) item.state=[self.state[@"typing"][@"position"] integerValue]==2?NSControlStateValueOn:NSControlStateValueOff;
    if (action == @selector(highlight:)) item.state=[LWHighlightNames() indexOfObject:item.title]==(NSUInteger)[self.state[@"typing"][@"highlight"] integerValue]?NSControlStateValueOn:NSControlStateValueOff;
    if (action == @selector(paragraphStyle:)) item.state=[item.title isEqual:[self currentParagraphStyle]]?NSControlStateValueOn:NSControlStateValueOff;
    if (action == @selector(undoEdit:)) return [self.state[@"canUndo"] boolValue];
    if (action == @selector(redoEdit:)) return [self.state[@"canRedo"] boolValue];
    return YES;
}
- (NSInteger)confirmForeignOverwrite:(NSURL *)url {
    if(self.smokeMode)return 0;
    NSAlert *alert=[NSAlert new];
    alert.messageText=[NSString stringWithFormat:@"Overwrite “%@”?",url.lastPathComponent];
    alert.informativeText=@"This file was not created by LeanWrite, or it has changed outside LeanWrite. If it was edited in another app, unsupported information may be lost when it is saved here. Choosing a new filename is safer.";
    [alert addButtonWithTitle:@"Choose New Filename…"];
    [alert addButtonWithTitle:@"Overwrite"];
    [alert addButtonWithTitle:@"Cancel"];
    NSModalResponse result=[alert runModal];
    return result==NSAlertFirstButtonReturn?2:result==NSAlertSecondButtonReturn?1:0;
}
- (NSInteger)confirmChangedOnDisk:(NSURL *)url {
    if(self.smokeMode)return 0;
    NSAlert *alert=[NSAlert new];
    alert.messageText=[NSString stringWithFormat:@"“%@” has changed on disk",url.lastPathComponent];
    alert.informativeText=@"Another program changed this file after LeanWrite opened or last saved it. Saving here replaces that version with yours. Choosing a new filename keeps both.";
    [alert addButtonWithTitle:@"Choose New Filename…"];
    [alert addButtonWithTitle:@"Overwrite"];
    [alert addButtonWithTitle:@"Cancel"];
    NSModalResponse result=[alert runModal];
    return result==NSAlertFirstButtonReturn?2:result==NSAlertSecondButtonReturn?1:0;
}
- (void)tableBackgroundMenu:(id)sender { (void)sender; }
- (void)showImportNotice:(NSString *)notice {
    if (self.smokeMode || self.application.smokeMode) return;
    NSAlert *alert = [NSAlert new];
    alert.alertStyle = NSAlertStyleInformational;
    alert.messageText = @"Not everything in this file was brought in";
    alert.informativeText = notice;
    [alert runModal];
}
- (BOOL)confirmLossyExport:(NSURL *)url {
    if(self.smokeMode)return NO;
    NSAlert *alert=[NSAlert new];alert.messageText=@"Export a converted copy?";
    alert.informativeText=@"This format may simplify document structure, review information, page settings, or formatting. Notes are exported as readable text. Highlight colours are not carried into Word or Pages files. Automatic list bullets and numbers become ordinary text. Use the native .leanwrite format to retain all LeanWrite features. Exporting the copy leaves this document open with any unsaved changes.";
    [alert addButtonWithTitle:@"Cancel"];
    [alert addButtonWithTitle:@"Export Copy"];
    return [alert runModal]==NSAlertSecondButtonReturn;
}
- (BOOL)saveURL:(NSURL *)url error:(NSError **)error {
    NSURL *canonical = url.URLByStandardizingPath.URLByResolvingSymlinksInPath;
    for (LWController *other in self.application.documents) {
        if (other != self && [other.fileURL.URLByStandardizingPath.URLByResolvingSymlinksInPath isEqual:canonical]) {
            if (error) *error = LWError(@"That file is already open in another LeanWrite window. Choose a different filename.");
            return NO;
        }
    }
    NSString *ext=url.pathExtension.lowercaseString;
    BOOL native=LWIsNativeExtension(ext),office=LWIsOfficeExtension(ext);
    if (!native && !office && ![ext isEqual:@"rtf"]) { if(error)*error=LWError(@"Choose .leanwrite, .docx, .pages, .odt, .rtf, .txt, or .html."); return NO; }
    NSString *observed=LWFileDigest(url);
    if(office && [NSFileManager.defaultManager fileExistsAtPath:url.path] && !LWIsUnchangedOwnFile(url)){
        NSInteger decision=[self confirmForeignOverwrite:url];
        if(decision==2 && [self chooseSaveAs])return YES;
        if(decision!=1){if(error)*error=LWCancelError(@"Save cancelled; the existing file was not changed.");return NO;}
    }
    // The document's own LeanWrite or RTF file: has another program changed it
    // since LeanWrite read or wrote it? Then ask before replacing it.
    if(!office && self.fileURL && self.diskStamp && [self.fileURL.URLByStandardizingPath.URLByResolvingSymlinksInPath isEqual:canonical] && [NSFileManager.defaultManager fileExistsAtPath:url.path]){
        NSString *onDisk=LWDiskStamp(url);
        if(onDisk && ![onDisk isEqual:self.diskStamp]){
            NSInteger decision=[self confirmChangedOnDisk:url];
            if(decision==2 && [self chooseSaveAs])return YES;
            if(decision!=1){if(error)*error=LWCancelError(@"Save cancelled; the file on disk was not changed.");return NO;}
        }
    }
    BOOL copy=office && ![ext isEqual:@"txt"];
    if([ext isEqual:@"txt"]){
        NSDictionary *page=self.state[@"page"];
        copy=[self.state[@"annotations"] count] || [self.state[@"styles"] count] ||
            [self.state[@"revisions"] count] || [self.state[@"tracking"] boolValue] ||
            [page[@"header"] length] || [page[@"footer"] length] || [page[@"tabs"] isKindOfClass:NSArray.class] ||
            ![page[@"numbers"] boolValue] || [page[@"width"] integerValue]!=612 ||
            [page[@"height"] integerValue]!=792 || [page[@"left"] integerValue]!=72 ||
            [page[@"right"] integerValue]!=72 || [page[@"top"] integerValue]!=72 || [page[@"bottom"] integerValue]!=72;
        NSDictionary *plain=@{@"font":@"Helvetica",@"size":@24,@"color":@"auto",@"colorSpace":@"srgb",
            @"alignment":@"left",@"lineSpacing":@240,@"lineMultiple":@YES};
        for(NSDictionary *run in self.state[@"runs"]){
            NSDictionary *style=run[@"style"];
            for(NSString *key in plain) if(![style[key] isEqual:plain[key]]) copy=YES;
            for(NSString *key in @[@"bold",@"italic",@"underline",@"strike",@"position",@"highlight",
                @"indent",@"firstIndent",@"rightIndent",@"spaceBefore",@"spaceAfter",@"list"])
                if([style[key] integerValue]) copy=YES;
        }
    }
    if(copy && ![self confirmLossyExport:url]){
        if(error)*error=LWCancelError(@"Conversion cancelled; use .leanwrite to preserve the complete document.");return NO;
    }
    NSString *current=LWFileDigest(url);
    if((observed || current) && ![observed isEqual:current]){if(error)*error=LWError(@"The destination changed while confirming the save. Review it and try again.");return NO;}
    if(office) { if(!LWWriteOffice(url,self.state,error))return NO; }
    else {
        NSDictionary *exported=[self.core send:@{@"op":native?@"exportNative":@"export"} error:error];if(!exported)return NO;
        if(native) { if(!LWWriteNative(url,exported[@"file"],error))return NO; }
        else if(!LWBackupFile(url,error) || !LWWriteRTF(url,exported[@"rtf"],error))return NO;
        LWMarkOwnFile(url);
    }
    if(copy){
        if([self.fileURL.URLByStandardizingPath.URLByResolvingSymlinksInPath isEqual:canonical])
            self.diskStamp=LWDiskStamp(url);
        LWNotePanelFolder(url);
        if(!self.smokeMode) [self.application noteRecentURL:url];
        return YES;
    }
    if(self.recoveryURL)[[NSFileManager defaultManager] removeItemAtURL:self.recoveryURL error:NULL];
    NSDictionary *saved = [self.core send:@{@"op":@"saved"} error:error];
    if (!saved) return NO;
    self.state = saved;
    self.fileURL = url;
    self.diskStamp = LWDiskStamp(url);
    LWNotePanelFolder(url);
    self.importedInterchange=office;
    [self updateStatus];
    if (!self.smokeMode) [self.application noteRecentURL:url];
    return YES;
}
- (BOOL)chooseSaveAs {
    NSSavePanel *panel = [NSSavePanel savePanel];
    // One format at a time, chosen in the panel: LeanWrite, Rich Text, Word, OpenDocument, Pages or plain text.
    panel.accessoryView = [self saveFormatAccessoryFor:panel];
    if (self.fileURL) LWNotePanelFolder(self.fileURL);   // start in this document's own folder
    if (LWRunPanel(panel) != NSModalResponseOK) return NO;
    NSError *error = nil;
    BOOL success = [self saveURL:panel.URL error:&error];
    if (!success && !LWIsCancel(error)) [self showError:error];   // Cancel is the user's choice, not an error.
    return success && ![self.state[@"dirty"] boolValue];
}
- (BOOL)save {
    if (!self.fileURL) return [self chooseSaveAs];
    NSError *error = nil;
    BOOL success = [self saveURL:self.fileURL error:&error];
    if (!success && !LWIsCancel(error)) [self showError:error];
    return success && ![self.state[@"dirty"] boolValue];
}
- (void)saveDocument:(id)sender { [self save]; }
- (void)saveDocumentAs:(id)sender { [self chooseSaveAs]; }
- (BOOL)canReplaceDocument {
    if (![self.state[@"dirty"] boolValue]) return YES;
    NSAlert *alert = [NSAlert new];
    alert.messageText = [NSString stringWithFormat:@"Save changes to “%@”?",self.fileURL.lastPathComponent ?: self.untitledName];
    alert.informativeText = @"Your changes will be lost if you discard them.";
    [alert addButtonWithTitle:@"Save"];
    [alert addButtonWithTitle:@"Cancel"];
    [alert addButtonWithTitle:@"Discard"];
    [self.window makeKeyAndOrderFront:nil];
    NSModalResponse choice = [alert runModal];
    if (choice == NSAlertFirstButtonReturn) {
        NSString *ext=self.fileURL.pathExtension.lowercaseString;
        if(ext.length && LWIsOfficeExtension(ext) && ![ext isEqual:@"txt"]) return [self chooseSaveAs];
        return [self save];
    }
    return choice == NSAlertThirdButtonReturn;
}
// Mark the headings of a file just imported as headings, so that the style
// chooser, the outline and the table of contents know them. Their look is
// left as imported. The marked document is then opened afresh, so that the
// marking is not something to undo and does not count as an unsaved change.
// If any step fails the document stays as the engine first read it.
- (NSDictionary *)markImportedHeadings:(NSArray *)headings in:(NSDictionary *)opened {
    if(![headings isKindOfClass:NSArray.class] || !headings.count)return opened;
    for(NSArray *heading in headings){
        if(![self.core send:@{@"op":@"select",@"first":heading[0],@"last":heading[1]} error:NULL])continue;
        [self.core send:@{@"op":@"annotate",@"kind":@"heading",@"level":heading[2]} error:NULL];
    }
    NSDictionary *file=[self.core send:@{@"op":@"exportNative"} error:NULL][@"file"];
    NSDictionary *marked=file?[self.core send:@{@"op":@"openNative",@"file":file} error:NULL]:nil;
    return marked?:[self.core send:@{@"op":@"state"} error:NULL]?:opened;
}
- (BOOL)openURL:(NSURL *)url error:(NSError **)error {
    NSDictionary *opened=nil;
    NSString *ext=url.pathExtension.lowercaseString;
    BOOL converted=LWIsOfficeExtension(ext);
    if(LWIsNativeExtension(ext)) {
        NSDictionary *file=LWReadNative(url,error); if(!file)return NO;
        opened=[self.core send:@{@"op":@"openNative",@"file":file} error:error];
    } else if(converted) {
        NSDictionary *command=LWReadOffice(url,error);if(!command)return NO;
        NSMutableDictionary *request=[command mutableCopy];[request removeObjectForKey:@"headings"];
        opened=[self.core send:request error:error];
        if(opened)opened=[self markImportedHeadings:command[@"headings"] in:opened];
    } else if([ext isEqual:@"rtf"]) {
        NSString *rtf=nil;if(!LWReadRTF(url,&rtf,error))return NO;
        NSError *strict=nil;
        opened=[self.core send:@{@"op":@"open",@"rtf":rtf} error:&strict];
        // The engine reads only the RTF that LeanWrite writes. When it meets a
        // control word it does not know, the file comes from another program:
        // read it with the macOS converter, as an imported document.
        if(!opened && [strict.localizedDescription hasPrefix:@"Unsupported"]){
            NSDictionary *command=LWReadForeignRTF(url,NULL);
            if(command)opened=[self.core send:command error:NULL];
            if(opened)converted=YES;
        }
        if(!opened && error)*error=strict;
    } else { if(error)*error=LWError([NSString stringWithFormat:@"LeanWrite cannot open %@ files. %@It opens LeanWrite, RTF, ODT, DOCX, Pages and TXT documents.",ext.length?[@"." stringByAppendingString:ext]:@"these",[ext isEqual:@"numbers"]?@"Numbers is a spreadsheet format. ":@""]);return NO; }
    if(!opened)return NO;
    // The toolbar shows the formatting at the cursor, which starts at the top.
    opened=[self.core send:@{@"op":@"select",@"first":@0,@"last":@0} error:NULL]?:opened;
    self.fileURL=url;self.state=opened;self.importedInterchange=converted;self.diskStamp=LWDiskStamp(url);
    LWNotePanelFolder(url);
    [self applyState];
    // Say what the file holds that LeanWrite left out, instead of dropping it silently.
    NSArray<NSString *> *losses = converted ? LWImportLosses(url) : @[];
    // "a", "a and b", "a, b and c".
    NSString *listed = losses.count > 1 ? [NSString stringWithFormat:@"%@ and %@",[[losses subarrayWithRange:NSMakeRange(0,losses.count-1)] componentsJoinedByString:@", "],losses.lastObject] : losses.firstObject;
    self.importNotice = losses.count ? [NSString stringWithFormat:@"“%@” contains %@. LeanWrite did not bring these in. The original file is unchanged; saving over it would remove them from it.",url.lastPathComponent,listed] : nil;
    if (self.importNotice) [self showImportNotice:self.importNotice];
    if (!self.smokeMode && !self.application.smokeMode) [self.application noteRecentURL:url];
    return YES;
}
- (BOOL)windowShouldClose:(NSWindow *)sender {
    if (sender != self.window) return YES;
    return [self canReplaceDocument];
}
- (void)windowDidBecomeKey:(NSNotification *)notification {
    self.application.activeDocument = self;
    if (LWColorPanelOwner && notification.object == self.window) {
        NSColorPanel *panel = [NSColorPanel sharedColorPanel];
        panel.target = self;
        panel.action = @selector(changeColor:);
        LWColorPanelOwner = self;
    }
}
- (void)windowWillClose:(NSNotification *)notification {
    if (notification.object != self.window) return;
    __strong LWController *keepAlive = self;
    [self.recoveryTimer invalidate];
    if(self.recoveryURL)[[NSFileManager defaultManager] removeItemAtURL:self.recoveryURL error:NULL];
    for(NSWindow *child in self.window.childWindows)[child close];
    [self.findPanel close];
    [self.colorWell deactivate];
    NSColorPanel *panel = [NSColorPanel sharedColorPanel];
    if (LWColorPanelOwner == self) { panel.target = nil; LWColorPanelOwner = nil; [panel orderOut:nil]; }
    [NSApp removeWindowsItem:self.window];
    [self.application documentClosed:self];
    keepAlive.core = nil;
}
@end

@implementation LWApplication
- (instancetype)init {
    self = [super init];
    if (self) { self.documents = [NSMutableArray array]; self.pendingURLs = [NSMutableArray array]; }
    return self;
}
- (LWController *)active {
    if (self.activeDocument && [self.documents containsObject:self.activeDocument]) return self.activeDocument;
    return self.documents.lastObject;
}
- (void)showError:(NSError *)error {
    if (self.smokeMode) { fprintf(stderr,"LeanWrite: %s\n",error.localizedDescription.UTF8String); return; }
    NSAlert *alert = [NSAlert new];
    alert.messageText = @"LeanWrite could not open the document";
    alert.informativeText = error.localizedDescription ?: @"Unknown error";
    [alert runModal];
}
- (LWController *)newController {
    NSError *error = nil;
    LWController *controller = [[LWController alloc] initWithApplication:self error:&error];
    if (!controller) { [self showError:error]; return nil; }
    controller.smokeMode = self.smokeMode;
    controller.smokeDirectory = self.smokeDirectory;
    [self.documents addObject:controller];
    self.activeDocument = controller;
    [NSApp addWindowsItem:controller.window title:controller.window.title filename:NO];
    return controller;
}
- (void)newDocument:(id)sender { [[self newController] show]; }
- (void)openURL:(NSURL *)url {
    // Reuse an already-open file instead of creating two competing save targets.
    NSURL *canonical = url.URLByStandardizingPath.URLByResolvingSymlinksInPath;
    for (LWController *document in self.documents) {
        if ([document.fileURL.URLByStandardizingPath.URLByResolvingSymlinksInPath isEqual:canonical]) { [document show]; return; }
    }
    NSError *error = nil;
    NSUInteger numbered = self.nextUntitledNumber;
    LWController *controller = [[LWController alloc] initWithApplication:self error:&error];
    if (!controller || ![controller openURL:url error:&error]) {
        // Nothing was opened: leave no window behind and do not use up an "Untitled" number.
        self.nextUntitledNumber = numbered;
        self.lastFailedOpen = [NSDate date];
        [controller.recoveryTimer invalidate];
        if (controller.recoveryURL) [[NSFileManager defaultManager] removeItemAtURL:controller.recoveryURL error:NULL];
        [controller.window orderOut:nil];
        [self showError:error];
        return;
    }
    controller.smokeMode = self.smokeMode;
    [self.documents addObject:controller];
    [NSApp addWindowsItem:controller.window title:controller.window.title filename:NO];
    [controller show];
}
- (void)newFromTemplate:(id)sender {
    NSOpenPanel *panel=[NSOpenPanel openPanel];panel.allowedContentTypes=@[[UTType typeWithIdentifier:@"org.baif.leanwrite.document"]];
    if(LWRunPanel(panel)!=NSModalResponseOK)return;
    NSError *error=nil;NSDictionary *file=LWReadNative(panel.URL,&error);
    if(!file){[self showError:error];return;}
    LWController *controller=[self newController];
    if(controller && [controller command:@{@"op":@"recoverNative",@"file":file} render:YES])[controller show];
}
- (void)openDocument:(id)sender {
    NSOpenPanel *panel = [NSOpenPanel openPanel];
    panel.allowedContentTypes = LWOpenTypes();
    panel.allowsMultipleSelection = YES;
    if (LWRunPanel(panel) != NSModalResponseOK) return;
    for (NSURL *url in panel.URLs) [self openURL:url];
}
// Open Recent. The list lives in the preferences; the Lean engine keeps at
// most ten paths and none at all while Private mode is on.
- (void)noteRecentURL:(NSURL *)url {
    if (!url.path.length || [self privateMode]) return;
    NSMutableArray *paths = [NSMutableArray arrayWithObject:url.path];
    for (NSString *path in self.preferences[@"recentFiles"]) if (![path isEqual:url.path]) [paths addObject:path];
    [self applyPreferences:@{@"recentFiles":paths} save:YES];
}
- (void)openRecent:(NSMenuItem *)sender {
    NSString *path = sender.representedObject;
    if (![NSFileManager.defaultManager fileExistsAtPath:path]) {
        NSMutableArray *paths = [self.preferences[@"recentFiles"] mutableCopy] ?: [NSMutableArray array];
        [paths removeObject:path];
        [self applyPreferences:@{@"recentFiles":paths} save:YES];
        [self showError:LWError([NSString stringWithFormat:@"“%@” is no longer at that location. It was removed from Open Recent.",path.lastPathComponent])];
        return;
    }
    [self openURL:[NSURL fileURLWithPath:path]];
}
- (void)clearRecent:(id)sender { [self applyPreferences:@{@"recentFiles":@[]} save:YES]; }
- (void)rebuildRecentMenu {
    NSMenu *menu = self.recentMenu; if (!menu) return;
    [menu removeAllItems];
    NSArray *paths = self.preferences[@"recentFiles"];
    if ([self privateMode]) {
        [menu addItemWithTitle:@"Not kept while Private mode is on" action:nil keyEquivalent:@""].enabled = NO;
        return;
    }
    for (NSString *path in paths) {
        NSMenuItem *item = [menu addItemWithTitle:path.lastPathComponent action:@selector(openRecent:) keyEquivalent:@""];
        item.target = self; item.representedObject = path; item.toolTip = path;
    }
    if (paths.count) [menu addItem:[NSMenuItem separatorItem]];
    NSMenuItem *clear = [menu addItemWithTitle:@"Clear Menu" action:paths.count ? @selector(clearRecent:) : nil keyEquivalent:@""];
    clear.target = self; clear.enabled = paths.count > 0;
}
- (void)toggleSmartQuotes:(id)sender { [self setPreference:@"smartQuotes" enabled:![self.preferences[@"smartQuotes"] boolValue]]; }
- (void)toggleSmartDashes:(id)sender { [self setPreference:@"smartDashes" enabled:![self.preferences[@"smartDashes"] boolValue]]; }
- (void)documentClosed:(LWController *)controller {
    [self.documents removeObject:controller];
    if (self.activeDocument == controller) self.activeDocument = self.documents.lastObject;
}
- (NSMenu *)submenu:(NSString *)title bar:(NSMenu *)bar {
    NSMenuItem *root = [[NSMenuItem alloc] initWithTitle:title action:nil keyEquivalent:@""];
    NSMenu *menu = [[NSMenu alloc] initWithTitle:title]; root.submenu = menu; [bar addItem:root]; return menu;
}
- (NSMenuItem *)item:(NSString *)title action:(SEL)action key:(NSString *)key menu:(NSMenu *)menu {
    NSMenuItem *item = [[NSMenuItem alloc] initWithTitle:title action:action keyEquivalent:key];
    item.target = self; [menu addItem:item]; return item;
}
- (NSMenuItem *)documentItem:(NSString *)title selector:(NSString *)selector key:(NSString *)key menu:(NSMenu *)menu {
    NSMenuItem *item = [self item:title action:@selector(routeDocumentAction:) key:key menu:menu];
    item.representedObject = selector; return item;
}
- (void)routeDocumentAction:(NSMenuItem *)sender {
    LWController *document = [self active];
    SEL action = NSSelectorFromString(sender.representedObject);
    NSResponder *responder = NSApp.keyWindow.firstResponder;
    if ([responder isKindOfClass:NSTextView.class] && responder != document.textView) {
        NSUndoManager *undo = [(NSTextView *)responder undoManager];
        if (action == @selector(undoEdit:)) { if (undo.canUndo) [undo undo]; return; }
        if (action == @selector(redoEdit:)) { if (undo.canRedo) [undo redo]; return; }
    }
    if (document && [document respondsToSelector:action]) {
        void (*invoke)(id,SEL,id) = (void (*)(id,SEL,id))[document methodForSelector:action];
        invoke(document,action,sender);
    }
}
- (void)closeDocument:(id)sender {
    NSWindow *key = NSApp.keyWindow;
    if ([key isKindOfClass:NSPanel.class]) [key performClose:sender];
    else [[[self active] window] performClose:sender];
}
- (void)saveAll:(id)sender {
    for (LWController *document in [self.documents copy]) {
        if ([document.state[@"dirty"] boolValue] && ![document save]) break;
    }
}
- (BOOL)validateMenuItem:(NSMenuItem *)item {
    if (item.action == @selector(routeDocumentAction:)) {
        NSResponder *responder = NSApp.keyWindow.firstResponder;
        if ([responder isKindOfClass:NSTextView.class] && responder != [self active].textView) {
            NSUndoManager *undo = [(NSTextView *)responder undoManager];
            if ([item.representedObject isEqualToString:@"undoEdit:"]) return undo.canUndo;
            if ([item.representedObject isEqualToString:@"redoEdit:"]) return undo.canRedo;
        }
        return [self active] && [[self active] validateMenuItem:item];
    }
    if (item.action == @selector(toggleSmartQuotes:)) item.state = [self.preferences[@"smartQuotes"] boolValue] ? NSControlStateValueOn : NSControlStateValueOff;
    if (item.action == @selector(toggleSmartDashes:)) item.state = [self.preferences[@"smartDashes"] boolValue] ? NSControlStateValueOn : NSControlStateValueOff;
    if (item.action == @selector(closeDocument:) || item.action == @selector(saveAll:)) return self.documents.count > 0;
    return YES;
}
- (void)buildMenus {
    NSMenu *bar = [NSMenu new];
    NSMenu *app = [self submenu:@"LeanWrite" bar:bar];
    [self item:@"About LeanWrite" action:@selector(about:) key:@"" menu:app];
    [app addItem:[NSMenuItem separatorItem]];
    [self item:@"Preferences…" action:@selector(showPreferences:) key:@"," menu:app];
    [app addItem:[NSMenuItem separatorItem]];
    NSMenuItem *hide = [self item:@"Hide LeanWrite" action:@selector(hide:) key:@"h" menu:app]; hide.target = NSApp;
    NSMenuItem *quit = [self item:@"Quit LeanWrite" action:@selector(terminate:) key:@"q" menu:app]; quit.target = NSApp;
    NSMenu *file = [self submenu:@"File" bar:bar];
    [self item:@"New" action:@selector(newDocument:) key:@"n" menu:file];
    [self item:@"New from Template…" action:@selector(newFromTemplate:) key:@"" menu:file];
    [self item:@"Open…" action:@selector(openDocument:) key:@"o" menu:file];
    self.recentMenu = [self submenu:@"Open Recent" bar:file];
    self.recentMenu.autoenablesItems = NO;
    [self rebuildRecentMenu];
    [file addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Save" selector:@"saveDocument:" key:@"s" menu:file];
    NSMenuItem *saveAs = [self documentItem:@"Save As…" selector:@"saveDocumentAs:" key:@"s" menu:file];
    saveAs.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagShift;
    [self documentItem:@"Duplicate" selector:@"duplicateDocument:" key:@"" menu:file];
    [self documentItem:@"Revert to Saved" selector:@"revertDocument:" key:@"" menu:file];
    [self item:@"Save All" action:@selector(saveAll:) key:@"" menu:file];
    [self item:@"Close" action:@selector(closeDocument:) key:@"w" menu:file];
    [file addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Mail Merge from JSON…" selector:@"mailMerge:" key:@"" menu:file];
    [self documentItem:@"Page Layout…" selector:@"pageSettings:" key:@"" menu:file];
    NSMenuItem *preview = [self documentItem:@"Print Preview…" selector:@"previewDocument:" key:@"p" menu:file];
    preview.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagOption;
    [self documentItem:@"Export PDF…" selector:@"exportPDF:" key:@"" menu:file];
    [self documentItem:@"Print…" selector:@"printDocument:" key:@"p" menu:file];
    NSMenu *edit = [self submenu:@"Edit" bar:bar];
    [self documentItem:@"Undo" selector:@"undoEdit:" key:@"z" menu:edit];
    NSMenuItem *redo = [self documentItem:@"Redo" selector:@"redoEdit:" key:@"z" menu:edit];
    redo.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagShift;
    [edit addItem:[NSMenuItem separatorItem]];
    for (NSArray *entry in @[@[@"Cut",@"cut:",@"x"],@[@"Copy",@"copy:",@"c"],@[@"Paste",@"paste:",@"v"],@[@"Select All",@"selectAll:",@"a"]]) {
        NSMenuItem *item = [self item:entry[0] action:NSSelectorFromString(entry[1]) key:entry[2] menu:edit]; item.target = nil;
    }
    NSMenuItem *plain = [self item:@"Paste and Match Style" action:@selector(pasteAsPlainText:) key:@"v" menu:edit];
    plain.target = nil; plain.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagOption|NSEventModifierFlagShift;
    [edit addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Find and Replace…" selector:@"showFind:" key:@"f" menu:edit];
    [self documentItem:@"Find Next" selector:@"findNext:" key:@"g" menu:edit];
    NSMenuItem *previous = [self documentItem:@"Find Previous" selector:@"findPrevious:" key:@"g" menu:edit];
    previous.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagShift;
    [self documentItem:@"Use Selection for Find" selector:@"useSelectionForFind:" key:@"e" menu:edit];
    [edit addItem:[NSMenuItem separatorItem]];
    // Done by the Lean engine as ordinary, undoable replacements; the macOS
    // text substitutions stay switched off.
    [self item:@"Smart Quotes" action:@selector(toggleSmartQuotes:) key:@"" menu:edit];
    [self item:@"Smart Dashes" action:@selector(toggleSmartDashes:) key:@"" menu:edit];
    NSMenu *view = [self submenu:@"View" bar:bar];
    [self documentItem:@"Zoom In" selector:@"zoomIn:" key:@"+" menu:view];
    // Cmd+= without Shift zooms in too, as in other Mac apps. Hidden items still answer their keys.
    NSMenuItem *plainZoom = [self documentItem:@"Zoom In (without Shift)" selector:@"zoomIn:" key:@"=" menu:view];
    plainZoom.hidden = YES; plainZoom.allowsKeyEquivalentWhenHidden = YES;
    [self documentItem:@"Zoom Out" selector:@"zoomOut:" key:@"-" menu:view];
    NSMenuItem *actual = [self documentItem:@"Actual Size" selector:@"zoomActual:" key:@"0" menu:view];
    actual.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagOption;
    [view addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Show Ruler" selector:@"toggleRuler:" key:@"r" menu:view];
    NSMenuItem *invisibles = [self documentItem:@"Show Invisibles" selector:@"toggleInvisibles:" key:@"i" menu:view];
    invisibles.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagShift;
    NSMenuItem *toolbar = [self documentItem:@"Hide Toolbar" selector:@"toggleToolbar:" key:@"t" menu:view];
    toolbar.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagOption;
    [self documentItem:@"Hide Status Bar" selector:@"toggleStatusBar:" key:@"/" menu:view];
    [view addItem:[NSMenuItem separatorItem]];
    NSMenuItem *full = [self item:@"Enter Full Screen" action:@selector(toggleFullScreen:) key:@"f" menu:view];
    full.target = nil; full.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagControl;
    NSMenu *format = [self submenu:@"Format" bar:bar];
    [self documentItem:@"Bold" selector:@"bold:" key:@"b" menu:format];
    [self documentItem:@"Italic" selector:@"italic:" key:@"i" menu:format];
    [self documentItem:@"Underline" selector:@"underline:" key:@"u" menu:format];
    [self documentItem:@"Strikethrough" selector:@"strikethrough:" key:@"X" menu:format];
    NSMenuItem *raised = [self documentItem:@"Superscript" selector:@"superscript:" key:@"=" menu:format];
    raised.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagControl;
    NSMenuItem *lowered = [self documentItem:@"Subscript" selector:@"subscript:" key:@"-" menu:format];
    lowered.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagControl;
    NSMenu *highlight = [self submenu:@"Highlight" bar:format];
    for (NSString *name in LWHighlightNames()) [self documentItem:name selector:@"highlight:" key:@"" menu:highlight];
    [self documentItem:@"Bigger" selector:@"biggerText:" key:@">" menu:format];
    // Some keyboards report Cmd+> as Cmd+Shift+full stop; accept that spelling as well.
    NSMenuItem *biggerAlias = [self documentItem:@"Bigger (Shift+full stop)" selector:@"biggerText:" key:@"." menu:format];
    biggerAlias.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagShift;
    biggerAlias.hidden = YES; biggerAlias.allowsKeyEquivalentWhenHidden = YES;
    [self documentItem:@"Smaller" selector:@"smallerText:" key:@"<" menu:format];
    [self documentItem:@"Clear Formatting" selector:@"clearFormatting:" key:@"\\" menu:format];
    [format addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Image: Crop, Rotate, Wrap…" selector:@"imageSettings:" key:@"" menu:format];
    [self documentItem:@"Rotate Image Right" selector:@"rotateImageRight:" key:@"" menu:format];
    [self documentItem:@"Rotate Image Left" selector:@"rotateImageLeft:" key:@"" menu:format];
    [format addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Text Color…" selector:@"chooseTextColor:" key:@"" menu:format];
    [self documentItem:@"Automatic Text Color" selector:@"automaticTextColor:" key:@"" menu:format];
    [self documentItem:@"Paragraph…" selector:@"paragraphOptions:" key:@"" menu:format];
    NSMenu *alignment = [self submenu:@"Alignment" bar:format];
    // The shortcuts Pages uses: Cmd+{ left, Cmd+| centre, Cmd+} right, Opt+Cmd+| justify.
    for (NSArray *entry in @[@[@"Left",@"alignLeft:",@"{"],@[@"Center",@"alignCenter:",@"|"],@[@"Right",@"alignRight:",@"}"],@[@"Justify",@"alignJustified:",@"|"]]) {
        NSMenuItem *item = [self documentItem:entry[0] selector:entry[1] key:entry[2] menu:alignment];
        if ([entry[0] isEqual:@"Justify"]) item.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagOption;
    }
    [self documentItem:@"Increase Indent" selector:@"increaseIndent:" key:@"]" menu:format];
    [self documentItem:@"Decrease Indent" selector:@"decreaseIndent:" key:@"[" menu:format];
    NSMenu *lists = [self submenu:@"Lists" bar:format];
    [self documentItem:@"Bulleted List" selector:@"bulletList:" key:@"" menu:lists];
    [self documentItem:@"Numbered List" selector:@"numberList:" key:@"" menu:lists];
    [self documentItem:@"Remove List" selector:@"removeList:" key:@"" menu:lists];
    [lists addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Increase List Level" selector:@"listDeeper:" key:@"" menu:lists];
    [self documentItem:@"Decrease List Level" selector:@"listShallower:" key:@"" menu:lists];
    NSMenu *styles = [self submenu:@"Paragraph Style" bar:format];
    [self documentItem:@"Body" selector:@"paragraphStyle:" key:@"0" menu:styles];
    [self documentItem:@"Title" selector:@"paragraphStyle:" key:@"" menu:styles];
    for (NSInteger level = 1; level <= 6; level++)
        [self documentItem:[NSString stringWithFormat:@"Heading %ld",(long)level] selector:@"paragraphStyle:" key:[NSString stringWithFormat:@"%ld",(long)level] menu:styles];
    NSMenuItem *copyStyle = [self documentItem:@"Copy Style" selector:@"copyStyle:" key:@"c" menu:format];
    copyStyle.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagOption;
    NSMenuItem *pasteStyle = [self documentItem:@"Paste Style" selector:@"pasteStyle:" key:@"v" menu:format];
    pasteStyle.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagOption;
    [format addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Define Named Style…" selector:@"defineNamedStyle:" key:@"" menu:format];
    [self documentItem:@"Apply Named Style…" selector:@"applyNamedStyle:" key:@"" menu:format];
    NSMenu *tableMenu=[self submenu:@"Table" bar:bar];
    [self documentItem:@"Insert Table…" selector:@"insertTable:" key:@"" menu:tableMenu];
    [tableMenu addItem:[NSMenuItem separatorItem]];
    for(NSArray *entry in @[@[@"Insert Row Above",@"tableRowAbove:"],@[@"Insert Row Below",@"tableRowBelow:"],@[@"Insert Column Left",@"tableColumnLeft:"],@[@"Insert Column Right",@"tableColumnRight:"],@[],
                            @[@"Delete Row",@"tableDeleteRow:"],@[@"Delete Column",@"tableDeleteColumn:"],@[@"Delete Table",@"tableDelete:"],@[],
                            @[@"Merge Cell with Next",@"tableMerge:"],@[@"Split Merged Cell",@"tableSplit:"],@[],
                            @[@"Header Rows…",@"tableHeaderRows:"],@[@"Column Widths…",@"tableColumnWidths:"],@[@"Borders…",@"tableBorder:"]]) {
        if(![entry count]){[tableMenu addItem:[NSMenuItem separatorItem]];continue;}
        [self documentItem:entry[0] selector:entry[1] key:@"" menu:tableMenu];
    }
    // The submenu's own item is validated like the other Table commands, so it is grey outside a table.
    NSMenuItem *cellColour=[self documentItem:@"Cell Background" selector:@"tableBackgroundMenu:" key:@"" menu:tableMenu];
    NSMenu *cellColours=[[NSMenu alloc] initWithTitle:@"Cell Background"];cellColour.submenu=cellColours;
    for (NSString *name in LWHighlightNames()) [self documentItem:name selector:@"tableBackground:" key:@"" menu:cellColours];
    NSMenu *insert=[self submenu:@"Insert" bar:bar];
    for(NSArray *entry in @[@[@"Page Break",@"pageBreak:"],@[@"Table…",@"insertTable:"],@[@"Image…",@"insertImage:"],@[@"Bookmark…",@"addBookmark:"],@[@"Link…",@"addLink:"],@[@"Mark Heading…",@"markHeading:"],@[@"Table of Contents",@"insertTOC:"],@[@"Page Number",@"insertPageNumber:"],@[@"Page Count",@"insertPageCount:"],@[@"Cross-reference…",@"insertReference:"],@[@"Footnote…",@"addFootnote:"],@[@"Endnote…",@"addEndnote:"],@[@"Navigation Section…",@"addSection:"]]) {
        // Cmd+Return page break, Ctrl+Cmd+T table, Cmd+K link.
        NSString *key = [entry[1] isEqual:@"pageBreak:"] ? @"\r" : [entry[1] isEqual:@"insertTable:"] ? @"t" : [entry[1] isEqual:@"addLink:"] ? @"k" : @"";
        NSMenuItem *item = [self documentItem:entry[0] selector:entry[1] key:key menu:insert];
        if ([entry[1] isEqual:@"insertTable:"]) item.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagControl;
    }
    NSMenu *review=[self submenu:@"Review" bar:bar];
    NSMenuItem *commentItem = nil;
    for(NSArray *entry in @[@[@"Add Comment…",@"addComment:"],@[@"Comments: Reply, Resolve…",@"showComments:"],@[@"Inspect / Remove Annotations…",@"inspectAnnotations:"],@[@"Toggle Track Text Changes",@"toggleTracking:"],@[@"Name for Tracked Changes…",@"reviewerName:"],@[@"Accept / Reject Next Change…",@"reviewChanges:"],@[@"Accept All Changes",@"acceptAllChanges:"],@[@"Reject All Changes",@"rejectAllChanges:"],@[@"Check Spelling",@"toggleSpelling:"],@[@"Outline / Go To…",@"showOutline:"],@[@"Update Contents and References",@"updateFields:"]])
        { NSMenuItem *item = [self documentItem:entry[0] selector:entry[1] key:@"" menu:review]; if (!commentItem) commentItem = item; }
    // Shift+Cmd+K, as in Pages.
    commentItem.keyEquivalent = @"k"; commentItem.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagShift;
    NSMenu *window = [self submenu:@"Window" bar:bar];
    NSMenuItem *minimize = [self item:@"Minimize" action:@selector(performMiniaturize:) key:@"m" menu:window]; minimize.target = nil;
    NSMenuItem *front = [self item:@"Bring All to Front" action:@selector(arrangeInFront:) key:@"" menu:window]; front.target = NSApp;
    NSApp.windowsMenu = window;
    NSMenu *help = [self submenu:@"Help" bar:bar];
    [self item:@"LeanWrite User Guide" action:@selector(guide:) key:@"" menu:help];
    [self item:@"About LeanWrite" action:@selector(about:) key:@"" menu:help];
    NSApp.mainMenu = bar; NSApp.helpMenu = help;
}
// Preferences. Each Lean engine holds its own copy in its state. settingsCore
// is an engine that never receives a document; it produces the settings file.
- (BOOL)privateMode { return [self.preferences[@"privateMode"] boolValue]; }
- (LWCore *)preferencesCore {
    if (!self.settingsCore) {
        NSString *engine = [[NSBundle mainBundle] pathForAuxiliaryExecutable:@"leanwriteCore"];
        if (engine) self.settingsCore = [[LWCore alloc] initWithExecutable:engine error:NULL];
    }
    return self.settingsCore ?: self.documents.firstObject.core;
}
- (BOOL)applyPreferences:(NSDictionary *)patch save:(BOOL)save {
    LWCore *core = [self preferencesCore];
    if (!core) return NO;
    NSMutableDictionary *command = [patch mutableCopy];
    command[@"op"] = @"preferences";
    NSDictionary *reply = [core send:command error:NULL];
    if (![reply[@"preferences"] isKindOfClass:NSDictionary.class]) return NO;
    self.preferences = reply[@"preferences"];
    for (LWController *document in [self.documents copy]) {
        if (document.core == core) document.state = reply;
        else if (![document command:command render:NO]) continue;
        [document preferencesChanged];
    }
    // The settings file is written here and nowhere else, and only with the
    // text Lean computed from the preferences ("exportSettings").
    if (save && self.settingsURL) {
        NSString *text = [core send:@{@"op":@"exportSettings"} error:NULL][@"settings"];
        if ([text isKindOfClass:NSString.class]) {
            [[NSFileManager defaultManager] createDirectoryAtURL:self.settingsURL.URLByDeletingLastPathComponent withIntermediateDirectories:YES attributes:nil error:NULL];
            [text writeToURL:self.settingsURL atomically:YES encoding:NSUTF8StringEncoding error:NULL];
        }
    }
    self.privateModeBox.state = [self privateMode] ? NSControlStateValueOn : NSControlStateValueOff;
    self.recoveryBox.enabled = ![self privateMode];
    self.spellingBox.state = [self.preferences[@"checkSpelling"] boolValue] ? NSControlStateValueOn : NSControlStateValueOff;
    [self rebuildRecentMenu];
    [self showDefaults];
    return YES;
}
- (BOOL)setPreference:(NSString *)name enabled:(BOOL)enabled { return [self applyPreferences:@{name:@(enabled)} save:YES]; }
- (void)setPrivateModeEnabled:(BOOL)enabled { [self setPreference:@"privateMode" enabled:enabled]; }
- (void)loadSettings {
    NSData *data = self.settingsURL ? [NSData dataWithContentsOfURL:self.settingsURL] : nil;
    id saved = data ? [NSJSONSerialization JSONObjectWithData:data options:0 error:NULL] : nil;
    // With no usable file, an empty request still reports Lean's default preferences.
    if (![saved isKindOfClass:NSDictionary.class] || ![self applyPreferences:saved save:NO]) [self applyPreferences:@{} save:NO];
}
- (void)setRecoveryEnabled:(BOOL)enabled {
    _recoveryEnabled = enabled;
    if (!enabled) {
        for (LWController *doc in self.documents) {
            if (doc.recoveryURL) [NSFileManager.defaultManager removeItemAtURL:doc.recoveryURL error:NULL];
        }
    }
}
- (void)recoveryBoxChanged:(NSButton *)sender { self.recoveryEnabled = sender.state == NSControlStateValueOn; }
- (void)privateModeBoxChanged:(NSButton *)sender { [self setPreference:@"privateMode" enabled:sender.state == NSControlStateValueOn]; }
- (void)spellingBoxChanged:(NSButton *)sender { [self setPreference:@"checkSpelling" enabled:sender.state == NSControlStateValueOn]; }
// The paper sizes offered for new documents, in points.
static NSArray *LWPapers(void) { return @[@[@"US Letter",@612,@792],@[@"A4",@595,@842],@[@"US Legal",@612,@1008],@[@"A5",@420,@595]]; }
// Fill the new-document fields from the preferences.
- (void)showDefaults {
    if (self.defaultFields.count != 6) return;
    NSDictionary *page = self.preferences[@"defaultPage"];
    self.defaultFields[0].stringValue = self.preferences[@"defaultFont"] ?: @"Helvetica";
    self.defaultFields[1].stringValue = [NSString stringWithFormat:@"%g",[self.preferences[@"defaultSize"] ?: @24 doubleValue]/2.0];
    NSArray *keys = @[@"top",@"bottom",@"left",@"right"];
    for (NSUInteger i = 0; i < 4; i++) self.defaultFields[2+i].stringValue = [NSString stringWithFormat:@"%@",page[keys[i]] ?: @72];
    NSInteger chosen = -1; NSArray *papers = LWPapers();
    for (NSUInteger i = 0; i < papers.count; i++) if ([papers[i][1] isEqual:page[@"width"] ?: @612] && [papers[i][2] isEqual:page[@"height"] ?: @792]) chosen = i;
    if (self.defaultPaper.numberOfItems > (NSInteger)papers.count) [self.defaultPaper removeItemAtIndex:papers.count];
    if (chosen < 0) { [self.defaultPaper addItemWithTitle:[NSString stringWithFormat:@"Custom (%@ × %@ pt)",page[@"width"],page[@"height"]]]; chosen = papers.count; }
    [self.defaultPaper selectItemAtIndex:chosen];
}
- (void)applyDefaults:(id)sender {
    NSMutableDictionary *page = [self.preferences[@"defaultPage"] mutableCopy] ?: [NSMutableDictionary dictionary];
    NSArray *papers = LWPapers(); NSInteger paper = self.defaultPaper.indexOfSelectedItem;
    if (paper >= 0 && paper < (NSInteger)papers.count) { page[@"width"] = papers[paper][1]; page[@"height"] = papers[paper][2]; }
    NSArray *keys = @[@"top",@"bottom",@"left",@"right"]; BOOL valid = YES;
    for (NSUInteger i = 0; i < 4; i++) {
        NSScanner *scan = [NSScanner scannerWithString:self.defaultFields[2+i].stringValue]; NSInteger value = 0;
        if (![scan scanInteger:&value] || !scan.isAtEnd || value < 0 || value > 2880) valid = NO; else page[keys[i]] = @(value);
    }
    NSScanner *scan = [NSScanner scannerWithString:self.defaultFields[1].stringValue]; double size = 0;
    if (![scan scanDouble:&size] || !scan.isAtEnd || !isfinite(size) || size < 1 || size > 200) valid = NO;
    NSString *font = [self.defaultFields[0].stringValue stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceCharacterSet];
    // The Lean engine checks the values again and refuses ones a document could not use.
    if (!valid || ![self applyPreferences:@{@"defaultFont":font,@"defaultSize":@(lround(size*2)),@"defaultPage":page} save:YES]) {
        [self showDefaults];
        NSAlert *alert = [NSAlert new]; alert.messageText = @"These settings cannot be used for new documents";
        alert.informativeText = @"Enter a font name, a size from 1 to 200 points, and whole-point margins that leave at least 72 points for text in each direction.";
        if (!self.smokeMode) [alert runModal];
    }
}
- (void)showPreferences:(id)sender {
    if (!self.preferencesPanel) {
        NSPanel *panel = [[NSPanel alloc] initWithContentRect:NSMakeRect(0,0,460,452)
            styleMask:NSWindowStyleMaskTitled|NSWindowStyleMaskClosable backing:NSBackingStoreBuffered defer:NO];
        panel.title = @"Preferences"; panel.releasedWhenClosed = NO; panel.restorable = NO;
        NSButton *recovery = [NSButton checkboxWithTitle:@"Write local recovery copies every 10 seconds (this session)"
            target:self action:@selector(recoveryBoxChanged:)];
        recovery.frame = NSMakeRect(20,412,420,24);
        NSButton *box = [NSButton checkboxWithTitle:@"Private mode" target:self action:@selector(privateModeBoxChanged:)];
        box.frame = NSMakeRect(20,380,420,24);
        NSTextField *note = [NSTextField wrappingLabelWithString:@"When Private mode is on, document content leaves LeanWrite only when you save or print. Copy and Cut go to a buffer inside LeanWrite, so the text can be pasted into this or another open LeanWrite document but not into other apps or onto linked devices. Recovery copies, the Open Recent list, dragging text out, Services, Look Up and opening web links are turned off. A lock is shown at the top right of each window."];
        note.frame = NSMakeRect(40,255,400,120); note.font = [NSFont systemFontOfSize:NSFont.smallSystemFontSize]; note.textColor = NSColor.secondaryLabelColor;
        NSButton *spelling = [NSButton checkboxWithTitle:@"Check spelling" target:self action:@selector(spellingBoxChanged:)];
        spelling.frame = NSMakeRect(20,225,420,24);
        NSTextField *spellingNote = [NSTextField labelWithString:@"Uses the checker built into LeanWrite. No text is sent to any other program."];
        spellingNote.frame = NSMakeRect(40,203,400,18); spellingNote.font = note.font; spellingNote.textColor = note.textColor;
        NSBox *rule = [[NSBox alloc] initWithFrame:NSMakeRect(20,190,420,1)]; rule.boxType = NSBoxSeparator;
        NSTextField *heading = [NSTextField labelWithString:@"New documents"]; heading.frame = NSMakeRect(20,162,420,20); heading.font = [NSFont boldSystemFontOfSize:NSFont.systemFontSize];
        NSMutableArray *views = [@[recovery,box,note,spelling,spellingNote,rule,heading] mutableCopy];
        NSMutableArray<NSTextField *> *fields = [NSMutableArray array];
        NSTextField *(^label)(NSString *,NSRect) = ^NSTextField *(NSString *text,NSRect frame) {
            NSTextField *l = [NSTextField labelWithString:text]; l.frame = frame; l.alignment = NSTextAlignmentRight; [views addObject:l]; return l; };
        NSTextField *(^field)(NSString *,NSRect) = ^NSTextField *(NSString *name,NSRect frame) {
            NSTextField *f = [[NSTextField alloc] initWithFrame:frame]; [f setAccessibilityLabel:name]; [views addObject:f]; [fields addObject:f]; return f; };
        label(@"Font",NSMakeRect(20,130,70,20)); field(@"Default font",NSMakeRect(96,128,200,24));
        label(@"Size",NSMakeRect(300,130,40,20)); field(@"Default size in points",NSMakeRect(346,128,60,24));
        label(@"Paper",NSMakeRect(20,98,70,20));
        NSPopUpButton *paper = [[NSPopUpButton alloc] initWithFrame:NSMakeRect(94,94,204,26) pullsDown:NO];
        for (NSArray *entry in LWPapers()) [paper addItemWithTitle:entry[0]];
        [paper setAccessibilityLabel:@"Default paper size"]; [views addObject:paper];
        label(@"Margins",NSMakeRect(20,64,70,20));
        NSArray *sides = @[@"Top",@"Bottom",@"Left",@"Right"];
        for (NSUInteger i = 0; i < 4; i++) {
            NSTextField *side = [NSTextField labelWithString:sides[i]]; side.frame = NSMakeRect(96+i*86,44,60,14); side.font = [NSFont systemFontOfSize:10]; side.textColor = NSColor.secondaryLabelColor; [views addObject:side];
            field([NSString stringWithFormat:@"Default %@ margin in points",[sides[i] lowercaseString]],NSMakeRect(96+i*86,62,60,24));
        }
        NSButton *apply = [NSButton buttonWithTitle:@"Use for New Documents" target:self action:@selector(applyDefaults:)];
        apply.frame = NSMakeRect(252,8,194,30); [views addObject:apply];
        for (NSView *view in views) [panel.contentView addSubview:view];
        self.preferencesPanel = panel; self.privateModeBox = box; self.recoveryBox = recovery; self.spellingBox = spelling; self.defaultFields = fields; self.defaultPaper = paper; [panel center];
    }
    self.privateModeBox.state = [self privateMode] ? NSControlStateValueOn : NSControlStateValueOff;
    self.recoveryBox.state = self.recoveryEnabled ? NSControlStateValueOn : NSControlStateValueOff;
    self.recoveryBox.enabled = ![self privateMode];
    self.spellingBox.state = [self.preferences[@"checkSpelling"] boolValue] ? NSControlStateValueOn : NSControlStateValueOff;
    [self showDefaults];
    [self.preferencesPanel makeKeyAndOrderFront:nil];
}
- (void)applicationDidFinishLaunching:(NSNotification *)notification {
    // Nothing is kept under LeanWrite's name in the system settings store:
    // whatever AppKit puts there is erased at launch, whenever it changes,
    // after every file panel, and at quit.
    LWClearSystemSettings();
    [NSNotificationCenter.defaultCenter addObserverForName:NSUserDefaultsDidChangeNotification object:nil queue:NSOperationQueue.mainQueue usingBlock:^(NSNotification *note){ LWClearSystemSettings(); }];
    if (!self.smokeMode) self.settingsURL = [[[NSFileManager defaultManager] URLsForDirectory:NSApplicationSupportDirectory inDomains:NSUserDomainMask].firstObject URLByAppendingPathComponent:@"LeanWrite/Preferences.json"];
    [self loadSettings];
    [self buildMenus]; self.ready = YES;
    if (self.pendingURLs.count > 0) {
        for (NSURL *url in [self.pendingURLs copy]) [self openURL:url];
        [self.pendingURLs removeAllObjects];
    }
    if (!self.smokeMode) {
        NSURL *support=[NSFileManager.defaultManager URLsForDirectory:NSApplicationSupportDirectory inDomains:NSUserDomainMask].firstObject;
        for(NSURL *url in LWRecoveryFiles(support)) {
            NSAlert *alert=[NSAlert new]; alert.messageText=@"An unsaved LeanWrite recovery copy is available";
            alert.informativeText=@"Recover opens a separate unsaved document. Your original file is not overwritten.";
            [alert addButtonWithTitle:@"Recover"];[alert addButtonWithTitle:@"Keep for Later"];[alert addButtonWithTitle:@"Discard Recovery"];
            NSModalResponse answer=[alert runModal];
            if(answer==NSAlertFirstButtonReturn){
                NSError *error=nil; NSDictionary *file=LWReadNative(url,&error); LWController *controller=file?[self newController]:nil;
                if(controller && [controller command:@{@"op":@"recoverNative",@"file":file} render:YES]){controller.recoveryURL=url; [controller show];}
                else if(error)[self showError:error];
            } else if(answer==NSAlertThirdButtonReturn)[[NSFileManager defaultManager] removeItemAtURL:url error:NULL];
        }
    }
    if (self.documents.count == 0) [self newDocument:nil];
    [NSApp activateIgnoringOtherApps:YES];
    if (self.smokeMode) [[self active] performSelector:@selector(runSmoke) withObject:nil afterDelay:0.2];
    // Self-test of the file panels: show one, close it after two seconds, report.
    NSString *panelTest = NSProcessInfo.processInfo.environment[@"LEANWRITE_PANEL_TEST"];
    if (panelTest.length) {
        NSTimer *closer = [NSTimer timerWithTimeInterval:2 repeats:NO block:^(NSTimer *timer){
            fprintf(stderr,"panel-test: modal window is %s\n",NSStringFromClass(NSApp.modalWindow.class).UTF8String ?: "none");
            NSSavePanel *shown = [self active].savePanel;
            fprintf(stderr,"panel-test: folder shown is %s\n",shown.directoryURL.path.UTF8String ?: "none");
            for (NSView *view in shown.accessoryView.subviews) if ([view isKindOfClass:NSPopUpButton.class]) {
                NSPopUpButton *popup = (NSPopUpButton *)view;
                for (NSInteger i = 0; i < popup.numberOfItems; i++) {
                    [popup selectItemAtIndex:i]; [[self active] saveFormatChanged:popup];
                    fprintf(stderr,"panel-test: format \"%s\" gives name %s\n",popup.titleOfSelectedItem.UTF8String,shown.nameFieldStringValue.UTF8String);
                }
            }
            [NSApp abortModal];
        }];
        [NSRunLoop.mainRunLoop addTimer:closer forMode:NSRunLoopCommonModes];
        dispatch_after(dispatch_time(DISPATCH_TIME_NOW,(int64_t)(0.5*NSEC_PER_SEC)),dispatch_get_main_queue(),^{
            fprintf(stderr,"panel-test: opening %s panel\n",panelTest.UTF8String);
            if ([panelTest isEqual:@"save"]) [[self active] saveDocumentAs:nil]; else [self openDocument:nil];
            fprintf(stderr,"panel-test: panel returned\n"); exit(0);
        });
    }
    NSString *saveTest = NSProcessInfo.processInfo.environment[@"LEANWRITE_SAVE_TEST"];
    if (saveTest.length) dispatch_after(dispatch_time(DISPATCH_TIME_NOW,(int64_t)(0.5*NSEC_PER_SEC)),dispatch_get_main_queue(),^{
        LWController *doc = [self active]; doc.smokeMode = YES;
        [doc command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"Save test.\nSecond line."} render:YES];
        for (NSString *ext in [NSProcessInfo.processInfo.environment[@"LEANWRITE_SAVE_EXTS"] componentsSeparatedByString:@","]) {
            NSURL *url = [[NSURL fileURLWithPath:saveTest] URLByAppendingPathComponent:[@"Test." stringByAppendingString:ext]];
            NSDate *start = NSDate.date; NSError *error = nil;
            BOOL ok = [doc saveURL:url error:&error];
            fprintf(stderr,"save-test: %s %s in %.1f s %s\n",ext.UTF8String,ok?"saved":"FAILED",-start.timeIntervalSinceNow,ok?"":(error.localizedDescription.UTF8String?:""));
        }
        exit(0);
    });
}
- (BOOL)application:(NSApplication *)app openFile:(NSString *)filename {
    NSURL *url = [NSURL fileURLWithPath:filename];
    if (!self.ready) [self.pendingURLs addObject:url]; else [self openURL:url];
    return YES;
}
- (void)application:(NSApplication *)app openFiles:(NSArray<NSString *> *)filenames {
    for (NSString *filename in filenames) [self application:app openFile:filename];
    [app replyToOpenOrPrint:NSApplicationDelegateReplySuccess];
}
- (BOOL)applicationShouldTerminateAfterLastWindowClosed:(NSApplication *)sender { return NO; }
- (NSApplicationTerminateReply)applicationShouldTerminate:(NSApplication *)sender {
    // Do not close any windows until every document has agreed to termination.
    for (LWController *document in [self.documents copy]) if (![document canReplaceDocument]) return NSTerminateCancel;
    for(LWController *document in self.documents) if(document.recoveryURL)[[NSFileManager defaultManager] removeItemAtURL:document.recoveryURL error:NULL];
    LWClearSystemSettings();
    return NSTerminateNow;
}
- (BOOL)applicationShouldHandleReopen:(NSApplication *)app hasVisibleWindows:(BOOL)visible {
    // A file that could not be opened has just been refused: do not answer that with an empty window.
    BOOL justRefused = self.lastFailedOpen && -self.lastFailedOpen.timeIntervalSinceNow < 3;
    if (self.documents.count == 0) { if (!justRefused) [self newDocument:nil]; }
    else if (!visible) [[self active] show];
    return YES;
}
- (void)guide:(id)sender {
    NSURL *url = [[NSBundle mainBundle] URLForResource:@"LeanWrite User Guide" withExtension:@"pdf"];
    if (url) [[NSWorkspace sharedWorkspace] openURL:url];
}
// The release version and build number the app was built with (Info.plist, which
// SRC/TOOLS/version.py keeps equal to SRC/DATA/version.txt).
NSString *LWReleaseVersion(void) { return [NSBundle.mainBundle objectForInfoDictionaryKey:@"CFBundleShortVersionString"] ?: @"development build"; }
NSString *LWBuildNumber(void) { return [NSBundle.mainBundle objectForInfoDictionaryKey:@"CFBundleVersion"] ?: @"0"; }
- (void)about:(id)sender {
    [NSApp orderFrontStandardAboutPanelWithOptions:@{
        NSAboutPanelOptionApplicationName:@"LeanWrite",NSAboutPanelOptionApplicationVersion:LWReleaseVersion(),
        NSAboutPanelOptionVersion:[NSString stringWithFormat:@"build %@, Lean 4.35.0-rc3 → C",LWBuildNumber()],
        NSAboutPanelOptionCredits:[[NSAttributedString alloc] initWithString:@"A word processor with a Lean core.\nEditing, formatting, search, history, document structure, spelling and the native and RTF formats are written in Lean.\nThe macOS interface uses AppKit."]
    }];
}
@end

int main(int argc,const char *argv[]) {
    @autoreleasepool {
        [NSApplication sharedApplication];
        [NSApp setActivationPolicy:NSApplicationActivationPolicyRegular];
        __attribute__((objc_precise_lifetime)) LWApplication *application = [LWApplication new];
        if (argc == 3 && strcmp(argv[1],"--smoke-test") == 0) {
            application.smokeMode = YES; application.smokeDirectory = [NSString stringWithUTF8String:argv[2]];
        }
        NSApp.delegate = application;
        [NSApp run];
    }
    return 0;
}
