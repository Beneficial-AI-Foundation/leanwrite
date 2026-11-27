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
static NSArray<UTType *> *LWSaveTypes(void) {
    return [LWOpenTypes() arrayByAddingObject:UTTypeHTML];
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
- (void)pasteAsPlainText:(id)sender { [[self editor] pastePlain:sender]; }
- (void)pasteAsRichText:(id)sender { [[self editor] pasteSelection:sender]; }
- (BOOL)readSelectionFromPasteboard:(NSPasteboard *)pasteboard type:(NSPasteboardType)type {
    return [[self editor] pasteFromPasteboard:pasteboard plain:[type isEqualToString:NSPasteboardTypeString]];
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
- (NSMenu *)menuForEvent:(NSEvent *)event {
    NSMenu *menu = [NSMenu new];
    [menu addItemWithTitle:@"Cut" action:@selector(cut:) keyEquivalent:@""];
    [menu addItemWithTitle:@"Copy" action:@selector(copy:) keyEquivalent:@""];
    [menu addItemWithTitle:@"Paste" action:@selector(paste:) keyEquivalent:@""];
    [menu addItemWithTitle:@"Paste and Match Style" action:@selector(pasteAsPlainText:) keyEquivalent:@""];
    [menu addItem:[NSMenuItem separatorItem]];
    [menu addItemWithTitle:@"Select All" action:@selector(selectAll:) keyEquivalent:@""];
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
    NSString *engine = [[NSBundle mainBundle] pathForAuxiliaryExecutable:@"leanwordCore"];
    self.core = [[LWCore alloc] initWithExecutable:engine error:error];
    if (!self.core) return nil;
    self.state = [self.core send:@{@"op":@"state"} error:error];
    if (!self.state) return nil;
    [self buildWindow];
    [self applyState];
    if (!self.application.smokeMode) {
        NSURL *directory=[[[NSFileManager defaultManager] URLsForDirectory:NSApplicationSupportDirectory inDomains:NSUserDomainMask].firstObject URLByAppendingPathComponent:@"LeanWord/Recovery" isDirectory:YES];
        if ([[NSFileManager defaultManager] createDirectoryAtURL:directory withIntermediateDirectories:YES attributes:nil error:NULL]) {
            self.recoveryURL=[directory URLByAppendingPathComponent:[NSUUID.UUID.UUIDString stringByAppendingPathExtension:@"leanword"]];
            __weak LWController *weakSelf=self;
            self.recoveryTimer=[NSTimer scheduledTimerWithTimeInterval:10 repeats:YES block:^(NSTimer *timer){[weakSelf writeRecovery];}];
        }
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
    [self.window center];
    NSView *content = self.window.contentView;
    NSStackView *tools = [NSStackView new];
    tools.translatesAutoresizingMaskIntoConstraints = NO;
    tools.orientation = NSUserInterfaceLayoutOrientationHorizontal;
    tools.spacing = 8;
    self.fontChooser = [[NSComboBox alloc] initWithFrame:NSMakeRect(0,0,190,26)];
    [self.fontChooser addItemsWithObjectValues:[[[NSFontManager sharedFontManager] availableFontFamilies] sortedArrayUsingSelector:@selector(localizedCaseInsensitiveCompare:)]];
    self.fontChooser.completes = YES;
    self.fontChooser.delegate = self;
    self.fontChooser.target = self;
    self.fontChooser.action = @selector(changeFamily:);
    self.fontChooser.toolTip = @"Font family";
    [self.fontChooser setAccessibilityLabel:@"Font family"];
    [self.fontChooser.widthAnchor constraintEqualToConstant:190].active = YES;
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
    NSScrollView *scroll = [NSScrollView new];
    scroll.translatesAutoresizingMaskIntoConstraints = NO;
    scroll.hasVerticalScroller = YES;
    scroll.hasHorizontalScroller = NO;
    scroll.contentView = [[LWEditorClipView alloc] initWithFrame:NSZeroRect];
    scroll.borderType = NSBezelBorder;
    self.textView = [[LWTextView alloc] initWithFrame:NSMakeRect(0,0,1000,640)];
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
    [NSLayoutConstraint activateConstraints:@[
        [tools.topAnchor constraintEqualToAnchor:content.topAnchor constant:12],
        [tools.leadingAnchor constraintEqualToAnchor:content.leadingAnchor constant:16],
        [tools.trailingAnchor constraintLessThanOrEqualToAnchor:content.trailingAnchor constant:-16],
        [tools.heightAnchor constraintEqualToConstant:30],
        [scroll.topAnchor constraintEqualToAnchor:tools.bottomAnchor constant:12],
        [scroll.leadingAnchor constraintEqualToAnchor:content.leadingAnchor constant:16],
        [scroll.trailingAnchor constraintEqualToAnchor:content.trailingAnchor constant:-16],
        [scroll.bottomAnchor constraintEqualToAnchor:self.status.topAnchor constant:-9],
        [self.status.leadingAnchor constraintEqualToAnchor:content.leadingAnchor constant:22],
        [self.status.bottomAnchor constraintEqualToAnchor:content.bottomAnchor constant:-10]
    ]];
    [content layoutSubtreeIfNeeded];
    [self.textView setFrameSize:NSMakeSize(MAX(120,scroll.contentSize.width),MAX(640,scroll.contentSize.height))];
}
- (BOOL)command:(NSDictionary *)command render:(BOOL)render {
    NSError *error = nil;
    NSDictionary *state = [self.core send:command error:&error];
    if (!state) { [self showError:error]; return NO; }
    self.state = state;
    if (render) [self applyState]; else [self updateStatus];
    return YES;
}
- (void)updateStatus {
    BOOL dirty = [self.state[@"dirty"] boolValue];
    NSString *name = self.fileURL ? self.fileURL.lastPathComponent : self.untitledName;
    self.window.title = [NSString stringWithFormat:@"%@ — LeanWrite",name];
    self.window.documentEdited = dirty;
    self.window.representedURL = self.fileURL;
    [NSApp changeWindowsItem:self.window title:self.window.title filename:NO];
    self.status.stringValue = [NSString stringWithFormat:@"%@ characters   ·   %@   ·   LeanWrite",
        self.state[@"characters"],dirty ? @"Unsaved changes" : (self.fileURL ? @"Saved" : @"New document")];
    if(self.importedInterchange)self.status.stringValue=[self.status.stringValue stringByAppendingString:@" · Imported format; complex features may be simplified"];
    self.updatingControls = YES;
    NSDictionary *style = self.state[@"typing"];
    NSArray *keys = @[@"bold",@"italic",@"underline"];
    for (NSUInteger i=0;i<3;i++) self.formatButtons[i].state = [style[keys[i]] boolValue] ? NSControlStateValueOn : NSControlStateValueOff;
    self.fontChooser.stringValue = style[@"font"] ?: @"Helvetica";
    self.sizeChooser.stringValue = [NSString stringWithFormat:@"%g",style[@"size"] ? [style[@"size"] doubleValue]/2.0 : 12];
    self.colorWell.color = LWAttributes(style)[NSForegroundColorAttributeName];
    NSUInteger alignment = [@[@"left",@"center",@"right",@"justify"] indexOfObject:style[@"alignment"] ?: @"left"];
    self.alignmentChooser.selectedSegment = alignment == NSNotFound ? 0 : alignment;
    self.updatingControls = NO;
}
- (void)applyState {
    self.applying = YES;
    [self.textView.textStorage setAttributedString:LWAttributedDocument(self.state)];
    NSString *text = self.textView.string;
    NSUInteger a = LWUTF16Index(text,[self.state[@"first"] unsignedIntegerValue]);
    NSUInteger b = LWUTF16Index(text,[self.state[@"last"] unsignedIntegerValue]);
    [self.textView setSelectedRange:NSMakeRange(a,b-a)];
    self.textView.typingAttributes = LWAttributes(self.state[@"typing"]);
    [self.textView scrollRangeToVisible:self.textView.selectedRange];
    self.applying = NO;
    [self updateStatus];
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
    [self command:@{@"op":@"replace",@"first":@(LWScalarIndex(text,range.location)),@"last":@(LWScalarIndex(text,NSMaxRange(range))),@"text":replacement} render:YES];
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
- (void)applyFontFamily:(NSString *)family {
    // Selection synchronization refreshes the toolbar. Capture its submitted
    // value before this call, otherwise the old selection's font replaces it.
    NSString *chosen = [family copy];
    [self syncSelection];
    [self command:@{@"op":@"setStyle",@"font":chosen} render:YES];
}
- (void)changeFamily:(id)sender {
    if (self.updatingControls) return;
    NSString *chosen = [self.fontChooser.stringValue copy];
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
    [self syncSelection];
    [self command:@{@"op":@"setStyle",@"size":@(lround(size*2))} render:YES];
    [self.window makeFirstResponder:self.textView];
}
- (void)changeColor:(id)sender {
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
    [self command:@{@"op":@"list",@"kind":kind} render:YES];
    [self.window makeFirstResponder:self.textView];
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
- (void)copySelection:(id)sender {
    [self syncSelection];
    if (self.textView.selectedRange.length == 0) { NSBeep(); return; }
    NSError *error = nil;
    if (!LWCopySelection(self.core,NSPasteboard.generalPasteboard,&error)) [self showError:error];
}
- (void)cutSelection:(id)sender {
    [self syncSelection];
    if (self.textView.selectedRange.length == 0) { NSBeep(); return; }
    NSError *error = nil;
    if (!LWCopySelection(self.core,NSPasteboard.generalPasteboard,&error)) { [self showError:error]; return; }
    [self command:@{@"op":@"replace",@"first":self.state[@"first"],@"last":self.state[@"last"],@"text":@""} render:YES];
}
- (BOOL)pasteFromPasteboard:(NSPasteboard *)pasteboard plain:(BOOL)plain {
    [self syncSelection];
    NSError *error = nil;
    NSDictionary *command = LWPasteCommand(pasteboard,plain,[self.state[@"first"] unsignedIntegerValue],[self.state[@"last"] unsignedIntegerValue],&error);
    if (!command) { [self showError:error]; return NO; }
    return [self command:command render:YES];
}
- (void)pasteSelection:(id)sender { [self pasteFromPasteboard:NSPasteboard.generalPasteboard plain:NO]; }
- (void)pastePlain:(id)sender { [self pasteFromPasteboard:NSPasteboard.generalPasteboard plain:YES]; }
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
    self.caseSensitive.frame = NSMakeRect(95,83,150,24); self.caseSensitive.state = NSControlStateValueOn;
    [view addSubview:self.caseSensitive];
    NSArray *buttons = @[@[@"Previous",@"findPrevious:"],@[@"Next",@"findNext:"],@[@"Replace",@"replaceMatch:"],@[@"Replace All",@"replaceAll:"]];
    for (NSUInteger i=0;i<buttons.count;i++) {
        NSButton *button = [NSButton buttonWithTitle:buttons[i][0] target:self action:NSSelectorFromString(buttons[i][1])];
        button.frame = NSMakeRect(95+i*110,43,104,30); [view addSubview:button];
    }
    self.findStatus = [NSTextField labelWithString:@"Literal search; wraps at the end of the document."];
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
- (void)findBackwards:(BOOL)backwards {
    if (![self canSearch]) return;
    if ([self command:@{@"op":@"find",@"query":self.findField.stringValue,
        @"caseSensitive":@((BOOL)(self.caseSensitive.state == NSControlStateValueOn)),@"backwards":@(backwards)} render:YES]) {
        self.findStatus.stringValue = [self.state[@"found"] boolValue]
            ? [NSString stringWithFormat:@"%@ matches — selected the %@ match.",self.state[@"matchCount"] ?: @0,backwards ? @"previous" : @"next"]
            : @"No matches.";
    }
}
- (void)findNext:(id)sender { [self findBackwards:NO]; }
- (void)findPrevious:(id)sender { [self findBackwards:YES]; }
- (void)replaceMatch:(id)sender {
    if (![self canSearch]) return;
    if ([self command:@{@"op":@"replaceMatch",@"query":self.findField.stringValue,
        @"replacement":self.replaceField.stringValue,@"caseSensitive":@((BOOL)(self.caseSensitive.state == NSControlStateValueOn))} render:YES]) {
        NSUInteger count = [self.state[@"replaced"] unsignedIntegerValue];
        self.findStatus.stringValue = count ? @"Replaced the selected match. Use Next to continue." : @"Select a match with Next before replacing.";
    }
}
- (void)replaceAll:(id)sender {
    if (![self canSearch]) return;
    if ([self command:@{@"op":@"replaceAll",@"query":self.findField.stringValue,
        @"replacement":self.replaceField.stringValue,@"caseSensitive":@((BOOL)(self.caseSensitive.state == NSControlStateValueOn))} render:YES]) {
        self.findStatus.stringValue = [NSString stringWithFormat:@"Replaced %@ matches. Undo restores them together.",self.state[@"replaced"] ?: @0];
    }
}
- (BOOL)validateMenuItem:(NSMenuItem *)item {
    SEL action = NSSelectorFromString(item.representedObject ?: NSStringFromSelector(item.action));
    if (action == @selector(toggleTracking:)) item.state=[self.state[@"tracking"] boolValue]?NSControlStateValueOn:NSControlStateValueOff;
    if (action == @selector(toggleSpelling:)) item.state=self.textView.continuousSpellCheckingEnabled?NSControlStateValueOn:NSControlStateValueOff;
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
- (BOOL)confirmLossyExport:(NSURL *)url {
    if(self.smokeMode)return NO;
    NSAlert *alert=[NSAlert new];alert.messageText=@"Save a converted copy?";
    alert.informativeText=@"This format may simplify document structure, review information, page settings, or formatting. Notes are exported as readable text. Use the native .leanwrite format to retain all LeanWrite features.";
    [alert addButtonWithTitle:@"Save Converted Document"];
    [alert addButtonWithTitle:@"Cancel"];
    return [alert runModal]==NSAlertFirstButtonReturn;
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
        if(decision==2)return [self chooseSaveAs];
        if(decision!=1){if(error)*error=LWError(@"Save cancelled; the existing file was not changed.");return NO;}
    }
    NSDictionary *page=self.state[@"page"];
    BOOL hasStructure=[self.state[@"annotations"] count] || [self.state[@"styles"] count] || [self.state[@"revisions"] count] || [self.state[@"tracking"] boolValue] || [page[@"header"] length] || [page[@"footer"] length];
    BOOL customPage=[page[@"width"] integerValue]!=612 || [page[@"height"] integerValue]!=792 || [page[@"left"] integerValue]!=72 || [page[@"right"] integerValue]!=72 || [page[@"top"] integerValue]!=72 || [page[@"bottom"] integerValue]!=72;
    BOOL richText=NO;
    for(NSDictionary *run in self.state[@"runs"]){NSDictionary *style=run[@"style"];if([style[@"bold"] boolValue] || [style[@"italic"] boolValue] || [style[@"underline"] boolValue] || ![style[@"font"] isEqual:@"Helvetica"] || [style[@"size"] integerValue]!=24 || ![style[@"color"] isEqual:@"auto"] || ![style[@"alignment"] isEqual:@"left"] || [style[@"indent"] integerValue] || [style[@"firstIndent"] integerValue] || [style[@"rightIndent"] integerValue] || [style[@"spaceBefore"] integerValue] || [style[@"spaceAfter"] integerValue] || [style[@"lineSpacing"] integerValue]!=240)richText=YES;}
    if(office && (hasStructure || customPage || ([ext isEqual:@"txt"] && richText)) && ![self confirmLossyExport:url]){
        if(error)*error=LWError(@"Conversion cancelled; use .leanwrite to preserve the complete document.");return NO;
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
    if(self.recoveryURL)[[NSFileManager defaultManager] removeItemAtURL:self.recoveryURL error:NULL];
    NSDictionary *saved = [self.core send:@{@"op":@"saved"} error:error];
    if (!saved) return NO;
    self.state = saved;
    self.fileURL = url;
    self.importedInterchange=office;
    [self updateStatus];
    return YES;
}
- (BOOL)chooseSaveAs {
    NSSavePanel *panel = [NSSavePanel savePanel];
    panel.allowedContentTypes = LWSaveTypes();
    panel.nameFieldStringValue = self.fileURL.lastPathComponent ?: [self.untitledName stringByAppendingPathExtension:@"leanwrite"];
    if ([panel runModal] != NSModalResponseOK) return NO;
    NSError *error = nil;
    BOOL success = [self saveURL:panel.URL error:&error];
    if (!success) [self showError:error];
    return success;
}
- (BOOL)save {
    if (!self.fileURL) return [self chooseSaveAs];
    NSError *error = nil;
    BOOL success = [self saveURL:self.fileURL error:&error];
    if (!success) [self showError:error];
    return success;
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
    if (choice == NSAlertFirstButtonReturn) return [self save];
    return choice == NSAlertThirdButtonReturn;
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
        opened=[self.core send:command error:error];
    } else if([ext isEqual:@"rtf"]) {
        NSString *rtf=nil;if(!LWReadRTF(url,&rtf,error))return NO;
        opened=[self.core send:@{@"op":@"open",@"rtf":rtf} error:error];
    } else { if(error)*error=LWError(@"Unsupported document format. Numbers is a spreadsheet format; use Pages, DOCX, ODT, RTF, TXT, or LeanWrite.");return NO; }
    if(!opened)return NO;
    self.fileURL=url;self.state=opened;self.importedInterchange=converted;
    [self applyState];return YES;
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
    LWController *controller = [[LWController alloc] initWithApplication:self error:&error];
    if (!controller || ![controller openURL:url error:&error]) { [self showError:error]; return; }
    controller.smokeMode = self.smokeMode;
    [self.documents addObject:controller];
    [NSApp addWindowsItem:controller.window title:controller.window.title filename:NO];
    [controller show];
}
- (void)newFromTemplate:(id)sender {
    NSOpenPanel *panel=[NSOpenPanel openPanel];panel.allowedContentTypes=@[[UTType typeWithIdentifier:@"local.leanword.document"]];
    if([panel runModal]!=NSModalResponseOK)return;
    NSError *error=nil;NSDictionary *file=LWReadNative(panel.URL,&error);
    if(!file){[self showError:error];return;}
    LWController *controller=[self newController];
    if(controller && [controller command:@{@"op":@"recoverNative",@"file":file} render:YES])[controller show];
}
- (void)openDocument:(id)sender {
    NSOpenPanel *panel = [NSOpenPanel openPanel];
    panel.allowedContentTypes = LWOpenTypes();
    panel.allowsMultipleSelection = YES;
    if ([panel runModal] != NSModalResponseOK) return;
    for (NSURL *url in panel.URLs) [self openURL:url];
}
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
    if (item.action == @selector(closeDocument:) || item.action == @selector(saveAll:)) return self.documents.count > 0;
    return YES;
}
- (void)buildMenus {
    NSMenu *bar = [NSMenu new];
    NSMenu *app = [self submenu:@"LeanWrite" bar:bar];
    [self item:@"About LeanWrite" action:@selector(about:) key:@"" menu:app];
    [app addItem:[NSMenuItem separatorItem]];
    NSMenuItem *hide = [self item:@"Hide LeanWrite" action:@selector(hide:) key:@"h" menu:app]; hide.target = NSApp;
    NSMenuItem *quit = [self item:@"Quit LeanWrite" action:@selector(terminate:) key:@"q" menu:app]; quit.target = NSApp;
    NSMenu *file = [self submenu:@"File" bar:bar];
    [self item:@"New" action:@selector(newDocument:) key:@"n" menu:file];
    [self item:@"New from Template…" action:@selector(newFromTemplate:) key:@"" menu:file];
    [self item:@"Open…" action:@selector(openDocument:) key:@"o" menu:file];
    [file addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Save" selector:@"saveDocument:" key:@"s" menu:file];
    NSMenuItem *saveAs = [self documentItem:@"Save As…" selector:@"saveDocumentAs:" key:@"s" menu:file];
    saveAs.keyEquivalentModifierMask = NSEventModifierFlagCommand|NSEventModifierFlagShift;
    [self item:@"Save All" action:@selector(saveAll:) key:@"" menu:file];
    [self item:@"Close" action:@selector(closeDocument:) key:@"w" menu:file];
    [file addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Mail Merge from JSON…" selector:@"mailMerge:" key:@"" menu:file];
    [self documentItem:@"Page Layout…" selector:@"pageSettings:" key:@"" menu:file];
    [self documentItem:@"Print Preview…" selector:@"previewDocument:" key:@"" menu:file];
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
    NSMenu *format = [self submenu:@"Format" bar:bar];
    [self documentItem:@"Bold" selector:@"bold:" key:@"b" menu:format];
    [self documentItem:@"Italic" selector:@"italic:" key:@"i" menu:format];
    [self documentItem:@"Underline" selector:@"underline:" key:@"u" menu:format];
    [format addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Text Color…" selector:@"chooseTextColor:" key:@"" menu:format];
    [self documentItem:@"Automatic Text Color" selector:@"automaticTextColor:" key:@"" menu:format];
    [self documentItem:@"Paragraph…" selector:@"paragraphOptions:" key:@"" menu:format];
    NSMenu *alignment = [self submenu:@"Alignment" bar:format];
    for (NSArray *entry in @[@[@"Left",@"alignLeft:"],@[@"Center",@"alignCenter:"],@[@"Right",@"alignRight:"],@[@"Justify",@"alignJustified:"]])
        [self documentItem:entry[0] selector:entry[1] key:@"" menu:alignment];
    NSMenu *lists = [self submenu:@"Lists" bar:format];
    [self documentItem:@"Bulleted List" selector:@"bulletList:" key:@"" menu:lists];
    [self documentItem:@"Numbered List" selector:@"numberList:" key:@"" menu:lists];
    [self documentItem:@"Remove List" selector:@"removeList:" key:@"" menu:lists];
    [format addItem:[NSMenuItem separatorItem]];
    [self documentItem:@"Define Named Style…" selector:@"defineNamedStyle:" key:@"" menu:format];
    [self documentItem:@"Apply Named Style…" selector:@"applyNamedStyle:" key:@"" menu:format];
    NSMenu *insert=[self submenu:@"Insert" bar:bar];
    for(NSArray *entry in @[@[@"Page Break",@"pageBreak:"],@[@"Table…",@"insertTable:"],@[@"Image…",@"insertImage:"],@[@"Bookmark…",@"addBookmark:"],@[@"Link…",@"addLink:"],@[@"Mark Heading…",@"markHeading:"],@[@"Table of Contents",@"insertTOC:"],@[@"Cross-reference…",@"insertReference:"],@[@"Footnote…",@"addFootnote:"],@[@"Endnote…",@"addEndnote:"],@[@"Navigation Section…",@"addSection:"]])
        [self documentItem:entry[0] selector:entry[1] key:@"" menu:insert];
    NSMenu *review=[self submenu:@"Review" bar:bar];
    for(NSArray *entry in @[@[@"Add Comment…",@"addComment:"],@[@"Inspect / Remove Annotations…",@"inspectAnnotations:"],@[@"Toggle Track Text Changes",@"toggleTracking:"],@[@"Accept / Reject Next Change…",@"reviewChanges:"],@[@"Toggle Spelling",@"toggleSpelling:"],@[@"Outline / Go To…",@"showOutline:"],@[@"Update Contents and References",@"updateFields:"]])
        [self documentItem:entry[0] selector:entry[1] key:@"" menu:review];
    NSMenu *window = [self submenu:@"Window" bar:bar];
    NSMenuItem *minimize = [self item:@"Minimize" action:@selector(performMiniaturize:) key:@"m" menu:window]; minimize.target = nil;
    NSMenuItem *front = [self item:@"Bring All to Front" action:@selector(arrangeInFront:) key:@"" menu:window]; front.target = NSApp;
    NSApp.windowsMenu = window;
    NSMenu *help = [self submenu:@"Help" bar:bar];
    [self item:@"LeanWrite User Guide" action:@selector(guide:) key:@"" menu:help];
    [self item:@"About LeanWrite" action:@selector(about:) key:@"" menu:help];
    NSApp.mainMenu = bar; NSApp.helpMenu = help;
}
- (void)applicationDidFinishLaunching:(NSNotification *)notification {
    [self buildMenus]; self.ready = YES;
    if (self.pendingURLs.count > 0) {
        for (NSURL *url in [self.pendingURLs copy]) [self openURL:url];
        [self.pendingURLs removeAllObjects];
    }
    if (!self.smokeMode) {
        NSURL *directory=[[[NSFileManager defaultManager] URLsForDirectory:NSApplicationSupportDirectory inDomains:NSUserDomainMask].firstObject URLByAppendingPathComponent:@"LeanWord/Recovery" isDirectory:YES];
        NSArray *recoveries=[[NSFileManager defaultManager] contentsOfDirectoryAtURL:directory includingPropertiesForKeys:nil options:0 error:NULL];
        for(NSURL *url in recoveries) if([url.pathExtension isEqual:@"leanword"]) {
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
    return NSTerminateNow;
}
- (BOOL)applicationShouldHandleReopen:(NSApplication *)app hasVisibleWindows:(BOOL)visible {
    if (self.documents.count == 0) [self newDocument:nil];
    else if (!visible) [[self active] show];
    return YES;
}
- (void)guide:(id)sender {
    NSURL *url = [[NSBundle mainBundle] URLForResource:@"LeanWord" withExtension:@"pdf"];
    if (url) [[NSWorkspace sharedWorkspace] openURL:url];
}
- (void)about:(id)sender {
    [NSApp orderFrontStandardAboutPanelWithOptions:@{
        NSAboutPanelOptionApplicationName:@"LeanWrite",NSAboutPanelOptionApplicationVersion:@"0.4.0 — File interchange",
        NSAboutPanelOptionVersion:@"Lean 4.35.0-rc3 → C",
        NSAboutPanelOptionCredits:[[NSAttributedString alloc] initWithString:@"An RTF word processor with a Lean core.\nEditing, formatting, search, history, and RTF are written in Lean.\nThe macOS interface uses AppKit."]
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
