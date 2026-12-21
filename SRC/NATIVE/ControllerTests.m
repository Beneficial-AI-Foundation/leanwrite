#import "App.h"
#import "Interchange.h"
// These doubles replace WindowServer-dependent controls only. Tests execute
// the production controller/actions, bridge, Lean engine and attributed renderer.
@interface LWTestControl : NSObject
@property NSString *stringValue;
@property NSColor *color;
@property NSInteger selectedSegment;
@property NSInteger state;
@property id currentEditor;
@property id objectValueOfSelectedItem;
@end
@implementation LWTestControl @end
@interface LWTestWindow : NSObject
@property NSString *title;
@property BOOL documentEdited;
@property NSURL *representedURL;
@property id firstResponder;
- (BOOL)makeFirstResponder:(id)responder;
@end
@implementation LWTestWindow
- (BOOL)makeFirstResponder:(id)responder {self.firstResponder=responder;return YES;}
@end
@interface LWTestText : NSObject
@property NSMutableAttributedString *textStorage;
@property NSRange selectedRange;
@property NSDictionary *typingAttributes;
@property (getter=isContinuousSpellCheckingEnabled) BOOL continuousSpellCheckingEnabled;
@property (readonly) NSString *string;
@property NSTextContainer *textContainer;   // only its width is asked for, by the ruler
- (void)scrollRangeToVisible:(NSRange)range;
@end
@implementation LWTestText
- (instancetype)init {self=[super init];if(self)self.textStorage=[[NSMutableAttributedString alloc]initWithString:@""];return self;}
- (NSString *)string {return self.textStorage.string;}
- (void)scrollRangeToVisible:(NSRange)range {(void)range;}
@end
@interface LWTestController : LWController
@property NSError *lastError;
@property NSArray *answers;
@property NSString *lastAskTitle;
@property NSArray *lastAskLabels;
@property NSInteger foreignDecision;
@property NSUInteger overwritePrompts;
@property NSUInteger saveAsCalls;
@property BOOL acceptLossy;
@property NSInteger changedDecision;
@property NSUInteger changedPrompts;
@end
@implementation LWTestController
- (void)showError:(NSError *)error {self.lastError=error;}
- (NSInteger)confirmForeignOverwrite:(NSURL *)url {(void)url;self.overwritePrompts++;return self.foreignDecision;}
- (BOOL)confirmLossyExport:(NSURL *)url {(void)url;return self.acceptLossy;}
- (NSInteger)confirmChangedOnDisk:(NSURL *)url {(void)url;self.changedPrompts++;return self.changedDecision;}
- (BOOL)chooseSaveAs {self.saveAsCalls++;return NO;}
- (NSArray *)ask:(NSString *)title labels:(NSArray *)labels values:(NSArray *)values {(void)values;self.lastAskTitle=title;self.lastAskLabels=labels;return self.answers;}
@end
@interface LWController (TestActions)
- (void)changeFamily:(id)sender;
- (void)changeSize:(id)sender;
- (void)changeColor:(id)sender;
- (void)changeAlignment:(id)sender;
- (void)updateStatus;
- (BOOL)textView:(NSTextView *)view doCommandBySelector:(SEL)selector;
- (void)addContextItemsToMenu:(NSMenu *)menu;
- (void)addSpellingSuggestionsAt:(NSUInteger)index toMenu:(NSMenu *)menu;
- (void)addComment:(id)sender;
- (NSString *)currentParagraphStyle;
- (void)inspectAnnotations:(id)sender;
- (void)rejectAllChanges:(id)sender;
- (BOOL)pasteFromPasteboard:(NSPasteboard *)pasteboard plain:(BOOL)plain;
- (void)undoEdit:(id)sender;
@end
NSArray<NSArray<NSString *> *> *LWSaveFormats(void);
static NSUInteger checks=0,failures=0;
static void check(BOOL ok,NSString *name){checks++;printf("%s: %s\n",ok?"PASS":"FAIL",name.UTF8String);if(!ok)failures++;}
static LWTestController *controller(NSString *engine){
    LWTestController *c=[LWTestController new];NSError *error=nil;
    c.core=[[LWCore alloc]initWithExecutable:engine error:&error];if(!c.core){fprintf(stderr,"%s\n",error.localizedDescription.UTF8String);exit(1);}
    c.textView=(id)[LWTestText new];c.window=(id)[LWTestWindow new];c.status=(id)[LWTestControl new];
    c.fontChooser=(id)[LWTestControl new];c.sizeChooser=(id)[LWTestControl new];c.colorWell=(id)[LWTestControl new];c.alignmentChooser=(id)[LWTestControl new];
    c.formatButtons=(id)[NSMutableArray arrayWithObjects:[LWTestControl new],[LWTestControl new],[LWTestControl new],nil];
    c.untitledName=@"Controller test";c.smokeMode=YES;
    [c command:@{@"op":@"new"} render:YES];return c;
}
static void seed(LWTestController *c){[c command:@{@"op":@"new"} render:YES];[c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"Hello 😀 world\nSecond paragraph"} render:YES];}
static NSFont *fontAt(LWController *c,NSUInteger index){return index<c.textView.textStorage.length?[c.textView.textStorage attribute:NSFontAttributeName atIndex:index effectiveRange:NULL]:nil;}
int main(int argc,const char *argv[]){@autoreleasepool{
    if(argc!=2)return 2;
    // A small word list for the built-in spelling checker.
    NSString *wordFile=[NSTemporaryDirectory() stringByAppendingPathComponent:@"leanwrite-test-words.txt"];
    [@"a\ncat\nsat\nthe\n" writeToFile:wordFile atomically:YES encoding:NSUTF8StringEncoding error:NULL];
    setenv("LEANWRITE_WORDS",wordFile.UTF8String,1);
    LWTestController *c=controller([NSString stringWithUTF8String:argv[1]]);
    seed(c);
    // Reproduce selecting text and immediately using the font control before
    // the pending selection notification has reached Lean.
    c.textView.selectedRange=NSMakeRange(0,5);c.fontChooser.stringValue=@"Georgia";
    [c changeFamily:c.fontChooser];
    check([fontAt(c,0).familyName isEqual:@"Georgia"],@"font action retains chosen family while syncing a changed selection");
    check([c.fontChooser.stringValue isEqual:@"Georgia"],@"font control does not reset to Helvetica");
    check([fontAt(c,6).familyName isEqual:@"Helvetica"],@"font action changes only selected text");
    [c undoEdit:nil];check([fontAt(c,0).familyName isEqual:@"Helvetica"],@"font action has one undo step");
    [c redoEdit:nil];check([fontAt(c,0).familyName isEqual:@"Georgia"],@"redo restores chosen font");
    seed(c);c.textView.selectedRange=NSMakeRange(c.textView.string.length,0);[c syncSelection];
    c.fontChooser.stringValue=@"Courier";[c changeFamily:c.fontChooser];
    NSUInteger end=c.textView.string.length;
    [c textView:c.textView shouldChangeTextInRange:NSMakeRange(end,0) replacementString:@" Typed"];
    check([fontAt(c,end).familyName isEqual:@"Courier"],@"font chosen at caret applies to subsequent typing");
    seed(c);c.textView.selectedRange=NSMakeRange(0,5);c.sizeChooser.stringValue=@"18.5";[c changeSize:c.sizeChooser];
    check(fabs(fontAt(c,0).pointSize-18.5)<0.01,@"size action survives selection synchronization");
    NSDictionary *before=c.state;c.sizeChooser.stringValue=@"nonsense";[c changeSize:c.sizeChooser];
    check(c.lastError!=nil && [c.state isEqual:before],@"invalid size preserves document and reports an error");
    c.lastError=nil;seed(c);c.textView.selectedRange=NSMakeRange(0,5);c.colorWell.color=[NSColor colorWithSRGBRed:1 green:0 blue:0 alpha:1];[c changeColor:c.colorWell];
    check([c.state[@"runs"][0][@"style"][@"color"] isEqual:@"#ff0000"],@"color action captures chosen color before selection refresh");
    seed(c);c.textView.selectedRange=NSMakeRange(0,5);c.alignmentChooser.selectedSegment=1;[c changeAlignment:c.alignmentChooser];
    check([c.state[@"runs"][0][@"style"][@"alignment"] isEqual:@"center"],@"alignment control applies chosen segment");
    seed(c);c.textView.selectedRange=NSMakeRange(6,2);[c bold:nil];
    check([c.state[@"runs"][1][@"text"] isEqual:@"😀"] && [c.state[@"runs"][1][@"style"][@"bold"] boolValue],@"formatting respects UTF-16 emoji selections");
    [c underline:nil];[c italic:nil];[c undoEdit:nil];
    check([c.state[@"typing"][@"bold"] boolValue] && [c.state[@"typing"][@"underline"] boolValue] && ![c.state[@"typing"][@"italic"] boolValue],@"format button sequence and undo preserve other styles");
    seed(c);c.textView.selectedRange=NSMakeRange(0,5);
    // Popup notification can precede the editable field receiving its value.
    ((LWTestControl *)(id)c.fontChooser).objectValueOfSelectedItem=@"Times New Roman";
    [c comboBoxSelectionDidChange:[NSNotification notificationWithName:NSComboBoxSelectionDidChangeNotification object:c.fontChooser]];
    check([fontAt(c,0).familyName isEqual:@"Times New Roman"],@"popup selection uses selected item even while field still shows old font");
    [c changeFamily:c.fontChooser];[c undoEdit:nil];
    check([fontAt(c,0).familyName isEqual:@"Helvetica"] && c.textView.string.length>0,@"popup notification plus action creates only one formatting undo step");
    [c redoEdit:nil];
    c.updatingControls=YES;((LWTestControl *)(id)c.fontChooser).objectValueOfSelectedItem=@"Courier";
    [c comboBoxSelectionDidChange:[NSNotification notificationWithName:NSComboBoxSelectionDidChangeNotification object:c.fontChooser]];
    c.updatingControls=NO;
    check([fontAt(c,0).familyName isEqual:@"Times New Roman"],@"programmatic toolbar refresh cannot apply a font selection");
    seed(c);c.textView.selectedRange=NSMakeRange(0,5);[c bold:nil];c.fontChooser.stringValue=@"Georgia";[c changeFamily:c.fontChooser];
    check(([[NSFontManager sharedFontManager] traitsOfFont:fontAt(c,0)]&NSBoldFontMask)!=0,@"changing font family preserves bold");
    NSError *error=nil;NSURL *url=[NSURL fileURLWithPath:[NSFileManager.defaultManager.currentDirectoryPath stringByAppendingPathComponent:@"tmp/beta/font-roundtrip.rtf"]];
    check([c saveURL:url error:&error],@"controller saves chosen font to RTF");
    [c command:@{@"op":@"new"} render:YES];
    check([c openURL:url error:&error] && [fontAt(c,0).familyName isEqual:@"Georgia"],@"controller reopen retains chosen font");
    c.findPanel=(id)[LWTestWindow new];c.findField=(id)[LWTestControl new];c.replaceField=(id)[LWTestControl new];c.findStatus=(id)[LWTestControl new];c.caseSensitive=(id)[LWTestControl new];
    c.findField.stringValue=@"hello";c.caseSensitive.state=NSControlStateValueOff;
    [c findNext:nil];check([c.state[@"found"] boolValue] && c.textView.selectedRange.length==5,@"find action locates text case-insensitively");
    c.replaceField.stringValue=@"Goodbye";[c replaceMatch:nil];check([c.textView.string hasPrefix:@"Goodbye"],@"replace action changes selected match");
    [c undoEdit:nil];check([c.textView.string hasPrefix:@"Hello"],@"undo restores replaced match");
    c.findField.stringValue=@"paragraph";c.replaceField.stringValue=@"line";[c replaceAll:nil];check([c.textView.string hasSuffix:@"Second line"],@"Replace All action updates document");
    c.caseSensitive.state=NSControlStateValueOn;c.findField.stringValue=@"HELLO";[c findNext:nil];
    check(![c.state[@"found"] boolValue],@"Match Case control rejects different case");
    LWTestController *other=controller([NSString stringWithUTF8String:argv[1]]);seed(other);
    other.textView.selectedRange=NSMakeRange(0,5);other.fontChooser.stringValue=@"Courier";[other changeFamily:other.fontChooser];
    check([fontAt(other,0).familyName isEqual:@"Courier"] && [fontAt(c,0).familyName isEqual:@"Georgia"],@"font changes remain isolated between document controllers");
    c.lastError=nil;NSDictionary *unchanged=c.state;url=[url URLByDeletingLastPathComponent];
    check(![c saveURL:url error:&error] && [c.state isEqual:unchanged],@"failed controller save preserves current state");
    [c command:@{@"op":@"new"} render:YES];[c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"A 😀 catt sat. Teh cat"} render:YES];
    check([c.state[@"preferences"][@"checkSpelling"] boolValue],@"spelling checks are on by default");
    [c toggleSpelling:nil];
    check(c.spellingRanges.count==0,@"no words are marked while spelling checks are off");
    [c toggleSpelling:nil];
    check([c.state[@"preferences"][@"checkSpelling"] boolValue] && !c.textView.continuousSpellCheckingEnabled,@"spelling action turns on the built-in checker, never the system one");
    check(c.spellingRanges.count==2 && NSEqualRanges(c.spellingRanges[0].rangeValue,NSMakeRange(5,4)) && NSEqualRanges(c.spellingRanges[1].rangeValue,NSMakeRange(15,3)),@"unknown words are marked at the right UTF-16 positions after an emoji");
    {NSMenu *menu=[NSMenu new];[c addSpellingSuggestionsAt:6 toMenu:menu];
     check(menu.numberOfItems==2 && [[menu itemAtIndex:0].title isEqual:@"cat"],@"context menu offers the Lean checker's suggestion");
     [c performSelector:@selector(useSuggestion:) withObject:[menu itemAtIndex:0]];
     check([c.textView.string isEqual:@"A 😀 cat sat. Teh cat"] && c.spellingRanges.count==1,@"choosing a suggestion replaces the word and clears its mark");
     NSMenu *plain=[NSMenu new];[c addSpellingSuggestionsAt:9 toMenu:plain];check(plain.numberOfItems==0,@"no suggestions are offered on a known word");}
    [c toggleSpelling:nil];check(c.spellingRanges.count==0 && ![c.state[@"preferences"][@"checkSpelling"] boolValue],@"turning spelling checks off removes the marks");
    c.alignmentChooser.selectedSegment=-1;
    @try{[c changeAlignment:c.alignmentChooser];check(YES,@"unset alignment selection does not crash");}
    @catch(NSException *exception){check(NO,@"unset alignment selection does not crash");}
    seed(c);c.textView.selectedRange=NSMakeRange(0,5);c.fontChooser.stringValue=@"Georgia";[c changeFamily:c.fontChooser];
    c.textView.selectedRange=[c.textView.string rangeOfString:@"Second"];c.answers=@[@"Current selection",@"0"];
    [c defineNamedStyle:nil];
    check([c.state[@"styles"][0][@"patch"][@"font"] isEqual:@"Helvetica"],@"Define Named Style captures current selection rather than stale toolbar style");
    // Production file actions, with only user decisions replaced by test doubles.
    NSURL *officeDir=[NSURL fileURLWithPath:[NSFileManager.defaultManager.currentDirectoryPath stringByAppendingPathComponent:@"tmp/beta/office"] isDirectory:YES];
    [NSFileManager.defaultManager removeItemAtURL:officeDir error:NULL];
    [NSFileManager.defaultManager createDirectoryAtURL:officeDir withIntermediateDirectories:YES attributes:nil error:NULL];
    NSAttributedString *foreign=[[NSAttributedString alloc]initWithString:@"External café 😀" attributes:@{NSFontAttributeName:[NSFont fontWithName:@"Georgia-Bold" size:15]}];
    NSData *foreignBytes=[foreign dataFromRange:NSMakeRange(0,foreign.length) documentAttributes:@{NSDocumentTypeDocumentAttribute:NSOfficeOpenXMLTextDocumentType} error:&error];
    NSURL *docx=[officeDir URLByAppendingPathComponent:@"foreign.docx"];
    [foreignBytes writeToURL:docx atomically:YES];c.foreignDecision=0;c.lastError=nil;
    BOOL importedDOCX=[c openURL:docx error:&error]; if(!importedDOCX)fprintf(stderr,"DOCX IMPORT: %s\n",error.localizedDescription.UTF8String);
    check(importedDOCX && [c.textView.string hasPrefix:@"External café 😀"],@"open external DOCX through native converter and Lean validation");
    check([fontAt(c,0).familyName isEqual:@"Georgia"] && ([[NSFontManager sharedFontManager] traitsOfFont:fontAt(c,0)]&NSBoldFontMask),@"DOCX import preserves font family and bold");
    NSUInteger warnings=c.overwritePrompts;
    [c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"Edited "} render:YES];
    [c saveDocument:nil];
    check(c.overwritePrompts==warnings+1 && [c.state[@"dirty"] boolValue] && [[NSData dataWithContentsOfURL:docx] isEqual:foreignBytes],@"cancel foreign overwrite preserves bytes and unsaved state");
    check(!c.lastError,@"choosing Cancel in the overwrite question shows no error");
    c.foreignDecision=2;NSUInteger choices=c.saveAsCalls;[c saveDocument:nil];
    check(c.saveAsCalls==choices+1 && [[NSData dataWithContentsOfURL:docx] isEqual:foreignBytes],@"choose-new-filename path leaves original untouched when chooser is cancelled");
    c.foreignDecision=1;c.lastError=nil;choices=c.saveAsCalls;[c saveDocument:nil];
    check(!c.lastError && [c.state[@"dirty"] boolValue] && [[NSData dataWithContentsOfURL:docx] isEqual:foreignBytes],@"cancelling Word conversion preserves file bytes and unsaved changes");
    c.acceptLossy=YES;[c saveDocument:nil];
    check(!c.lastError && [c.state[@"dirty"] boolValue] && [c.fileURL isEqual:docx] && c.saveAsCalls==choices,@"exporting a Word copy does not mark the document saved");
    check([[NSData dataWithContentsOfURL:[docx URLByAppendingPathExtension:@"bak"]] isEqual:foreignBytes],@"foreign DOCX backup contains original bytes");
    check(LWIsUnchangedOwnFile(docx),@"successful save records matching LeanWrite provenance");
    warnings=c.overwritePrompts;[c saveDocument:nil];
    check(c.overwritePrompts==warnings,@"unchanged LeanWrite-created file does not repeat foreign-file warning");
    // In-place write deliberately retains extended attributes: digest must still detect it.
    [foreignBytes writeToURL:docx atomically:NO];
    check(!LWIsUnchangedOwnFile(docx),@"external edit invalidates provenance even when the tag survives");
    c.foreignDecision=0;[c saveDocument:nil];
    check(c.overwritePrompts==warnings+1 && [[NSData dataWithContentsOfURL:docx] isEqual:foreignBytes],@"externally modified own file warns before overwrite");
    c.foreignDecision=1;c.acceptLossy=YES;
    for(NSString *ext in @[@"odt",@"txt",@"html",@"leanwrite",@"lword",@"leanword"]){
        seed(c);NSURL *target=[officeDir URLByAppendingPathComponent:[@"Roundtrip." stringByAppendingString:ext]];error=nil;
        check([c saveURL:target error:&error],[NSString stringWithFormat:@"write %@ format",ext]);
        if(LWIsOfficeExtension(ext) && ![ext isEqual:@"txt"])
            check([c.state[@"dirty"] boolValue],@"office export leaves the active document unsaved");
        if(![ext isEqual:@"html"]){
            NSString *expected=[c.textView.string copy];
            BOOL importedTarget=[c openURL:target error:&error];if(!importedTarget)fprintf(stderr,"IMPORT %s: %s\n",ext.UTF8String,error.localizedDescription.UTF8String);
            check(importedTarget && [c.textView.string stringByTrimmingCharactersInSet:NSCharacterSet.newlineCharacterSet].length>0 && [c.textView.string hasPrefix:expected],[NSString stringWithFormat:@"open %@ preserves Unicode sample text",ext]);
            choices=c.saveAsCalls;c.lastError=nil;[c saveDocument:nil];
            check(!c.lastError && c.saveAsCalls==choices && [c.fileURL isEqual:target],[NSString stringWithFormat:@"Save retains %@ filename",ext]);
        }else {
            NSString *html=[NSString stringWithContentsOfURL:target encoding:NSUTF8StringEncoding error:NULL];
            check([html rangeOfString:@"<html" options:NSCaseInsensitiveSearch].location!=NSNotFound,@"HTML export contains a real HTML document");
        }
    }
    // Failed conversion must leave the current in-memory document and path intact.
    NSDictionary *officeUnchanged=c.state;NSURL *unchangedURL=c.fileURL;
    NSURL *bad=[officeDir URLByAppendingPathComponent:@"bad.docx"];[@"not a ZIP" writeToURL:bad atomically:YES encoding:NSUTF8StringEncoding error:NULL];
    check(![c openURL:bad error:&error] && [c.state isEqual:officeUnchanged] && [c.fileURL isEqual:unchangedURL],@"malformed DOCX preserves editor state and current filename");
    NSURL *blocked=[officeDir URLByAppendingPathComponent:@"blocked.docx"];[foreignBytes writeToURL:blocked atomically:YES];
    [NSFileManager.defaultManager createDirectoryAtURL:[blocked URLByAppendingPathExtension:@"bak"] withIntermediateDirectories:NO attributes:nil error:NULL];
    c.foreignDecision=1;
    check(![c saveURL:blocked error:&error] && [[NSData dataWithContentsOfURL:blocked] isEqual:foreignBytes],@"failed interchange backup prevents destination overwrite");
    // Private mode. These checks never write to the system clipboard; they
    // assert that its change counter stays where it was.
    {
        NSString *engine=[NSString stringWithUTF8String:argv[1]];
        LWApplication *app=[LWApplication new];app.smokeMode=YES;
        app.settingsURL=[NSURL fileURLWithPath:[NSTemporaryDirectory() stringByAppendingPathComponent:[NSUUID.UUID.UUIDString stringByAppendingPathExtension:@"json"]]];
        LWTestController *p1=controller(engine),*p2=controller(engine);
        p1.application=app;p2.application=app;[app.documents addObject:p1];[app.documents addObject:p2];
        seed(p1);
        check(![p1 privateMode],@"Private mode is off by default");
        [app setPrivateModeEnabled:YES];
        check([p1 privateMode] && [p2 privateMode],@"Private mode reaches the Lean state of every open document");
        check([p1.status.stringValue containsString:@"Private mode"],@"status line shows Private mode");
        NSInteger systemClipboard=NSPasteboard.generalPasteboard.changeCount;
        p1.textView.selectedRange=NSMakeRange(0,5);p1.lastError=nil;[p1 copySelection:nil];
        check(!p1.lastError && NSPasteboard.generalPasteboard.changeCount==systemClipboard,@"Private mode Copy leaves the system clipboard untouched");
        check([app.internalClipboard[@"text"] isEqual:@"Hello"],@"Private mode Copy fills the internal buffer");
        p2.textView.selectedRange=NSMakeRange(0,0);[p2 pasteSelection:nil];
        check([p2.textView.string hasPrefix:@"Hello"],@"internal buffer pastes into another open document");
        p1.textView.selectedRange=NSMakeRange(0,6);p1.lastError=nil;[p1 cutSelection:nil];
        check(!p1.lastError && NSPasteboard.generalPasteboard.changeCount==systemClipboard && [app.internalClipboard[@"text"] isEqual:@"Hello "] && ![p1.textView.string hasPrefix:@"Hello"],@"Private mode Cut removes the text and keeps it internal");
        p2.textView.selectedRange=NSMakeRange(0,0);[p2 pastePlain:nil];
        check([p2.textView.string hasPrefix:@"Hello Hello"],@"internal buffer pastes as plain text");
        NSError *refused=nil;
        check(!LWCopySelection(p1.core,nil,&refused) && [refused.localizedDescription containsString:@"Private mode"],@"Lean refuses a system-clipboard copy in Private mode");
        NSURL *recovery=[NSURL fileURLWithPath:[NSTemporaryDirectory() stringByAppendingPathComponent:[NSUUID.UUID.UUIDString stringByAppendingPathExtension:@"leanwrite"]]];
        [@"stale" writeToURL:recovery atomically:YES encoding:NSUTF8StringEncoding error:NULL];
        p1.recoveryURL=recovery;[p1 writeRecovery];
        check([p1.state[@"dirty"] boolValue] && ![NSFileManager.defaultManager fileExistsAtPath:recovery.path],@"Private mode writes no recovery copy and removes an earlier one");
        [app setPreference:@"checkSpelling" enabled:NO];[p1 toggleSpelling:nil];
        check([p1.state[@"preferences"][@"checkSpelling"] boolValue] && [p2.state[@"preferences"][@"checkSpelling"] boolValue] && !p1.textView.continuousSpellCheckingEnabled,@"Private mode allows the built-in spelling checker, in every document");
        NSString *settings=[NSString stringWithContentsOfURL:app.settingsURL encoding:NSUTF8StringEncoding error:NULL];
        check([settings isEqual:@"{\"author\":\"\",\"checkSpelling\":true,\"defaultFont\":\"Helvetica\",\"defaultPage\":{\"bottom\":72,\"footer\":\"\",\"header\":\"\",\"height\":792,\"left\":72,\"numbers\":true,\"right\":72,\"tabs\":null,\"top\":72,\"width\":612},\"defaultSize\":24,\"privateMode\":true,\"recentFiles\":[],\"smartDashes\":false,\"smartQuotes\":false}"],@"settings file holds exactly the preferences and no document text");
        LWApplication *relaunched=[LWApplication new];relaunched.smokeMode=YES;relaunched.settingsURL=app.settingsURL;
        LWTestController *p3=controller(engine);p3.application=relaunched;[relaunched.documents addObject:p3];[relaunched loadSettings];
        check([relaunched privateMode] && [p3 privateMode] && [relaunched.preferences[@"checkSpelling"] boolValue],@"settings file restores the preferences at the next launch");
        [@"{\"privateMode\":\"yes\",\"notes\":\"x\"}" writeToURL:app.settingsURL atomically:YES encoding:NSUTF8StringEncoding error:NULL];
        LWApplication *damaged=[LWApplication new];damaged.smokeMode=YES;damaged.settingsURL=app.settingsURL;
        LWTestController *p4=controller(engine);p4.application=damaged;[damaged.documents addObject:p4];[damaged loadSettings];
        check(![damaged privateMode] && ![p4 privateMode],@"a damaged settings file is ignored");
        [p1 toggleSpelling:nil];
        p1.lastError=nil;
        check([p1 textView:(id)p1.textView clickedOnLink:@"https://example.com" atIndex:0] && p1.lastError,@"Private mode does not hand links to other applications");
        [app setPrivateModeEnabled:NO];[p1 writeRecovery];
        check(![p1 privateMode] && ![NSFileManager.defaultManager fileExistsAtPath:recovery.path],@"recovery starts off regardless of Private mode");
        app.recoveryEnabled=YES;[p1 writeRecovery];
        check([NSFileManager.defaultManager fileExistsAtPath:recovery.path],@"opting in writes a recovery copy");
        [app setPrivateModeEnabled:YES];[p1 writeRecovery];
        check(![NSFileManager.defaultManager fileExistsAtPath:recovery.path],@"Private mode overrides recovery consent");
        [app setPrivateModeEnabled:NO];[p1 writeRecovery];
        app.recoveryEnabled=NO;
        check(![NSFileManager.defaultManager fileExistsAtPath:recovery.path],@"turning recovery off removes the current copy");
    }
    // RTF written by another program uses control words the engine's reader
    // refuses; the app opens such a file through the macOS converter instead.
    NSURL *foreignRTF=[officeDir URLByAppendingPathComponent:@"foreign.rtf"];
    [@"{\\rtf1\\ansi\\deftab720\\adeflang1025{\\fonttbl{\\f0 Helvetica;}}\\f0\\fs24 Foreign {\\b bold} text}" writeToURL:foreignRTF atomically:YES encoding:NSASCIIStringEncoding error:NULL];
    error=nil;
    check([c openURL:foreignRTF error:&error] && [c.textView.string hasPrefix:@"Foreign bold text"],@"RTF written by another program opens as an import");
    // The file the desktop checks used until 16 December 2026 as "unsupported": it is opened too.
    NSURL *pictRTF=[officeDir URLByAppendingPathComponent:@"pict.rtf"];
    [@"{\\rtf1{\\pict 00}}" writeToURL:pictRTF atomically:YES encoding:NSASCIIStringEncoding error:NULL];
    error=nil;
    check([c openURL:pictRTF error:&error] && c.importedInterchange,@"RTF with only a picture the engine cannot read opens as an import");
    NSURL *badRTF=[officeDir URLByAppendingPathComponent:@"nested.rtf"];
    [[[@"{\\rtf1 " stringByAppendingString:[@"" stringByPaddingToLength:500 withString:@"{" startingAtIndex:0]] stringByAppendingString:[@"x" stringByPaddingToLength:502 withString:@"}" startingAtIndex:0]] writeToURL:badRTF atomically:YES encoding:NSASCIIStringEncoding error:NULL];
    NSDictionary *beforeBadRTF=c.state;error=nil;
    check(![c openURL:badRTF error:&error] && error && [c.state isEqual:beforeBadRTF],@"deeply nested RTF is still refused and leaves the document alone");
    // A new table must not stay selected as a whole, nor a new footnote marker:
    // the next key pressed would replace it.
    seed(c);c.textView.selectedRange=NSMakeRange(c.textView.string.length,0);[c syncSelection];
    [c command:@{@"op":@"replace",@"first":c.state[@"first"],@"last":c.state[@"last"],@"text":@"\n"} render:YES];
    NSUInteger tableStart=[c.state[@"first"] unsignedIntegerValue];
    c.answers=@[@"3",@"2"];[c insertTable:nil];
    check([c.state[@"first"] unsignedIntegerValue]==tableStart && [c.state[@"last"] unsignedIntegerValue]==tableStart+8 && [[c.textView.string substringWithRange:c.textView.selectedRange] isEqual:@"Cell 1,1"],@"Insert Table selects only the first cell's placeholder");
    [c command:@{@"op":@"type",@"first":c.state[@"first"],@"last":c.state[@"last"],@"text":@"A"} render:YES];
    check([c.textView.string containsString:@"A\nCell 1,2\nCell 2,1"],@"typing after Insert Table fills the first cell and keeps the table");
    // Insert Table with the cursor at the end of a line of text makes its own paragraph.
    seed(c);c.textView.selectedRange=NSMakeRange(c.textView.string.length,0);[c syncSelection];
    NSUInteger lineEnd=[c.state[@"first"] unsignedIntegerValue];
    c.answers=@[@"2",@"2"];[c insertTable:nil];
    check(lineEnd>0 && [c.state[@"first"] unsignedIntegerValue]==lineEnd+1 && [[c.textView.string substringWithRange:c.textView.selectedRange] isEqual:@"Cell 1,1"],@"Insert Table at the end of a line starts a new paragraph and selects the first cell");
    // An unsupported file is named by its own extension, not always as Numbers.
    NSURL *odd=[[NSURL fileURLWithPath:NSTemporaryDirectory()] URLByAppendingPathComponent:@"leanwrite-odd.xyz"];
    [@"x" writeToURL:odd atomically:YES encoding:NSUTF8StringEncoding error:NULL];error=nil;
    check(![c openURL:odd error:&error] && [error.localizedDescription containsString:@".xyz"] && ![error.localizedDescription containsString:@"Numbers"],@"an unsupported file is named by its own extension");
    seed(c);c.textView.selectedRange=NSMakeRange(5,0);[c syncSelection];
    c.answers=@[@"A note"];[c addFootnote:nil];
    NSUInteger notes=0;for(NSDictionary *m in c.state[@"annotations"])if([m[@"kind"] isEqual:@"footnote"])notes++;
    check(notes==1 && [c.state[@"first"] isEqual:c.state[@"last"]] && [c.state[@"first"] unsignedIntegerValue]>5,@"Insert Footnote leaves the caret after the marker");
    // A LeanWrite or RTF file changed by another program is not replaced without asking.
    for(NSString *ext in @[@"leanwrite",@"rtf"]){
        seed(c);NSURL *own=[officeDir URLByAppendingPathComponent:[@"changed-outside." stringByAppendingString:ext]];error=nil;
        [NSFileManager.defaultManager removeItemAtURL:own error:NULL];
        BOOL first=[c saveURL:own error:&error];
        [c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"More "} render:YES];
        NSUInteger asked=c.changedPrompts;c.lastError=nil;[c saveDocument:nil];
        check(first && c.changedPrompts==asked && !c.lastError && ![c.state[@"dirty"] boolValue],[NSString stringWithFormat:@"saving an unchanged .%@ file again asks nothing",ext]);
        NSData *outside=[@"EXTERNAL EDIT by another program" dataUsingEncoding:NSUTF8StringEncoding];[outside writeToURL:own atomically:YES];
        [c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"Mine "} render:YES];
        c.changedDecision=0;asked=c.changedPrompts;c.lastError=nil;[c saveDocument:nil];
        check(c.changedPrompts==asked+1 && !c.lastError && [c.state[@"dirty"] boolValue] && [[NSData dataWithContentsOfURL:own] isEqual:outside],[NSString stringWithFormat:@"a .%@ file changed by another program: Save asks, and Cancel keeps the other program's version",ext]);
        c.changedDecision=2;NSUInteger chosen=c.saveAsCalls;[c saveDocument:nil];
        check(c.saveAsCalls==chosen+1 && [[NSData dataWithContentsOfURL:own] isEqual:outside],[NSString stringWithFormat:@"a .%@ file changed by another program: Choose New Filename leaves it alone",ext]);
        c.changedDecision=1;c.lastError=nil;[c saveDocument:nil];
        check(!c.lastError && ![c.state[@"dirty"] boolValue] && ![[NSData dataWithContentsOfURL:own] isEqual:outside] && [[NSData dataWithContentsOfURL:[own URLByAppendingPathExtension:@"bak"]] isEqual:outside],[NSString stringWithFormat:@"a .%@ file changed by another program: Overwrite saves and keeps the other version as .bak",ext]);
        asked=c.changedPrompts;[c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"Again "} render:YES];[c saveDocument:nil];
        check(c.changedPrompts==asked,[NSString stringWithFormat:@"after that the .%@ file saves without a question",ext]);
    }
    // A Word file's headings and lists arrive as headings and lists.
    error=nil;
    BOOL structured=[c openURL:[NSURL fileURLWithPath:@"SRC/TEST/native_fixtures/headings-lists.docx"] error:&error];
    if(!structured)fprintf(stderr,"HEADINGS DOCX: %s\n",error.localizedDescription.UTF8String);
    NSDictionary *(^runWith)(NSString *)=^NSDictionary *(NSString *text){for(NSDictionary *run in c.state[@"runs"])if([run[@"text"] containsString:text])return run[@"style"];return nil;};
    check(structured && [runWith(@"Report title")[@"bold"] boolValue] && [runWith(@"Report title")[@"size"] integerValue]==40 && [runWith(@"Sub heading")[@"bold"] boolValue] && [runWith(@"Sub heading")[@"size"] integerValue]==32,@"a Word file's headings open bold and at heading sizes");
    check(![runWith(@"Intro paragraph")[@"bold"] boolValue] && [runWith(@"Intro paragraph")[@"size"] integerValue]==24 && [runWith(@"Intro paragraph")[@"list"] integerValue]==0,@"body text of the Word file stays plain");
    check([runWith(@"First bullet")[@"list"] integerValue]==1 && [runWith(@"Second bullet")[@"list"] integerValue]==1 && [runWith(@"Step one")[@"list"] integerValue]==2,@"a Word file's bulleted and numbered paragraphs open as LeanWrite list items");
    check(![c.textView.string containsString:@"\t"] && ![c.textView.string containsString:@"•"] && [c.textView.string containsString:@"A1\nB1\nA2\nB2"],@"the converter's own bullet characters are not left in the text");
    [c updateStatus];
    check([[(id)c.status stringValue] containsString:@"Imported"] && ![[(id)c.status stringValue] containsString:@"complex features"],@"the status line says Imported in one word");
    // Image commands are greyed out when there is no image to act on.
    seed(c);NSMenuItem *rotate=[[NSMenuItem alloc]initWithTitle:@"Rotate Image Right" action:NULL keyEquivalent:@""];rotate.representedObject=@"rotateImageRight:";
    NSMenuItem *cellMenu=[[NSMenuItem alloc]initWithTitle:@"Cell Background" action:NULL keyEquivalent:@""];cellMenu.representedObject=@"tableBackgroundMenu:";
    check(![c validateMenuItem:rotate] && ![c validateMenuItem:cellMenu],@"Rotate Image and Cell Background are unavailable in plain text");
    // ---- Faults from the hand tests of 13 December, fixed 14 December ----
    // An opened text file counts as saved until it is edited.
    {NSURL *plain=[officeDir URLByAppendingPathComponent:@"unchanged.txt"];[@"Plain text\nSecond line\n" writeToURL:plain atomically:YES encoding:NSUTF8StringEncoding error:NULL];error=nil;
     check([c openURL:plain error:&error] && ![c.state[@"dirty"] boolValue],@"an opened text file is not marked as changed");}
    // Footnote markers are numbered 1, 2, ... whatever else the document holds.
    seed(c);c.textView.selectedRange=NSMakeRange(0,5);[c syncSelection];c.answers=@[@"note"];[c addComment:nil];
    c.textView.selectedRange=NSMakeRange(5,0);[c syncSelection];c.answers=@[@"First note"];[c addFootnote:nil];
    c.textView.selectedRange=NSMakeRange(c.textView.string.length,0);[c syncSelection];c.answers=@[@"Second note"];[c addFootnote:nil];
    check([c.textView.string hasPrefix:@"Hello[1]"] && [c.textView.string hasSuffix:@"[2]"],@"footnote markers are numbered from 1 in the order they are added");
    // Tab in a table goes to the next cell and selects what is in it.
    [c command:@{@"op":@"new"} render:YES];c.answers=@[@"2",@"2"];[c insertTable:nil];
    {NSString *t=[c.textView.string copy];NSRange cell2=[t paragraphRangeForRange:NSMakeRange(NSMaxRange([t paragraphRangeForRange:NSMakeRange(0,0)]),0)];
     c.textView.selectedRange=NSMakeRange(0,0);[c syncSelection];
     BOOL handled=[c textView:(id)c.textView doCommandBySelector:@selector(insertTab:)];
     check(handled && [c.state[@"first"] unsignedIntegerValue]==cell2.location && [c.state[@"last"] unsignedIntegerValue]==NSMaxRange(cell2)-1 && cell2.length>1,@"Tab in a table selects the contents of the next cell");
     [c textView:(id)c.textView doCommandBySelector:@selector(insertBacktab:)];
     check([c.state[@"first"] unsignedIntegerValue]==0 && [c.state[@"last"] unsignedIntegerValue]==cell2.location-1,@"Shift+Tab in a table selects the contents of the previous cell");
     // Insert Column Left puts the cursor in the new cell of the same row.
     NSRange cell3=[t paragraphRangeForRange:NSMakeRange(NSMaxRange(cell2),0)],cell4=[t paragraphRangeForRange:NSMakeRange(NSMaxRange(cell3),0)];
     c.textView.selectedRange=NSMakeRange(cell4.location,0);[c syncSelection];[c tableColumnLeft:nil];
     NSString *after=c.textView.string;NSUInteger caret=[c.state[@"first"] unsignedIntegerValue];
     NSRange newCell=[after paragraphRangeForRange:NSMakeRange(caret,0)];
     // Row 2 is now: old cell 3, the new empty cell, old cell 4. One cell was added to row 1 before it.
     check(newCell.length==1 && newCell.location==cell4.location+1 && [[after substringWithRange:[after paragraphRangeForRange:NSMakeRange(NSMaxRange(newCell),0)]] isEqual:[t substringWithRange:cell4]],@"Insert Column Left leaves the cursor in the new cell beside the one it was in");
     NSMenu *menu=[NSMenu new];[c addContextItemsToMenu:menu];
     check([menu itemWithTitle:@"Table"].submenu.numberOfItems>=8 && ![menu itemWithTitle:@"Image"],@"the right-click menu has table commands when the cursor is in a table");}
    // Accept All and Reject All.
    seed(c);[c command:@{@"op":@"tracking",@"enabled":@YES} render:YES];
    [c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"A "} render:YES];[c command:@{@"op":@"replace",@"first":@8,@"last":@9,@"text":@""} render:YES];
    {NSString *tracked=[c.textView.string copy];NSUInteger pending=[c.state[@"revisions"] count];
     NSDictionary *before=[c.core send:@{@"op":@"exportNative"} error:NULL][@"file"];
     [c acceptAllChanges:nil];
     check(pending==2 && [c.state[@"revisions"] count]==0 && [c.textView.string isEqual:tracked],@"Accept All Changes accepts every tracked change and keeps the text");
     [c.core send:@{@"op":@"openNative",@"file":before} error:NULL];c.state=[c.core send:@{@"op":@"state"} error:NULL];[c applyState];
     [c rejectAllChanges:nil];
     check([c.state[@"revisions"] count]==0 && [c.textView.string isEqual:@"Hello 😀 world\nSecond paragraph"],@"Reject All Changes puts the text back as it was before the tracked changes");}
    // A LibreOffice file: fonts named LibreOffice's way arrive, and what is left out is said.
    error=nil;
    {BOOL lo=[c openURL:[NSURL fileURLWithPath:@"SRC/TEST/native_fixtures/libreoffice-sample.odt"] error:&error];
     if(!lo)fprintf(stderr,"LIBREOFFICE ODT: %s\n",error.localizedDescription.UTF8String);
     NSDictionary *(^runWith)(NSString *)=^NSDictionary *(NSString *text){for(NSDictionary *run in c.state[@"runs"])if([run[@"text"] containsString:text])return run[@"style"];return nil;};
     check(lo && [runWith(@"menlo code")[@"font"] isEqual:@"Menlo"] && ![runWith(@"E=mc")[@"font"] isEqual:@"Menlo"],@"a font named the LibreOffice way survives opening an OpenDocument file");
     check([runWith(@"Right aligned")[@"alignment"] isEqual:@"right"] && [runWith(@"Centred")[@"alignment"] isEqual:@"center"],@"alignment survives opening a LibreOffice file");
     NSArray *runs=c.state[@"runs"];BOOL sup=NO,sub=NO;for(NSDictionary *run in runs){if([run[@"text"] isEqual:@"2"] && [run[@"style"][@"position"] integerValue]==1)sup=YES;if([run[@"text"] isEqual:@"2"] && [run[@"style"][@"position"] integerValue]==2)sub=YES;}
     check(sup && sub,@"superscript and subscript survive opening a LibreOffice file");
     check([c.importNotice containsString:@"tables"] && [c.importNotice containsString:@"comments"] && ![c.importNotice containsString:@"pictures"],@"opening a file with a table and a comment says they were not brought in");}
    error=nil;[c openURL:[NSURL fileURLWithPath:@"SRC/TEST/native_fixtures/headings-lists.docx"] error:&error];
    check([c.importNotice containsString:@"tables"] && ![c.importNotice containsString:@"comments"],@"the notice names only what the file contains");
    {NSUInteger marked=0;for(NSDictionary *m in c.state[@"annotations"])if([m[@"kind"] isEqual:@"heading"]){
        NSString *t=c.textView.string;NSString *body=[t substringWithRange:NSMakeRange(LWUTF16Index(t,[m[@"first"] unsignedIntegerValue]),LWUTF16Index(t,[m[@"last"] unsignedIntegerValue])-LWUTF16Index(t,[m[@"first"] unsignedIntegerValue]))];
        if(([body isEqual:@"Report title"] && [m[@"level"] integerValue]==1) || ([body isEqual:@"Sub heading"] && [m[@"level"] integerValue]==2))marked++;}
     check(marked==2 && [[c currentParagraphStyle] isEqual:@"Heading 1"],@"a Word file's headings are real headings: the style chooser and the outline know them");
     NSString *shown=[c.textView.string copy];[c undoEdit:nil];
     check(![c.state[@"dirty"] boolValue] && [c.textView.string isEqual:shown] && [c.state[@"typing"][@"size"] integerValue]==40,@"an imported file with headings is unchanged, has nothing to undo, and the toolbar shows the first line's formatting");
     [c updateStatus];check([[(id)c.status stringValue] containsString:@"Word file"] && ![[(id)c.status stringValue] containsString:@"LeanWrite"],@"the status line names the kind of file");
     c.answers=@[@""];[c command:@{@"op":@"tracking",@"enabled":@YES} render:YES];[c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"X"} render:YES];}
    // Tracked deletions are shown: struck through, in a gap, beside the place.
    {[c command:@{@"op":@"new"} render:YES];[c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"one two three\nlast"} render:YES];
     NSDictionary *plainStyle=[c.textView.textStorage attributesAtIndex:0 effectiveRange:NULL];
     [c command:@{@"op":@"tracking",@"enabled":@YES} render:YES];[c command:@{@"op":@"replace",@"first":@4,@"last":@8,@"text":@""} render:YES];
     NSTextStorage *shown=c.textView.textStorage;NSDictionary *mark=[shown attribute:LWDeletedTextAttributeName atIndex:3 effectiveRange:NULL];
     check([c.textView.string isEqual:@"one three\nlast"] && [mark[@"text"] isEqual:@"two "] && ![mark[@"before"] boolValue] && [[shown attribute:NSKernAttributeName atIndex:3 effectiveRange:NULL] doubleValue]>=[mark[@"width"] doubleValue] && [mark[@"width"] doubleValue]>10,@"a tracked deletion leaves the text out of the document but shows it, in a gap of its own width");
     check([LWDeletedTextShownAt(shown,4) isEqual:@"two "] && LWDeletedTextShownAt(shown,2)==nil,@"the deleted text is shown at the place it was deleted from and nowhere else");
     [c command:@{@"op":@"replace",@"first":@10,@"last":@12,@"text":@""} render:YES];shown=c.textView.textStorage;
     NSDictionary *atStart=[shown attribute:LWDeletedTextAttributeName atIndex:10 effectiveRange:NULL];NSParagraphStyle *moved=[shown attribute:NSParagraphStyleAttributeName atIndex:10 effectiveRange:NULL];
     check([atStart[@"text"] isEqual:@"la"] && [atStart[@"before"] boolValue] && moved.firstLineHeadIndent>=[atStart[@"width"] doubleValue],@"text deleted at the start of a line is shown in front of the line");
     check(![LWAttributedDocument(c.state) attribute:LWDeletedTextAttributeName atIndex:3 effectiveRange:NULL] && ![LWAttributedDocument(c.state) attribute:NSKernAttributeName atIndex:3 effectiveRange:NULL],@"the gaps are for the screen and print only: the document handed to other formats has none");
     [c acceptAllChanges:nil];shown=c.textView.textStorage;
     check(![shown attribute:LWDeletedTextAttributeName atIndex:3 effectiveRange:NULL] && [[shown attributesAtIndex:3 effectiveRange:NULL] isEqual:plainStyle],@"accepting the deletions removes the struck-through text and its gap");
     // A deletion made across an earlier deletion shows the earlier text inside its own, in the original order.
     [c command:@{@"op":@"new"} render:YES];[c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"one two three"} render:YES];
     [c command:@{@"op":@"tracking",@"enabled":@YES} render:YES];[c command:@{@"op":@"replace",@"first":@4,@"last":@8,@"text":@""} render:YES];
     BOOL across=[c command:@{@"op":@"replace",@"first":@2,@"last":@6,@"text":@""} render:YES];
     check(across && [c.textView.string isEqual:@"onree"] && [LWDeletedTextShownAt(c.textView.textStorage,2) isEqual:@"e two th"],@"deleting across a tracked deletion is accepted, and both deleted texts are shown as one, in their original order");
     [c rejectAllChanges:nil];
     check([c.textView.string isEqual:@"one two three"] && ![c.state[@"revisions"] count],@"Reject All Changes after deleting across a deletion gives back the text");
     [c command:@{@"op":@"tracking",@"enabled":@NO} render:YES];
     // Inspect Annotations and the author dialog say what they should.
     [c command:@{@"op":@"new"} render:YES];[c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"alpha beta"} render:YES];
     [c command:@{@"op":@"tracking",@"enabled":@YES} render:YES];[c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"X"} render:YES];
     c.answers=nil;[c inspectAnnotations:nil];
     check([c.lastAskTitle hasPrefix:@"No comments, notes, links or other annotations"] && [c.lastAskTitle containsString:@"Tracked changes (1 here)"],@"with only tracked changes, Inspect Annotations says there are no annotations and counts the tracked changes");
     [c command:@{@"op":@"tracking",@"enabled":@NO} render:YES];[c acceptAllChanges:nil];[c command:@{@"op":@"insertTable",@"rows":@2,@"columns":@3} render:YES];
     [c command:@{@"op":@"tracking",@"enabled":@YES} render:YES];NSUInteger tail=[c.state[@"characters"] unsignedIntegerValue];[c command:@{@"op":@"replace",@"first":@(tail),@"last":@(tail),@"text":@"Y"} render:YES];
     [c inspectAnnotations:nil];
     check([c.lastAskTitle containsString:@"table: 3 columns"] && [c.lastAskTitle containsString:@"Tracked changes (1 here)"],@"Inspect Annotations describes a table and mentions tracked changes beside other items");
     [c command:@{@"op":@"tracking",@"enabled":@NO} render:YES];}
    // The ruler: dragging the left marker moves every selected paragraph and keeps each one's own first-line offset.
    {[c command:@{@"op":@"new"} render:YES];[c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"aa\nbb\ncc"} render:YES];
     [c command:@{@"op":@"select",@"first":@0,@"last":@0} render:YES];[c command:@{@"op":@"paragraph",@"firstIndent":@360} render:YES];
     c.textView.selectedRange=NSMakeRange(0,8);[c syncSelection];
     ((LWTestText *)(id)c.textView).textContainer=[[NSTextContainer alloc] initWithSize:NSMakeSize(468,1000)];
     LWRulerView *ruler=[[LWRulerView alloc] initWithFrame:NSMakeRect(0,0,600,24)];ruler.controller=c;[ruler setIndent:@"left" points:36];
     NSMutableArray *indents=[NSMutableArray array],*firsts=[NSMutableArray array];
     for(NSDictionary *run in c.state[@"runs"]){[indents addObject:run[@"style"][@"indent"]?:@0];[firsts addObject:run[@"style"][@"firstIndent"]?:@0];}
     check(indents.count>=2 && [[NSSet setWithArray:indents] isEqual:[NSSet setWithObject:@720]] && [firsts.firstObject isEqual:@360] && [firsts.lastObject isEqual:@0],@"dragging the ruler's left marker moves all selected paragraphs and keeps each one's own first-line indent");}
    {NSMutableArray *formats=[NSMutableArray array];for(NSArray *f in LWSaveFormats())[formats addObject:f[1]];
     check([formats containsObject:@"rtf"] && [formats containsObject:@"txt"] && [formats.firstObject isEqual:@"leanwrite"],@"Save As offers Rich Text and plain text");}
    {NSURL *plain=[officeDir URLByAppendingPathComponent:@"unchanged.txt"];[c openURL:plain error:&error];check(c.importNotice==nil,@"a file with nothing left out gives no notice");}
    // Spelling suggestions in a document that contains an image.
    {NSBitmapImageRep *rep=[[NSBitmapImageRep alloc]initWithBitmapDataPlanes:NULL pixelsWide:4 pixelsHigh:4 bitsPerSample:8 samplesPerPixel:4 hasAlpha:YES isPlanar:NO colorSpaceName:NSDeviceRGBColorSpace bytesPerRow:0 bitsPerPixel:0];
     NSData *png=[rep representationUsingType:NSBitmapImageFileTypePNG properties:@{}];
     [c command:@{@"op":@"new"} render:YES];if(![c.state[@"preferences"][@"checkSpelling"] boolValue])[c toggleSpelling:nil];
     [c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"A cat "} render:YES];
     [c command:@{@"op":@"insertImage",@"data":[png base64EncodedStringWithOptions:0],@"caption":@"dot",@"width":@40} render:YES];
     NSUInteger end=[c.state[@"characters"] unsignedIntegerValue];
     [c command:@{@"op":@"replace",@"first":@(end),@"last":@(end),@"text":@" catt sat"} render:YES];
     NSRange word=[c.textView.string rangeOfString:@"catt"];NSMenu *menu=[NSMenu new];[c addSpellingSuggestionsAt:word.location+1 toMenu:menu];
     check(word.location!=NSNotFound && c.spellingRanges.count==1 && NSEqualRanges(c.spellingRanges[0].rangeValue,word) && menu.numberOfItems>=2 && [[menu itemAtIndex:0].title isEqual:@"cat"],@"spelling suggestions are offered in a document that contains an image");
     // A misspelled word touching the picture, and what inserting a picture leaves selected.
     [c command:@{@"op":@"new"} render:YES];[c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"two catt"} render:YES];
     check([c insertImageData:png caption:@"" width:0] && [c.state[@"first"] integerValue]==9 && [c.state[@"last"] integerValue]==9,@"after a picture is inserted the cursor is after it, so typing does not replace it");
     [c textView:c.textView shouldChangeTextInRange:c.textView.selectedRange replacementString:@" x"];
     NSUInteger pictures=0;for(NSDictionary *m in c.state[@"annotations"])if([m[@"kind"] isEqual:@"image"])pictures++;
     NSRange touching=[c.textView.string rangeOfString:@"catt"];NSMenu *beside=[NSMenu new];[c addSpellingSuggestionsAt:NSMaxRange(touching) toMenu:beside];
     check(pictures==1 && [c.textView.string hasSuffix:@" x"],@"typing after inserting a picture keeps the picture");
     check(beside.numberOfItems>=2 && [[beside itemAtIndex:0].title isEqual:@"cat"],@"a misspelled word touching a picture gets suggestions");
     NSPasteboard *board=[NSPasteboard pasteboardWithUniqueName];[board clearContents];[board setData:png forType:NSPasteboardTypePNG];
     check([c pasteFromPasteboard:board plain:NO] && ({NSUInteger n=0;for(NSDictionary *m in c.state[@"annotations"])if([m[@"kind"] isEqual:@"image"])n++;n;})==2,@"a picture on the clipboard is pasted as an image");
     {LWTextView *real=[[LWTextView alloc] initWithFrame:NSMakeRect(0,0,200,100)];real.richText=YES;real.importsGraphics=NO;
      check([real.readablePasteboardTypes containsObject:NSPasteboardTypePNG] && real.readablePasteboardTypes.count>3,@"the text view accepts a picture for pasting, so Paste is not switched off");}
     [board releaseGlobally];
     if([c.state[@"preferences"][@"checkSpelling"] boolValue])[c toggleSpelling:nil];}
    if(getenv("LEANWRITE_TEST_PAGES")){
        seed(c);NSURL *pages=[officeDir URLByAppendingPathComponent:@"Roundtrip.pages"];error=nil;
        BOOL pagesOK=[c saveURL:pages error:&error];
        if(pagesOK){NSString *expected=[c.textView.string copy];check([c openURL:pages error:&error] && [c.textView.string hasPrefix:expected],@"real Pages conversion round trip");}
        else fprintf(stderr,"PAGES NOT VERIFIED: %s\n",error.localizedDescription.UTF8String);
    }
    printf("%lu controller checks; %lu failures.\n",(unsigned long)checks,(unsigned long)failures);return failures?1:0;
}}
