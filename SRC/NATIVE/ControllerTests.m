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
@property NSInteger foreignDecision;
@property NSUInteger overwritePrompts;
@property NSUInteger saveAsCalls;
@property BOOL acceptLossy;
@end
@implementation LWTestController
- (void)showError:(NSError *)error {self.lastError=error;}
- (NSInteger)confirmForeignOverwrite:(NSURL *)url {(void)url;self.overwritePrompts++;return self.foreignDecision;}
- (BOOL)confirmLossyExport:(NSURL *)url {(void)url;return self.acceptLossy;}
- (BOOL)chooseSaveAs {self.saveAsCalls++;return NO;}
- (NSArray *)ask:(NSString *)title labels:(NSArray *)labels values:(NSArray *)values {(void)title;(void)labels;(void)values;return self.answers;}
@end
@interface LWController (TestActions)
- (void)changeFamily:(id)sender;
- (void)changeSize:(id)sender;
- (void)changeColor:(id)sender;
- (void)changeAlignment:(id)sender;
- (void)updateStatus;
@end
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
    check(c.overwritePrompts==warnings+1 && c.lastError && [c.state[@"dirty"] boolValue] && [[NSData dataWithContentsOfURL:docx] isEqual:foreignBytes],@"cancel foreign overwrite preserves bytes and unsaved state");
    c.foreignDecision=2;NSUInteger choices=c.saveAsCalls;[c saveDocument:nil];
    check(c.saveAsCalls==choices+1 && [[NSData dataWithContentsOfURL:docx] isEqual:foreignBytes],@"choose-new-filename path leaves original untouched when chooser is cancelled");
    c.foreignDecision=1;c.lastError=nil;choices=c.saveAsCalls;[c saveDocument:nil];
    check(!c.lastError && ![c.state[@"dirty"] boolValue] && [c.fileURL isEqual:docx] && c.saveAsCalls==choices,@"Save overwrites opened DOCX after consent without invoking Save As");
    check([[NSData dataWithContentsOfURL:[docx URLByAppendingPathExtension:@"bak"]] isEqual:foreignBytes],@"foreign DOCX backup contains original bytes");
    check(LWIsUnchangedOwnFile(docx),@"successful save records matching LeanWrite provenance");
    warnings=c.overwritePrompts;[c saveDocument:nil];
    check(c.overwritePrompts==warnings,@"unchanged LeanWrite-created file does not repeat foreign-file warning");
    // In-place write deliberately retains extended attributes: digest must still detect it.
    [foreignBytes writeToURL:docx atomically:NO];
    check(!LWIsUnchangedOwnFile(docx),@"external edit invalidates provenance even when the tag survives");
    c.foreignDecision=0;[c saveDocument:nil];
    check(c.overwritePrompts==warnings+1 && [[NSData dataWithContentsOfURL:docx] isEqual:foreignBytes],@"externally modified own file warns before overwrite");
    // MAC-1: a .leanwrite file changed by another program since it was saved here asks first.
    {NSURL *changed=[officeDir URLByAppendingPathComponent:@"changed.leanwrite"];
     seed(c);error=nil;
     check([c saveURL:changed error:&error],@"save a native file for the external-change checks");
     NSMutableData *outside=[NSMutableData dataWithContentsOfURL:changed];[outside appendBytes:"\n" length:1];[outside writeToURL:changed atomically:NO];
     [c command:@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"Edited "} render:YES];
     NSUInteger asked=c.overwritePrompts;c.foreignDecision=0;c.lastError=nil;[c saveDocument:nil];
     check(c.overwritePrompts==asked+1 && [c.state[@"dirty"] boolValue] && [[NSData dataWithContentsOfURL:changed] isEqual:outside],@"a native file changed outside is not overwritten without asking");
     c.foreignDecision=1;c.lastError=nil;[c saveDocument:nil];
     check(!c.lastError && ![c.state[@"dirty"] boolValue] && [[NSData dataWithContentsOfURL:[changed URLByAppendingPathExtension:@"bak"]] isEqual:outside],@"Overwrite saves it and keeps the other program's version as .bak");
     asked=c.overwritePrompts;[c saveDocument:nil];
     check(c.overwritePrompts==asked,@"a native file unchanged since it was saved is saved without asking");}
    c.foreignDecision=1;c.acceptLossy=YES;
    for(NSString *ext in @[@"odt",@"txt",@"html",@"leanwrite",@"lword",@"leanword"]){
        seed(c);NSURL *target=[officeDir URLByAppendingPathComponent:[@"Roundtrip." stringByAppendingString:ext]];error=nil;
        check([c saveURL:target error:&error],[NSString stringWithFormat:@"save %@ format",ext]);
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
        check(![p1 privateMode] && [NSFileManager.defaultManager fileExistsAtPath:recovery.path],@"turning Private mode off restores recovery copies");
        [NSFileManager.defaultManager removeItemAtURL:recovery error:NULL];
    }
    // RTF written by another program uses control words the engine's reader
    // refuses; the app opens such a file through the macOS converter instead.
    NSURL *foreignRTF=[officeDir URLByAppendingPathComponent:@"foreign.rtf"];
    [@"{\\rtf1\\ansi\\deftab720\\adeflang1025{\\fonttbl{\\f0 Helvetica;}}\\f0\\fs24 Foreign {\\b bold} text}" writeToURL:foreignRTF atomically:YES encoding:NSASCIIStringEncoding error:NULL];
    error=nil;
    check([c openURL:foreignRTF error:&error] && [c.textView.string hasPrefix:@"Foreign bold text"],@"RTF written by another program opens as an import");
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
    if(getenv("LEANWRITE_TEST_PAGES")){
        seed(c);NSURL *pages=[officeDir URLByAppendingPathComponent:@"Roundtrip.pages"];error=nil;
        BOOL pagesOK=[c saveURL:pages error:&error];
        if(pagesOK){NSString *expected=[c.textView.string copy];check([c openURL:pages error:&error] && [c.textView.string hasPrefix:expected],@"real Pages conversion round trip");}
        else fprintf(stderr,"PAGES NOT VERIFIED: %s\n",error.localizedDescription.UTF8String);
    }
    printf("%lu controller checks; %lu failures.\n",(unsigned long)checks,(unsigned long)failures);return failures?1:0;
}}
