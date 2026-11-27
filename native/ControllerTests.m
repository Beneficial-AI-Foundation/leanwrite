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
    if(argc!=2)return 2;LWTestController *c=controller([NSString stringWithUTF8String:argv[1]]);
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
    [c toggleSpelling:nil];check(c.textView.continuousSpellCheckingEnabled,@"spelling action toggles the text-view setting");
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
    if(getenv("LEANWRITE_TEST_PAGES")){
        seed(c);NSURL *pages=[officeDir URLByAppendingPathComponent:@"Roundtrip.pages"];error=nil;
        BOOL pagesOK=[c saveURL:pages error:&error];
        if(pagesOK){NSString *expected=[c.textView.string copy];check([c openURL:pages error:&error] && [c.textView.string hasPrefix:expected],@"real Pages conversion round trip");}
        else fprintf(stderr,"PAGES NOT VERIFIED: %s\n",error.localizedDescription.UTF8String);
    }
    printf("%lu controller checks; %lu failures.\n",(unsigned long)checks,(unsigned long)failures);return failures?1:0;
}}
