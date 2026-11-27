#import "Bridge.h"
@class LWApplication;

@interface LWTextView : NSTextView
@end

@interface LWController : NSObject <NSWindowDelegate, NSTextViewDelegate, NSMenuItemValidation, NSComboBoxDelegate>
@property (weak) LWApplication *application;
@property LWCore *core;
@property NSWindow *window;
@property LWTextView *textView;
@property NSTextField *status;
@property NSDictionary *state;
@property NSURL *fileURL;
@property NSString *untitledName;
@property NSURL *recoveryURL;
@property NSTimer *recoveryTimer;
@property BOOL applying;
@property BOOL updatingControls;
@property BOOL smokeMode;
@property BOOL importedInterchange;
@property NSString *smokeDirectory;
@property NSMutableArray<NSButton *> *formatButtons;
@property NSComboBox *fontChooser;
@property NSTextField *sizeChooser;
@property NSColorWell *colorWell;
@property NSSegmentedControl *alignmentChooser;
@property NSPanel *findPanel;
@property NSTextField *findField;
@property NSTextField *replaceField;
@property NSButton *caseSensitive;
@property NSTextField *findStatus;
- (instancetype)initWithApplication:(LWApplication *)application error:(NSError **)error;
- (void)show;
- (void)showError:(NSError *)error;
- (BOOL)command:(NSDictionary *)command render:(BOOL)render;
- (void)applyState;
- (void)syncSelection;
- (BOOL)openURL:(NSURL *)url error:(NSError **)error;
- (BOOL)saveURL:(NSURL *)url error:(NSError **)error;
- (NSInteger)confirmForeignOverwrite:(NSURL *)url;
- (BOOL)confirmLossyExport:(NSURL *)url;
- (BOOL)canReplaceDocument;
- (void)saveDocument:(id)sender;
- (void)saveDocumentAs:(id)sender;
- (void)undoEdit:(id)sender;
- (void)redoEdit:(id)sender;
- (void)changeFamily:(id)sender;
- (void)changeSize:(id)sender;
- (void)changeColor:(id)sender;
- (void)changeAlignment:(id)sender;
- (void)applyFontFamily:(NSString *)family;
- (void)bold:(id)sender;
- (void)italic:(id)sender;
- (void)underline:(id)sender;
- (void)copySelection:(id)sender;
- (void)cutSelection:(id)sender;
- (void)pasteSelection:(id)sender;
- (void)pastePlain:(id)sender;
- (BOOL)pasteFromPasteboard:(NSPasteboard *)pasteboard plain:(BOOL)plain;
- (void)showFind:(id)sender;
- (void)findNext:(id)sender;
- (void)findPrevious:(id)sender;
- (void)replaceMatch:(id)sender;
- (void)replaceAll:(id)sender;
- (void)paragraphOptions:(id)sender;
- (void)chooseTextColor:(id)sender;
- (void)automaticTextColor:(id)sender;
- (void)bulletList:(id)sender;
- (void)numberList:(id)sender;
- (void)removeList:(id)sender;
- (void)alignLeft:(id)sender;
- (void)alignCenter:(id)sender;
- (void)alignRight:(id)sender;
- (void)alignJustified:(id)sender;
@end

@interface LWController (Smoke)
- (void)runSmoke;
@end

@interface LWApplication : NSObject <NSApplicationDelegate, NSMenuItemValidation>
@property NSMutableArray<LWController *> *documents;
@property (weak) LWController *activeDocument;
@property NSMutableArray<NSURL *> *pendingURLs;
@property BOOL ready;
@property NSUInteger nextUntitledNumber;
@property BOOL smokeMode;
@property NSString *smokeDirectory;
- (LWController *)newController;
- (void)newDocument:(id)sender;
- (void)openDocument:(id)sender;
- (void)documentClosed:(LWController *)controller;
@end

@interface LWController (Features)
- (void)mailMerge:(id)sender;
- (void)pageSettings:(id)sender;
- (void)pageBreak:(id)sender;
- (void)exportPDF:(id)sender;
- (void)previewDocument:(id)sender;
- (void)printDocument:(id)sender;
- (void)addBookmark:(id)sender;
- (void)addLink:(id)sender;
- (void)addComment:(id)sender;
- (void)addFootnote:(id)sender;
- (void)insertReference:(id)sender;
- (void)updateFields:(id)sender;
- (void)addEndnote:(id)sender;
- (void)addSection:(id)sender;
- (void)markHeading:(id)sender;
- (void)insertTOC:(id)sender;
- (void)insertTable:(id)sender;
- (void)insertImage:(id)sender;
- (void)defineNamedStyle:(id)sender;
- (void)applyNamedStyle:(id)sender;
- (void)toggleTracking:(id)sender;
- (void)reviewChanges:(id)sender;
- (void)showOutline:(id)sender;
- (void)inspectAnnotations:(id)sender;
- (void)toggleSpelling:(id)sender;
- (void)writeRecovery;
@end
