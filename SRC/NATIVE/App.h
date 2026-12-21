#import "Bridge.h"
@class LWApplication;

@interface LWTextView : NSTextView
@end

@class LWRulerView;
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
@property NSView *privateIcon;
// Words the Lean spelling checker marked, as UTF-16 ranges in the text view.
@property NSArray<NSValue *> *spellingRanges;
@property BOOL applying;
@property BOOL updatingControls;
@property NSInteger showingState;
@property BOOL smokeMode;
@property BOOL importedInterchange;
// Fingerprint of this document's file as LeanWrite last read or wrote it.
// Save compares it with the file on disk, to notice another program's changes.
@property NSString *diskStamp;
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
@property NSButton *wholeWords;
@property NSButton *wildcards;
@property NSTextField *findStatus;
// View state. None of it is stored in the document or on disk.
@property NSScrollView *scrollView;
@property NSView *toolbarView;
@property LWRulerView *rulerView;
@property CGFloat floatWidth;
@property BOOL placingFloats;
@property NSLayoutConstraint *scrollTopWithTools;
@property NSLayoutConstraint *scrollTopBare;
@property NSLayoutConstraint *scrollBottomWithStatus;
@property NSLayoutConstraint *scrollBottomBare;
// Which count the status bar leads with: 0 words, 1 characters, 2 paragraphs, 3 pages.
@property NSInteger countKind;
@property NSUInteger pageCount;
@property NSTimer *pageTimer;
@property (weak) NSSavePanel *savePanel;
@property NSPopUpButton *styleChooser;
@property NSTextField *commentThreadLabel;
@property NSInteger commentChoice;
- (instancetype)initWithApplication:(LWApplication *)application error:(NSError **)error;
- (void)show;
- (void)showError:(NSError *)error;
- (BOOL)command:(NSDictionary *)command render:(BOOL)render;
- (void)applyState;
- (void)syncSelection;
- (BOOL)openURL:(NSURL *)url error:(NSError **)error;
- (BOOL)saveURL:(NSURL *)url error:(NSError **)error;
- (NSInteger)confirmForeignOverwrite:(NSURL *)url;
// The file changed on disk since LeanWrite read or wrote it. 2: choose a new name; 1: overwrite; 0: cancel.
- (NSInteger)confirmChangedOnDisk:(NSURL *)url;
// Tell the user what an opened Word or OpenDocument file contains that was not brought in.
- (void)showImportNotice:(NSString *)notice;
@property NSString *importNotice;
- (BOOL)insertImageData:(NSData *)data caption:(NSString *)caption width:(NSInteger)width;
- (NSDictionary *)markImportedHeadings:(NSArray *)headings in:(NSDictionary *)opened;
- (void)tableBackgroundMenu:(id)sender;
- (BOOL)confirmLossyExport:(NSURL *)url;
- (BOOL)canReplaceDocument;
- (BOOL)chooseSaveAs;
- (void)updateStatus;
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
- (void)strikethrough:(id)sender;
- (void)copySelection:(id)sender;
- (void)cutSelection:(id)sender;
- (void)pasteSelection:(id)sender;
- (void)pastePlain:(id)sender;
- (BOOL)pasteFromPasteboard:(NSPasteboard *)pasteboard plain:(BOOL)plain;
- (BOOL)privateMode;
- (void)preferencesChanged;
- (void)addSpellingSuggestionsAt:(NSUInteger)index toMenu:(NSMenu *)menu;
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
- (void)listDeeper:(id)sender;
- (void)listShallower:(id)sender;
- (void)alignLeft:(id)sender;
- (void)alignCenter:(id)sender;
- (void)alignRight:(id)sender;
- (void)alignJustified:(id)sender;
@end

// Interface.m: view options, counts, and commands that need no engine change.
@interface LWLayoutManager : LWListLayoutManager
@property BOOL showInvisibles;
@end
NSArray<NSArray<NSString *> *> *LWSaveFormats(void);
// The horizontal ruler: indent markers for the current paragraph and the
// document's tab stops. Every change goes to the Lean engine as a command.
@class LWController;
// An image that text flows round, shown beside the text. A click selects it.
@interface LWFloatView : NSImageView
@property (weak) LWController *controller;
@property NSUInteger anchor;
@end
@interface LWRulerView : NSView
@property (weak) LWController *controller;
@property NSString *dragKind;
@property NSUInteger dragIndex;
@property CGFloat dragPoints;
- (NSArray<NSNumber *> *)tabStops;
- (CGFloat)markerPoints:(NSString *)kind;
- (void)setIndent:(NSString *)kind points:(CGFloat)points;
- (void)addTabStopAt:(CGFloat)points;
- (void)moveTabStop:(NSUInteger)index to:(CGFloat)points;
- (void)removeTabStop:(NSUInteger)index;
@end
@interface LWController (Interface)
- (NSString *)countSummary;
- (void)schedulePageCount;
- (void)chooseCount:(id)sender;
- (void)showCountMenu:(id)sender;
- (void)zoomIn:(id)sender;
- (void)zoomOut:(id)sender;
- (void)zoomActual:(id)sender;
- (void)toggleInvisibles:(id)sender;
- (void)toggleToolbar:(id)sender;
- (void)toggleStatusBar:(id)sender;
- (void)increaseIndent:(id)sender;
- (void)decreaseIndent:(id)sender;
- (void)useSelectionForFind:(id)sender;
- (void)revertDocument:(id)sender;
- (void)duplicateDocument:(id)sender;
- (void)saveFormatChanged:(NSPopUpButton *)sender;
- (NSView *)saveFormatAccessoryFor:(NSSavePanel *)panel;
- (void)addContextItemsToMenu:(NSMenu *)menu;
- (void)copyStyle:(id)sender;
- (void)pasteStyle:(id)sender;
- (void)paragraphStyle:(id)sender;
- (NSString *)currentParagraphStyle;
- (void)showComments:(id)sender;
- (void)toggleRuler:(id)sender;
- (void)placeFloats;
- (NSDictionary *)currentTable;
- (BOOL)table:(NSString *)action settings:(NSDictionary *)settings;
- (void)tableRowAbove:(id)sender;
- (void)tableRowBelow:(id)sender;
- (void)tableColumnLeft:(id)sender;
- (void)tableColumnRight:(id)sender;
- (void)tableDeleteRow:(id)sender;
- (void)tableDeleteColumn:(id)sender;
- (void)tableDelete:(id)sender;
- (void)tableMerge:(id)sender;
- (void)tableSplit:(id)sender;
- (void)tableHeaderRows:(id)sender;
- (void)tableColumnWidths:(id)sender;
- (void)tableBorder:(id)sender;
- (void)tableBackground:(id)sender;
- (NSDictionary *)selectedImage;
// Select the contents of the next (1) or previous (-1) cell of the table the cursor is in.
- (BOOL)moveToTableCell:(NSInteger)direction;
- (void)imageSettings:(id)sender;
- (void)rotateImageRight:(id)sender;
- (void)rotateImageLeft:(id)sender;
- (void)setImage:(NSDictionary *)image options:(NSArray<NSNumber *> *)options;
- (NSArray<NSNumber *> *)imageOptions:(NSDictionary *)image;
- (void)superscript:(id)sender;
- (void)subscript:(id)sender;
- (void)highlight:(NSMenuItem *)sender;
- (void)biggerText:(id)sender;
- (void)smallerText:(id)sender;
- (void)clearFormatting:(id)sender;
- (NSArray<NSDictionary *> *)commentThreads;
- (NSString *)commentThreadText:(NSInteger)identifier;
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
// When a file was last refused, so that the refusal is not followed by an empty new window.
@property NSDate *lastFailedOpen;
@property BOOL smokeMode;
@property NSString *smokeDirectory;
// User preferences, as last reported by a Lean engine. Every engine holds its
// own copy in its state; settingsCore is an engine with no document, used
// only for preferences and to produce the settings file.
@property NSDictionary *preferences;
@property LWCore *settingsCore;
// The settings file. Its bytes are produced by Lean from the preferences alone.
@property NSURL *settingsURL;
- (BOOL)privateMode;
- (BOOL)setPreference:(NSString *)name enabled:(BOOL)enabled;
- (void)loadSettings;
@property NSButton *spellingBox;
// Private mode clipboard: {rtf, text}, never given to the system pasteboard.
@property NSDictionary *internalClipboard;
@property NSInteger internalClipboardChange;
@property NSPanel *preferencesPanel;
@property NSButton *privateModeBox;
@property NSButton *recoveryBox;
@property (nonatomic) BOOL recoveryEnabled;
- (void)setPrivateModeEnabled:(BOOL)enabled;
- (BOOL)applyPreferences:(NSDictionary *)patch save:(BOOL)save;
- (void)openURL:(NSURL *)url;
// Open Recent. The list is part of the preferences held by the Lean engine,
// which keeps it empty while Private mode is on.
@property NSMenu *recentMenu;
// Copy Style keeps formatting only, never text, and only in memory.
@property NSDictionary *copiedStyle;
- (void)noteRecentURL:(NSURL *)url;
// Fields of the Preferences panel for new documents.
@property NSArray<NSTextField *> *defaultFields;
@property NSPopUpButton *defaultPaper;
- (void)showPreferences:(id)sender;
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
- (NSString *)revisionSummary:(NSDictionary *)revision;
- (void)reviewerName:(id)sender;
- (NSData *)pdfData;
- (NSArray<NSNumber *> *)pageStarts;
- (BOOL)bringFieldsUpToDate:(BOOL)reportErrors;
- (void)insertPageNumber:(id)sender;
- (void)insertPageCount:(id)sender;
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
- (NSArray<NSString *> *)ask:(NSString *)title labels:(NSArray<NSString *> *)labels values:(NSArray<NSString *> *)values;
- (void)defineNamedStyle:(id)sender;
- (void)applyNamedStyle:(id)sender;
- (void)toggleTracking:(id)sender;
- (void)reviewChanges:(id)sender;
- (void)acceptAllChanges:(id)sender;
- (void)rejectAllChanges:(id)sender;
- (void)showOutline:(id)sender;
- (void)inspectAnnotations:(id)sender;
- (void)toggleSpelling:(id)sender;
- (void)writeRecovery;
@end
