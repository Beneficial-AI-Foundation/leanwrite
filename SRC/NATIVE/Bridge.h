#import <Cocoa/Cocoa.h>

// The bridge transports commands. Lean owns every editable document snapshot.
@interface LWCore : NSObject
- (instancetype)initWithExecutable:(NSString *)path error:(NSError **)error;
- (NSDictionary *)send:(NSDictionary *)command error:(NSError **)error;
@property BOOL spellingWordsSent;
- (NSDictionary *)loadSpellingWords;
@end

// Run a file panel. The folder last used is remembered in memory for this
// session only, because LeanWrite erases what AppKit stores about it on disk.
NSModalResponse LWRunPanel(NSSavePanel *panel);
// Open and Save panels start in the folder of the file last opened or saved.
void LWNotePanelFolder(NSURL *file);
// Erase everything stored under LeanWrite's name in the system settings store.
// LeanWrite keeps its own settings in a file whose contents come from Lean.
void LWClearSystemSettings(void);
NSUInteger LWScalarIndex(NSString *text, NSUInteger utf16);
NSUInteger LWUTF16Index(NSString *text, NSUInteger scalar);
NSDictionary *LWAttributes(NSDictionary *style);
NSDictionary *LWFontCatalog(void);
NSAttributedString *LWAttributedDocument(NSDictionary *state);
// On each paragraph of a table: a dictionary with the table's "id", the
// paragraph's "row" and "column", and the table's number of "header" rows.
extern NSString *const LWTableRowAttributeName;
// On the first character of a list item: a dictionary with the bullet or
// number to draw in front of the paragraph ("text") and its position ("at").
extern NSString *const LWListMarkerAttributeName;
// Text removed by a tracked deletion is not in the document, so it is not in
// the text on screen either. It is drawn struck through, in red, in a gap
// opened at the place it was removed from. The attribute sits on the
// character beside that place: {"text": what to draw, "width": the gap,
// "before": YES if it is drawn in front of the character, else after it}.
extern NSString *const LWDeletedTextAttributeName;
// Open those gaps in a document made by LWAttributedDocument, for the screen
// and for print. Files written for other programs do not get them.
void LWShowTrackedDeletions(NSMutableAttributedString *text, NSDictionary *state);
// What is drawn for the tracked deletions at the engine position `at`, or nil.
NSString *LWDeletedTextShownAt(NSAttributedString *text, NSUInteger utf16);
// A layout manager that draws those bullets and numbers. They are not part
// of the text. `trailingMarker` is for a last, empty paragraph, which has no
// character to carry one.
@interface LWListLayoutManager : NSLayoutManager
@property NSString *trailingMarker;
@property NSDictionary *trailingAttributes;
@end
// The document with bullets and numbers written into the text, for formats
// and apps that do not know LeanWrite's lists.
NSAttributedString *LWAttributedDocumentWithMarkers(NSDictionary *state);
// A placed image after its crop and rotation, at its display size. `wrap`
// receives 0 (in the line), 1 (at the left) or 2 (at the right).
NSImage *LWPlacedImage(NSDictionary *annotation, NSInteger *wrap);
// The invisible anchor of an image that text flows round.
@interface LWFloatCell : NSTextAttachmentCell
@property NSImage *floatImage;
@property NSInteger side;
@end
// Make room in `container` for the images that text flows round, and say
// where each goes: dictionaries with "image", "rect" and "index".
NSArray<NSDictionary *> *LWPlaceFloats(NSLayoutManager *layout, NSTextContainer *container);
BOOL LWReadRTF(NSURL *url, NSString **result, NSError **error);
BOOL LWWriteRTF(NSURL *url, NSString *rtf, NSError **error);
NSError *LWError(NSString *message);
extern NSString *const LWStructurePasteboardType;
extern NSString *const LWFullFontAttributeName;
NSArray<NSString *> *LWHighlightNames(void);
NSColor *LWHighlightColor(NSInteger index);
NSInteger LWNearestHighlight(NSColor *color);
BOOL LWCopySelection(LWCore *core, NSPasteboard *pasteboard, NSError **error);
// Private mode: the selection as {rtf, text}, to be kept inside the application.
NSDictionary *LWCopySelectionInternal(LWCore *core, NSError **error);
NSDictionary *LWPasteInternalCommand(NSDictionary *buffer, BOOL plain, NSUInteger first, NSUInteger last);
NSDictionary *LWPasteCommand(NSPasteboard *pasteboard, BOOL plain, NSUInteger first, NSUInteger last, NSError **error);
