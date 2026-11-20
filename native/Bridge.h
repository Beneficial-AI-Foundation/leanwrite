#import <Cocoa/Cocoa.h>

// The bridge transports commands. Lean owns every editable document snapshot.
@interface LWCore : NSObject
- (instancetype)initWithExecutable:(NSString *)path error:(NSError **)error;
- (NSDictionary *)send:(NSDictionary *)command error:(NSError **)error;
@end

NSUInteger LWScalarIndex(NSString *text, NSUInteger utf16);
NSUInteger LWUTF16Index(NSString *text, NSUInteger scalar);
NSDictionary *LWAttributes(NSDictionary *style);
NSDictionary *LWFontCatalog(void);
NSAttributedString *LWAttributedDocument(NSDictionary *state);
BOOL LWReadRTF(NSURL *url, NSString **result, NSError **error);
BOOL LWWriteRTF(NSURL *url, NSString *rtf, NSError **error);
NSError *LWError(NSString *message);
BOOL LWCopySelection(LWCore *core, NSPasteboard *pasteboard, NSError **error);
NSDictionary *LWPasteCommand(NSPasteboard *pasteboard, BOOL plain, NSUInteger first, NSUInteger last, NSError **error);
