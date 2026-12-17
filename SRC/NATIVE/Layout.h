#import "Bridge.h"
NSData *LWCreatePDF(NSDictionary *state, NSError **error);
// The same, also listing for each page the position (counted in characters, as
// the Lean engine counts) of the first character on it.
NSData *LWCreatePDFPages(NSDictionary *state, NSMutableArray<NSNumber *> *starts, NSError **error);
BOOL LWWriteNative(NSURL *url, NSDictionary *file, NSError **error);
NSDictionary *LWReadNative(NSURL *url, NSError **error);
BOOL LWBackupFile(NSURL *url, NSError **error);
NSArray<NSURL *> *LWRecoveryFiles(NSURL *applicationSupport);
