#import "Bridge.h"
NSData *LWCreatePDF(NSDictionary *state, NSError **error);
BOOL LWWriteNative(NSURL *url, NSDictionary *file, NSError **error);
NSDictionary *LWReadNative(NSURL *url, NSError **error);
BOOL LWBackupFile(NSURL *url, NSError **error);
NSArray<NSURL *> *LWRecoveryFiles(NSURL *applicationSupport);
