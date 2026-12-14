#import "Bridge.h"
BOOL LWWriteODT(NSURL *url, NSString *content, NSError **error);
NSDictionary *LWReadODT(NSURL *url, NSError **error);
BOOL LWIsNativeExtension(NSString *extension);
BOOL LWIsOfficeExtension(NSString *extension);
NSDictionary *LWReadOffice(NSURL *url, NSError **error);
NSDictionary *LWReadForeignRTF(NSURL *url, NSError **error);
BOOL LWWriteOffice(NSURL *url, NSDictionary *state, NSError **error);
BOOL LWIsUnchangedOwnFile(NSURL *url);
void LWMarkOwnFile(NSURL *url);
NSString *LWFileDigest(NSURL *url);
BOOL LWSafeOfficeArchive(NSData *data, NSError **error);
