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
// The files of an Office ZIP package by name, checked as LWSafeOfficeArchive checks them.
NSDictionary<NSString *, NSData *> *LWOfficeFiles(NSData *data, NSError **error);
// A fingerprint (SHA-256) of the whole file as it is on disk now; nil if it cannot be read.
NSString *LWDiskStamp(NSURL *url);
// What a Word or OpenDocument file contains that LeanWrite does not bring in
// when it opens it, in words for the user; empty when nothing is left out.
NSArray<NSString *> *LWImportLosses(NSURL *url);
NSData *LWPasteboardPicture(NSPasteboard *pasteboard);
// "The user chose Cancel": reported to callers, never shown as an error.
NSError *LWCancelError(NSString *message);
BOOL LWIsCancel(NSError *error);
