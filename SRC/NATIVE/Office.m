#import "Interchange.h"
#import "Layout.h"
#import <CommonCrypto/CommonDigest.h>
#include <sys/xattr.h>
#include <signal.h>

BOOL LWIsNativeExtension(NSString *ext) { return [@[@"leanwrite",@"leanword",@"lword"] containsObject:ext.lowercaseString]; }
BOOL LWIsOfficeExtension(NSString *ext) { return [@[@"docx",@"odt",@"pages",@"txt",@"html",@"htm"] containsObject:ext.lowercaseString]; }
static NSString *documentType(NSString *ext) {
    if([ext isEqual:@"docx"])return NSOfficeOpenXMLTextDocumentType;
    if([ext isEqual:@"odt"])return NSOpenDocumentTextDocumentType;
    if([ext isEqual:@"txt"])return NSPlainTextDocumentType;
    if([@[@"html",@"htm"] containsObject:ext])return NSHTMLTextDocumentType;
    return nil;
}
static NSData *readBounded(NSURL *url,NSError **error) {
    NSNumber *regular=nil; if(![url getResourceValue:&regular forKey:NSURLIsRegularFileKey error:error] || !regular.boolValue){if(error && !*error)*error=LWError(@"Expected a single document file. For a Pages package, first choose File > Advanced > Change File Type > Single File in Pages.");return nil;}
    NSFileHandle *f=[NSFileHandle fileHandleForReadingFromURL:url error:error];if(!f)return nil;
    NSData *data=[f readDataUpToLength:10000001 error:error];[f closeAndReturnError:NULL];
    if(data.length>10000000){if(error)*error=LWError(@"Interchange documents are limited to 10 MB.");return nil;}return data;
}
// Fingerprints are conservative provenance, not a security/authentication scheme.
// An external edit invalidates our tag. Missing tags always cause a warning.
NSString *LWFileDigest(NSURL *url) {
    NSData *data=readBounded(url,NULL); if(!data)return nil;
    unsigned char digest[CC_SHA256_DIGEST_LENGTH]; CC_SHA256(data.bytes,(CC_LONG)data.length,digest);
    NSMutableString *hex=[NSMutableString string];for(NSUInteger i=0;i<sizeof(digest);i++)[hex appendFormat:@"%02x",digest[i]];return hex;
}
BOOL LWIsUnchangedOwnFile(NSURL *url) {
    char value[65]={0};ssize_t n=getxattr(url.fileSystemRepresentation,"com.leanwrite.saved-sha256",value,64,0,0);
    NSString *digest=LWFileDigest(url);return n==64 && digest && [digest isEqual:[[NSString alloc]initWithBytes:value length:64 encoding:NSASCIIStringEncoding]];
}
void LWMarkOwnFile(NSURL *url) {
    NSString *digest=LWFileDigest(url);if(digest)setxattr(url.fileSystemRepresentation,"com.leanwrite.saved-sha256",digest.UTF8String,64,0,0);
}
static NSURL *workDirectory(NSError **error) {
    NSURL *dir=[NSURL fileURLWithPath:[NSTemporaryDirectory() stringByAppendingPathComponent:[@"LeanWrite-" stringByAppendingString:NSUUID.UUID.UUIDString]] isDirectory:YES];
    return [NSFileManager.defaultManager createDirectoryAtURL:dir withIntermediateDirectories:YES attributes:nil error:error]?dir:nil;
}
// All Pages automation targets a private working copy, never the original file
// or an existing Pages window. Apple controls the actual proprietary encoder.
// The conversion can take a while: Pages may have to start, and the first time
// macOS asks whether LeanWrite may control Pages. While it runs, the window
// stays responsive and a small panel offers Cancel; nothing waits frozen.
static NSString *pagesScript(void) {
    NSString *script=[[NSBundle mainBundle] pathForResource:@"PagesConvert" ofType:@"applescript"];
    if(!script)script=[NSFileManager.defaultManager.currentDirectoryPath stringByAppendingPathComponent:@"SRC/NATIVE/PagesConvert.applescript"];
    return [NSFileManager.defaultManager fileExistsAtPath:script]?script:nil;
}
static BOOL pagesConvert(NSURL *source,NSURL *destination,BOOL importing,NSError **error) {
    NSString *script=pagesScript();
    if(!script){if(error)*error=LWError(@"The local Pages converter is missing. Rebuild LeanWrite.");return NO;}
    if(![NSFileManager.defaultManager fileExistsAtPath:@"/Applications/Pages.app"]){if(error)*error=LWError(@"Pages files need the Apple Pages app, which is not installed in the Applications folder. The original file was not changed.");return NO;}
    NSTask *task=[NSTask new];task.executableURL=[NSURL fileURLWithPath:@"/usr/bin/osascript"];
    task.arguments=@[script,importing?@"import":@"export",source.path,destination.path];
    NSPipe *errors=[NSPipe pipe];task.standardError=errors;task.standardOutput=[NSFileHandle fileHandleWithNullDevice];
    if(![task launchAndReturnError:error])return NO;
    NSDate *deadline=[NSDate dateWithTimeIntervalSinceNow:120];
    BOOL cancelled=NO;
    NSPanel *panel=nil;NSModalSession session=NULL;
    if(NSApp.running && NSThread.isMainThread && !getenv("LEANWRITE_NO_PROGRESS")){
        panel=[[NSPanel alloc]initWithContentRect:NSMakeRect(0,0,420,110) styleMask:NSWindowStyleMaskTitled backing:NSBackingStoreBuffered defer:NO];
        panel.title=@"Pages";panel.releasedWhenClosed=NO;
        NSTextField *label=[NSTextField wrappingLabelWithString:importing?@"Opening the Pages file with Apple Pages…":@"Saving as a Pages file with Apple Pages…\nIf macOS asks whether LeanWrite may control Pages, choose OK."];
        label.frame=NSMakeRect(20,50,380,44);[panel.contentView addSubview:label];
        NSProgressIndicator *bar=[[NSProgressIndicator alloc]initWithFrame:NSMakeRect(20,22,270,16)];bar.indeterminate=YES;bar.style=NSProgressIndicatorStyleBar;[bar startAnimation:nil];[panel.contentView addSubview:bar];
        NSButton *cancel=[NSButton buttonWithTitle:@"Cancel" target:NSApp action:@selector(abortModal)];cancel.frame=NSMakeRect(305,12,100,32);[panel.contentView addSubview:cancel];
        [panel center];session=[NSApp beginModalSessionForWindow:panel];
    }
    while(task.running && deadline.timeIntervalSinceNow>0 && !cancelled){
        if(session){if([NSApp runModalSession:session]!=NSModalResponseContinue)cancelled=YES;}
        [NSThread sleepForTimeInterval:0.02];
    }
    if(session){[NSApp endModalSession:session];[panel orderOut:nil];}
    if(task.running){
        [task terminate];[NSThread sleepForTimeInterval:0.2];if(task.running)kill(task.processIdentifier,SIGKILL);[task waitUntilExit];
        // Close the working copy Pages may still have open, and wait for that
        // (briefly) before the caller deletes the working folder: a document whose
        // file vanishes makes Pages show an alert that blocks later conversions.
        NSTask *cleanup=[NSTask new];cleanup.executableURL=task.executableURL;
        cleanup.arguments=@[script,@"cleanup",source.path,destination.path,source.lastPathComponent.stringByDeletingPathExtension];
        cleanup.standardError=[NSFileHandle fileHandleWithNullDevice];cleanup.standardOutput=[NSFileHandle fileHandleWithNullDevice];
        if([cleanup launchAndReturnError:NULL]){NSDate *limit=[NSDate dateWithTimeIntervalSinceNow:12];while(cleanup.running && limit.timeIntervalSinceNow>0)[NSThread sleepForTimeInterval:0.05];}
        // Pages sometimes writes the file but never answers. A finished file is a
        // finished conversion, so do not report a failure the user can see is false.
        NSNumber *written=nil;
        if(!cancelled && [destination getResourceValue:&written forKey:NSURLFileSizeKey error:NULL] && written.unsignedLongLongValue>0)return YES;
        if(error)*error=LWError(cancelled?@"Pages conversion was cancelled. The original file was not changed.":@"Pages did not finish within two minutes. If macOS asked whether LeanWrite may control Pages, choose OK (System Settings > Privacy & Security > Automation), then try again. The original file was not changed.");
        return NO;
    }
    NSData *message=[errors.fileHandleForReading readDataToEndOfFile];
    if(task.terminationStatus!=0 || ![NSFileManager.defaultManager fileExistsAtPath:destination.path]){
        NSString *details=[[NSString alloc]initWithData:message encoding:NSUTF8StringEncoding]?:@"";
        if(error)*error=LWError([@"Pages conversion needs Apple Pages and macOS Automation permission for LeanWrite to control Pages. The original file was not overwritten. " stringByAppendingString:details]);return NO;
    }return YES;
}
static NSDictionary *importAttributed(NSAttributedString *text,NSError **error) {
    if(text.length>200000){if(error)*error=LWError(@"Imported text exceeds the character limit.");return nil;}
    NSMutableArray *runs=[NSMutableArray array];
    [text enumerateAttributesInRange:NSMakeRange(0,text.length) options:0 usingBlock:^(NSDictionary *attrs,NSRange range,BOOL *stop){
        NSFont *font=attrs[NSFontAttributeName]?:[NSFont fontWithName:@"Helvetica" size:12];
        NSFontTraitMask traits=[[NSFontManager sharedFontManager] traitsOfFont:font];
        NSParagraphStyle *p=attrs[NSParagraphStyleAttributeName]?:NSParagraphStyle.defaultParagraphStyle;
        NSColor *color=[attrs[NSForegroundColorAttributeName] colorUsingColorSpace:NSColorSpace.sRGBColorSpace];
        NSString *rgb=color?[NSString stringWithFormat:@"#%02x%02x%02x",(int)lround(color.redComponent*255),(int)lround(color.greenComponent*255),(int)lround(color.blueComponent*255)]:@"auto";
        NSString *alignment=p.alignment==NSTextAlignmentCenter?@"center":p.alignment==NSTextAlignmentRight?@"right":p.alignment==NSTextAlignmentJustified?@"justify":@"left";
        CGFloat indent=MAX(0,MIN(720,p.headIndent)),first=MAX(0,MIN(720,p.firstLineHeadIndent));
        NSDictionary *style=@{@"font":font.familyName?:@"Helvetica",@"size":@(MAX(2,MIN(400,lround(font.pointSize*2)))),@"bold":@((BOOL)((traits&NSBoldFontMask)!=0)),@"italic":@((BOOL)((traits&NSItalicFontMask)!=0)),@"underline":@((BOOL)([attrs[NSUnderlineStyleAttributeName] integerValue]!=0)),@"strike":@((BOOL)([attrs[NSStrikethroughStyleAttributeName] integerValue]!=0)),@"position":@([attrs[NSSuperscriptAttributeName] integerValue]>0?1:[attrs[NSSuperscriptAttributeName] integerValue]<0?2:0),@"highlight":@(LWNearestHighlight(attrs[NSBackgroundColorAttributeName])),@"color":rgb,@"alignment":alignment,@"indent":@(lround(indent*20)),@"firstIndent":@(lround((first-indent)*20)),@"rightIndent":@(lround(MAX(0,MIN(720,-p.tailIndent))*20)),@"spaceBefore":@(lround(MAX(0,MIN(720,p.paragraphSpacingBefore))*20)),@"spaceAfter":@(lround(MAX(0,MIN(720,p.paragraphSpacing))*20))};
        NSString *value=[[text.string substringWithRange:range] stringByReplacingOccurrencesOfString:@"\uFFFC" withString:@"[Image]"];
        [runs addObject:@{@"text":value,@"style":style}];
    }];return @{@"op":@"openInterchange",@"runs":runs};
}
NSDictionary *LWReadOffice(NSURL *url,NSError **error) {
    @try {
        NSString *ext=url.pathExtension.lowercaseString;
        if([ext isEqual:@"pages"]){
            NSURL *dir=workDirectory(error);if(!dir)return nil;
            NSURL *copy=[dir URLByAppendingPathComponent:[dir.lastPathComponent stringByAppendingPathExtension:@"pages"]],*converted=[dir URLByAppendingPathComponent:@"Converted.docx"];
            NSDictionary *result=nil;
            NSData *original=readBounded(url,error);
            if(original && [original writeToURL:copy options:NSDataWritingAtomic error:error] && pagesConvert(copy,converted,YES,error))result=LWReadOffice(converted,error);
            [NSFileManager.defaultManager removeItemAtURL:dir error:NULL];return result;
        }
        NSData *data=readBounded(url,error);if(!data)return nil;
        if([ext isEqual:@"txt"]){
            NSString *value=[[NSString alloc]initWithData:data encoding:NSUTF8StringEncoding];
            if(!value){if(error)*error=LWError(@"Text files must use UTF-8 encoding.");return nil;}
            return @{@"op":@"openInterchange",@"runs":@[@{@"text":value,@"style":@{}}]};
        }
        if(![@[@"docx",@"odt"] containsObject:ext]){if(error)*error=LWError(@"Open DOCX, Pages, ODT, RTF, UTF-8 TXT, or a native LeanWrite file. HTML is an export format.");return nil;}
        if(!LWSafeOfficeArchive(data,error))return nil;
        NSAttributedString *text=[[NSAttributedString alloc]initWithData:data options:@{NSDocumentTypeDocumentAttribute:documentType(ext)} documentAttributes:NULL error:error];
        return text?importAttributed(text,error):nil;
    } @catch(NSException *ex){if(error)*error=LWError([@"Document conversion failed: " stringByAppendingString:ex.reason?:@"unknown error"]);return nil;}
}
// RTF written by other programs (LibreOffice, TextEdit, Word) uses control
// words the engine's strict RTF reader refuses. Such a file is read with the
// macOS converter instead, exactly as a DOCX file is, and opens as an import.
NSDictionary *LWReadForeignRTF(NSURL *url,NSError **error) {
    @try {
        NSData *data=readBounded(url,error);if(!data)return nil;
        NSAttributedString *text=[[NSAttributedString alloc]initWithData:data options:@{NSDocumentTypeDocumentAttribute:NSRTFTextDocumentType} documentAttributes:NULL error:error];
        return text?importAttributed(text,error):nil;
    } @catch(NSException *ex){if(error)*error=LWError([@"Document conversion failed: " stringByAppendingString:ex.reason?:@"unknown error"]);return nil;}
}
BOOL LWWriteOffice(NSURL *url,NSDictionary *state,NSError **error) {
    @try {
        NSString *ext=url.pathExtension.lowercaseString;
        NSString *observed=LWFileDigest(url);
        BOOL existed=[NSFileManager.defaultManager fileExistsAtPath:url.path];
        // Other apps do not know LeanWrite's lists, so bullets and numbers go out as text.
        NSAttributedString *text=LWAttributedDocumentWithMarkers(state);
        // Export readable notes instead of silently dropping note bodies.
        NSMutableAttributedString *content=[text mutableCopy];
        // Superscript and subscript go out at full size; the reader shrinks them.
        [text enumerateAttribute:LWFullFontAttributeName inRange:NSMakeRange(0,text.length) options:0 usingBlock:^(id full,NSRange range,BOOL *stop){
            if(full){[content addAttribute:NSFontAttributeName value:full range:range];[content removeAttribute:LWFullFontAttributeName range:range];}
        }];
        for(NSDictionary *mark in state[@"annotations"]){
            if([@[@"comment",@"footnote",@"endnote"] containsObject:mark[@"kind"]])
                [content appendAttributedString:[[NSAttributedString alloc]initWithString:[NSString stringWithFormat:@"\n[%@] %@\n",mark[@"kind"],mark[@"text"]?:@""] attributes:LWAttributes(@{})]];
        }
        NSString *type=[ext isEqual:@"pages"]?NSOfficeOpenXMLTextDocumentType:documentType(ext);
        if(!type){if(error)*error=LWError(@"Unsupported save format.");return NO;}
        NSData *data;
        if([ext isEqual:@"txt"])data=[content.string dataUsingEncoding:NSUTF8StringEncoding];
        else data=[content dataFromRange:NSMakeRange(0,content.length) documentAttributes:@{NSDocumentTypeDocumentAttribute:type,NSCharacterEncodingDocumentAttribute:@(NSUTF8StringEncoding)} error:error];
        if(!data)return NO;if(data.length>10000000){if(error)*error=LWError(@"Export exceeds 10 MB.");return NO;}
        if([ext isEqual:@"pages"]){
            NSURL *dir=workDirectory(error);if(!dir)return NO;
            NSURL *input=[dir URLByAppendingPathComponent:[dir.lastPathComponent stringByAppendingPathExtension:@"docx"]],*output=[dir URLByAppendingPathComponent:@"Output.pages"];
            BOOL ok=[data writeToURL:input options:NSDataWritingAtomic error:error] && pagesConvert(input,output,NO,error);
            if(ok){data=readBounded(output,error);ok=data!=nil;}
            [NSFileManager.defaultManager removeItemAtURL:dir error:NULL];if(!ok)return NO;
        }
        NSString *current=LWFileDigest(url);
        if(existed!=[NSFileManager.defaultManager fileExistsAtPath:url.path] || ((observed || current) && ![observed isEqual:current])){if(error)*error=LWError(@"The destination changed during conversion. Review it and save again.");return NO;}
        if(!LWBackupFile(url,error))return NO;
        if(![data writeToURL:url options:NSDataWritingAtomic error:error])return NO;
        LWMarkOwnFile(url);return YES;
    } @catch(NSException *ex){if(error)*error=LWError([@"Document export failed: " stringByAppendingString:ex.reason?:@"unknown error"]);return NO;}
}
