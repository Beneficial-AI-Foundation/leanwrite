#import "Interchange.h"
#import "Layout.h"
#import <CommonCrypto/CommonDigest.h>
#include <sys/xattr.h>
#include <signal.h>
#include <zlib.h>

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
NSString *LWDiskStamp(NSURL *url) {
    NSFileHandle *f=[NSFileHandle fileHandleForReadingFromURL:url error:NULL];if(!f)return nil;
    CC_SHA256_CTX context;CC_SHA256_Init(&context);
    for(;;){@autoreleasepool{
        NSData *part=[f readDataUpToLength:1<<20 error:NULL];
        if(!part){[f closeAndReturnError:NULL];return nil;}
        if(!part.length)break;
        CC_SHA256_Update(&context,part.bytes,(CC_LONG)part.length);
    }}
    [f closeAndReturnError:NULL];
    unsigned char digest[CC_SHA256_DIGEST_LENGTH];CC_SHA256_Final(digest,&context);
    NSMutableString *hex=[NSMutableString string];for(NSUInteger i=0;i<sizeof(digest);i++)[hex appendFormat:@"%02x",digest[i]];return hex;
}
NSError *LWCancelError(NSString *message) {
    return [NSError errorWithDomain:NSCocoaErrorDomain code:NSUserCancelledError userInfo:@{NSLocalizedDescriptionKey:message}];
}
BOOL LWIsCancel(NSError *error) { return [error.domain isEqual:NSCocoaErrorDomain] && error.code==NSUserCancelledError; }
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
    // Pages is confined by macOS to files it has been handed. A file that
    // does not exist yet cannot be handed over, so Pages would have to ask the
    // user for the folder. Create the result file, empty, first.
    if(![NSFileManager.defaultManager fileExistsAtPath:destination.path])[NSData.data writeToURL:destination atomically:NO];
    NSTask *task=[NSTask new];task.executableURL=[NSURL fileURLWithPath:@"/usr/bin/osascript"];
    task.arguments=@[script,importing?@"import":@"export",source.path,destination.path];
    NSPipe *errors=[NSPipe pipe];task.standardError=errors;task.standardOutput=[NSFileHandle fileHandleWithNullDevice];
    if(![task launchAndReturnError:error])return NO;
    // Without a window nobody can cancel, so two minutes is the limit. With the
    // progress window the user can cancel, and may first have to answer
    // questions from macOS, so the limit is ten minutes.
    BOOL watched=NSApp.running && NSThread.isMainThread && !getenv("LEANWRITE_NO_PROGRESS");
    NSDate *deadline=[NSDate dateWithTimeIntervalSinceNow:watched?600:120];
    BOOL cancelled=NO;
    NSPanel *panel=nil;NSModalSession session=NULL;
    if(watched){
        panel=[[NSPanel alloc]initWithContentRect:NSMakeRect(0,0,420,110) styleMask:NSWindowStyleMaskTitled backing:NSBackingStoreBuffered defer:NO];
        panel.title=@"Pages";panel.releasedWhenClosed=NO;
        NSTextField *label=[NSTextField wrappingLabelWithString:importing?@"Opening the Pages file with Apple Pages…":@"Saving as a Pages file with Apple Pages…\nIf macOS asks whether LeanWrite may control Pages, or whether Pages may use a folder, allow it."];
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
        if(error)*error=LWError(cancelled?@"Pages conversion was cancelled. The original file was not changed.":@"Pages did not finish in time. If macOS asked whether LeanWrite may control Pages, choose OK (System Settings > Privacy & Security > Automation), then try again. The original file was not changed.");
        return NO;
    }
    NSData *message=[errors.fileHandleForReading readDataToEndOfFile];
    NSNumber *produced=nil;[destination getResourceValue:&produced forKey:NSURLFileSizeKey error:NULL];
    NSNumber *isPackage=nil;[destination getResourceValue:&isPackage forKey:NSURLIsDirectoryKey error:NULL];
    if(task.terminationStatus!=0 || !(produced.unsignedLongLongValue>0 || isPackage.boolValue)){
        NSString *details=[[NSString alloc]initWithData:message encoding:NSUTF8StringEncoding]?:@"";
        if(error)*error=LWError([@"Pages conversion needs Apple Pages and macOS Automation permission for LeanWrite to control Pages. The original file was not overwritten. " stringByAppendingString:details]);return NO;
    }return YES;
}
// ---- Headings and lists of imported documents -------------------------------
// The macOS converter gives a Word heading the body font, and writes a list
// item's bullet or number into the text. The two steps below put that right:
// a heading becomes bold at a heading size, and a list item becomes one of
// LeanWrite's own list paragraphs (the engine reads the "list" entry of a run).
static NSString *const LWImportListAttribute=@"LWImportList";
static NSString *const LWImportHeadingAttribute=@"LWImportHeading";   // heading level of a paragraph, 1 to 6
static NSArray<NSValue *> *paragraphRanges(NSString *s) {
    NSMutableArray *ranges=[NSMutableArray array];
    for(NSUInteger at=0;at<s.length;){NSRange r=[s paragraphRangeForRange:NSMakeRange(at,0)];[ranges addObject:[NSValue valueWithRange:r]];at=NSMaxRange(r);}
    return ranges;
}
// Lists the converter recognised: take its marker out of the text and remember the kind.
static void adoptConverterLists(NSMutableAttributedString *text) {
    for(NSValue *value in paragraphRanges(text.string).reverseObjectEnumerator){
        NSRange r=value.rangeValue;if(!r.length)continue;
        NSParagraphStyle *p=[text attribute:NSParagraphStyleAttributeName atIndex:r.location effectiveRange:NULL];
        NSTextList *list=p.textLists.lastObject;if(!list)continue;
        NSString *format=list.markerFormat.lowercaseString?:@"";
        BOOL numbered=NO;for(NSString *word in @[@"decimal",@"alpha",@"roman",@"latin",@"greek",@"octal",@"hex"])if([format containsString:word])numbered=YES;
        // What the Word file itself says about the paragraph, if known, is more reliable.
        if(![text attribute:LWImportListAttribute atIndex:r.location effectiveRange:NULL])[text addAttribute:LWImportListAttribute value:numbered?@"number":@"bullet" range:r];
        // The marker is written as: tab, marker, tab.
        NSString *line=[text.string substringWithRange:r];
        if([line hasPrefix:@"\t"]){NSRange second=[line rangeOfString:@"\t" options:0 range:NSMakeRange(1,line.length-1)];
            if(second.location!=NSNotFound && second.location<=12)[text deleteCharactersInRange:NSMakeRange(r.location,second.location+1)];}
    }
}
static NSString *xmlValue(NSXMLNode *node,NSString *path) {
    NSArray *found=[node nodesForXPath:path error:NULL];return found.count?[found[0] stringValue]:nil;
}
// For each paragraph of a Word file, in order: its heading level (0 for none)
// and its list kind (@"" for none), read from the file's own description.
static NSArray<NSArray *> *wordParagraphs(NSData *data) {
    NSDictionary<NSString *,NSData *> *files=LWOfficeFiles(data,NULL);NSData *main=files[@"word/document.xml"];if(!main)return nil;
    NSXMLDocument *document=[[NSXMLDocument alloc]initWithData:main options:0 error:NULL];if(!document)return nil;
    NSMutableDictionary<NSString *,NSXMLNode *> *styles=[NSMutableDictionary dictionary];
    NSMutableDictionary<NSString *,NSString *> *formats=[NSMutableDictionary dictionary];   // "numId/level" -> number format
    if(files[@"word/styles.xml"]){NSXMLDocument *x=[[NSXMLDocument alloc]initWithData:files[@"word/styles.xml"] options:0 error:NULL];
        for(NSXMLNode *style in [x nodesForXPath:@"//*[local-name()='style']" error:NULL]){NSString *name=xmlValue(style,@"./@*[local-name()='styleId']");if(name)styles[name]=style;}}
    if(files[@"word/numbering.xml"]){NSXMLDocument *x=[[NSXMLDocument alloc]initWithData:files[@"word/numbering.xml"] options:0 error:NULL];
        NSMutableDictionary *abstract=[NSMutableDictionary dictionary];
        for(NSXMLNode *a in [x nodesForXPath:@"//*[local-name()='abstractNum']" error:NULL]){NSString *aid=xmlValue(a,@"./@*[local-name()='abstractNumId']");
            for(NSXMLNode *level in [a nodesForXPath:@"./*[local-name()='lvl']" error:NULL]){NSString *l=xmlValue(level,@"./@*[local-name()='ilvl']"),*f=xmlValue(level,@"./*[local-name()='numFmt']/@*[local-name()='val']");
                if(aid && l && f)abstract[[NSString stringWithFormat:@"%@/%@",aid,l]]=f;}}
        for(NSXMLNode *n in [x nodesForXPath:@"//*[local-name()='num']" error:NULL]){NSString *nid=xmlValue(n,@"./@*[local-name()='numId']"),*aid=xmlValue(n,@"./*[local-name()='abstractNumId']/@*[local-name()='val']");
            if(!nid || !aid)continue;
            for(NSString *key in abstract)if([key hasPrefix:[aid stringByAppendingString:@"/"]])formats[[NSString stringWithFormat:@"%@/%@",nid,[key substringFromIndex:aid.length+1]]]=abstract[key];}}
    NSString *(^kindOf)(NSXMLNode *)=^NSString *(NSXMLNode *properties){   // properties: a pPr element
        NSString *nid=xmlValue(properties,@"./*[local-name()='numPr']/*[local-name()='numId']/@*[local-name()='val']");
        if(!nid)return nil;
        if([nid isEqual:@"0"])return @"";
        NSString *level=xmlValue(properties,@"./*[local-name()='numPr']/*[local-name()='ilvl']/@*[local-name()='val']")?:@"0";
        NSString *format=formats[[NSString stringWithFormat:@"%@/%@",nid,level]];
        return (!format || [format isEqual:@"bullet"])?@"bullet":[format isEqual:@"none"]?@"":@"number";
    };
    NSMutableArray *result=[NSMutableArray array];
    for(NSXMLNode *paragraph in [document nodesForXPath:@"//*[local-name()='body']//*[local-name()='p']" error:NULL]){
        NSInteger heading=0;NSString *kind=nil;
        NSXMLNode *own=[[paragraph nodesForXPath:@"./*[local-name()='pPr']" error:NULL] firstObject];
        if(own)kind=kindOf(own);
        NSString *styleName=own?xmlValue(own,@"./*[local-name()='pStyle']/@*[local-name()='val']"):nil;
        for(NSUInteger depth=0;styleName && depth<10;depth++){
            NSXMLNode *style=styles[styleName];
            NSString *title=(xmlValue(style,@"./*[local-name()='name']/@*[local-name()='val']")?:styleName).lowercaseString;
            NSString *compact=[title stringByReplacingOccurrencesOfString:@" " withString:@""];
            if(!heading){
                if([compact hasPrefix:@"heading"] && compact.length==8)heading=[compact substringFromIndex:7].integerValue;
                else if([compact isEqual:@"title"])heading=1;
                if(heading<0 || heading>6)heading=0;
            }
            if(!kind){
                NSXMLNode *styled=[[style nodesForXPath:@"./*[local-name()='pPr']" error:NULL] firstObject];
                if(styled)kind=kindOf(styled);
                if(!kind && [compact hasPrefix:@"listbullet"])kind=@"bullet";
                if(!kind && [compact hasPrefix:@"listnumber"])kind=@"number";
            }
            styleName=style?xmlValue(style,@"./*[local-name()='basedOn']/@*[local-name()='val']"):nil;
        }
        [result addObject:@[@(heading),kind?:@""]];
    }
    return result;
}
// Apply what the Word file says about headings and lists, paragraph by
// paragraph. If the converter's paragraphs do not line up with the file's,
// nothing is applied: a wrong heading is worse than a plain one.
static void adoptWordStructure(NSMutableAttributedString *text,NSData *data) {
    NSArray<NSArray *> *described=wordParagraphs(data);NSArray<NSValue *> *ranges=paragraphRanges(text.string);
    if(!described || described.count!=ranges.count)return;
    static const CGFloat sizes[]={0,20,16,14,13,12,12};
    for(NSUInteger i=0;i<ranges.count;i++){
        NSRange r=ranges[i].rangeValue;if(!r.length)continue;
        NSInteger heading=[described[i][0] integerValue];NSString *kind=described[i][1];
        if(heading>0){
            [text addAttribute:LWImportHeadingAttribute value:@(heading) range:r];
            [text enumerateAttribute:NSFontAttributeName inRange:r options:0 usingBlock:^(NSFont *font,NSRange part,BOOL *stop){
                NSFont *base=font?:[NSFont fontWithName:@"Helvetica" size:12];
                NSFont *bold=[[NSFontManager sharedFontManager] convertFont:base toHaveTrait:NSBoldFontMask];
                [text addAttribute:NSFontAttributeName value:[[NSFontManager sharedFontManager] convertFont:bold toSize:MAX(base.pointSize,sizes[heading])] range:part];
            }];
        }
        if(kind.length && ![text attribute:LWImportListAttribute atIndex:r.location effectiveRange:NULL])[text addAttribute:LWImportListAttribute value:kind range:r];
    }
}
static NSDictionary *importAttributed(NSAttributedString *text,NSError **error) {
    if(text.length>200000){if(error)*error=LWError(@"Imported text exceeds the character limit.");return nil;}
    NSMutableArray *runs=[NSMutableArray array];
    // Headings of the imported file: where each starts and ends (in characters) and its level.
    NSMutableArray *headings=[NSMutableArray array];
    [text enumerateAttribute:LWImportHeadingAttribute inRange:NSMakeRange(0,text.length) options:0 usingBlock:^(NSNumber *level,NSRange range,BOOL *stop){
        if(!level)return;
        NSString *before=[text.string substringToIndex:range.location],*body=[text.string substringWithRange:range];
        if([before containsString:@"\r"] || [body containsString:@"\r"])return;   // positions would not be the engine's
        while([body hasSuffix:@"\n"])body=[body substringToIndex:body.length-1];
        // A picture becomes the seven characters "[Image]" below.
        NSUInteger first=LWScalarIndex(text.string,range.location)+6*([before componentsSeparatedByString:@"\uFFFC"].count-1);
        NSUInteger length=LWScalarIndex(body,body.length)+6*([body componentsSeparatedByString:@"\uFFFC"].count-1);
        if(length)[headings addObject:@[@(first),@(first+length),level]];
    }];
    [text enumerateAttributesInRange:NSMakeRange(0,text.length) options:0 usingBlock:^(NSDictionary *attrs,NSRange range,BOOL *stop){
        NSFont *font=attrs[NSFontAttributeName]?:[NSFont fontWithName:@"Helvetica" size:12];
        NSFontTraitMask traits=[[NSFontManager sharedFontManager] traitsOfFont:font];
        NSParagraphStyle *p=attrs[NSParagraphStyleAttributeName]?:NSParagraphStyle.defaultParagraphStyle;
        NSColor *color=[attrs[NSForegroundColorAttributeName] colorUsingColorSpace:NSColorSpace.sRGBColorSpace];
        NSString *rgb=color?[NSString stringWithFormat:@"#%02x%02x%02x",(int)lround(color.redComponent*255),(int)lround(color.greenComponent*255),(int)lround(color.blueComponent*255)]:@"auto";
        NSString *alignment=p.alignment==NSTextAlignmentCenter?@"center":p.alignment==NSTextAlignmentRight?@"right":p.alignment==NSTextAlignmentJustified?@"justify":@"left";
        CGFloat indent=MAX(0,MIN(720,p.headIndent)),first=MAX(0,MIN(720,p.firstLineHeadIndent));
        // Superscript and subscript: said outright, or as text moved off the baseline.
        double raised=[attrs[NSSuperscriptAttributeName] doubleValue];
        if(raised==0)raised=[attrs[NSBaselineOffsetAttributeName] doubleValue];
        NSDictionary *style=@{@"font":font.familyName?:@"Helvetica",@"size":@(MAX(2,MIN(400,lround(font.pointSize*2)))),@"bold":@((BOOL)((traits&NSBoldFontMask)!=0)),@"italic":@((BOOL)((traits&NSItalicFontMask)!=0)),@"underline":@((BOOL)([attrs[NSUnderlineStyleAttributeName] integerValue]!=0)),@"strike":@((BOOL)([attrs[NSStrikethroughStyleAttributeName] integerValue]!=0)),@"position":@(raised>0?1:raised<0?2:0),@"highlight":@(LWNearestHighlight(attrs[NSBackgroundColorAttributeName])),@"color":rgb,@"alignment":alignment,@"indent":@(lround(indent*20)),@"firstIndent":@(lround((first-indent)*20)),@"rightIndent":@(lround(MAX(0,MIN(720,-p.tailIndent))*20)),@"spaceBefore":@(lround(MAX(0,MIN(720,p.paragraphSpacingBefore))*20)),@"spaceAfter":@(lround(MAX(0,MIN(720,p.paragraphSpacing))*20))};
        NSString *value=[[text.string substringWithRange:range] stringByReplacingOccurrencesOfString:@"\uFFFC" withString:@"[Image]"];
        if(attrs[LWImportListAttribute]){NSMutableDictionary *listed=[style mutableCopy];listed[@"list"]=attrs[LWImportListAttribute];style=listed;}
        [runs addObject:@{@"text":value,@"style":style}];
    }];
    // "headings" is for the app, which marks them after the engine has read the text; the engine does not read it.
    return @{@"op":@"openInterchange",@"runs":runs,@"headings":headings};
}
// ---- OpenDocument fonts -------------------------------------------------------
// LibreOffice names a font on a run of text as fo:font-family="Menlo". The
// macOS converter reads only style:font-name with a matching font
// declaration, so such fonts were lost. Before converting, a copy of the file
// is made in which every such run also has the form the converter reads.
static void appendNumber(NSMutableData *out,uint32_t value,int bytes) {
    for(int i=0;i<bytes;i++){uint8_t b=(value>>(8*i))&0xff;[out appendBytes:&b length:1];}
}
// A ZIP package with the files stored as they are (not compressed), in the order given.
static NSData *zipStored(NSArray<NSString *> *names,NSDictionary<NSString *,NSData *> *files) {
    NSMutableData *out=[NSMutableData data],*directory=[NSMutableData data];
    for(NSString *name in names){
        NSData *body=files[name],*label=[name dataUsingEncoding:NSUTF8StringEncoding];
        uint32_t check=(uint32_t)crc32(0,body.bytes,(uInt)body.length),offset=(uint32_t)out.length,size=(uint32_t)body.length;
        appendNumber(out,0x04034b50,4);appendNumber(out,20,2);appendNumber(out,0x0800,2);appendNumber(out,0,2);appendNumber(out,0,2);appendNumber(out,0x21,2);
        appendNumber(out,check,4);appendNumber(out,size,4);appendNumber(out,size,4);appendNumber(out,(uint32_t)label.length,2);appendNumber(out,0,2);
        [out appendData:label];[out appendData:body];
        appendNumber(directory,0x02014b50,4);appendNumber(directory,20,2);appendNumber(directory,20,2);appendNumber(directory,0x0800,2);appendNumber(directory,0,2);appendNumber(directory,0,2);appendNumber(directory,0x21,2);
        appendNumber(directory,check,4);appendNumber(directory,size,4);appendNumber(directory,size,4);appendNumber(directory,(uint32_t)label.length,2);
        appendNumber(directory,0,2);appendNumber(directory,0,2);appendNumber(directory,0,2);appendNumber(directory,0,2);appendNumber(directory,0,4);appendNumber(directory,offset,4);
        [directory appendData:label];
    }
    uint32_t start=(uint32_t)out.length;[out appendData:directory];
    appendNumber(out,0x06054b50,4);appendNumber(out,0,2);appendNumber(out,0,2);appendNumber(out,(uint32_t)names.count,2);appendNumber(out,(uint32_t)names.count,2);
    appendNumber(out,(uint32_t)directory.length,4);appendNumber(out,start,4);appendNumber(out,0,2);
    return out;
}
static NSString *odtXmlWithNamedFonts(NSString *xml) {
    NSRegularExpression *properties=[NSRegularExpression regularExpressionWithPattern:@"<style:text-properties\\b[^>]*>" options:0 error:NULL];
    NSRegularExpression *family=[NSRegularExpression regularExpressionWithPattern:@"\\bfo:font-family=\"([^\"]*)\"" options:0 error:NULL];
    NSMutableString *result=[xml mutableCopy];NSMutableOrderedSet<NSString *> *fonts=[NSMutableOrderedSet orderedSet];
    for(NSTextCheckingResult *match in [properties matchesInString:xml options:0 range:NSMakeRange(0,xml.length)].reverseObjectEnumerator){
        NSString *tag=[xml substringWithRange:match.range];
        if([tag containsString:@"style:font-name="])continue;
        NSTextCheckingResult *named=[family firstMatchInString:tag options:0 range:NSMakeRange(0,tag.length)];if(!named)continue;
        NSString *font=[[[tag substringWithRange:[named rangeAtIndex:1]] stringByReplacingOccurrencesOfString:@"'" withString:@""] stringByReplacingOccurrencesOfString:@"&apos;" withString:@""];
        font=[font stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceCharacterSet];
        if(!font.length || [font rangeOfCharacterFromSet:[NSCharacterSet characterSetWithCharactersInString:@"<>&\","]].location!=NSNotFound)continue;
        [fonts addObject:font];
        [result insertString:[NSString stringWithFormat:@" style:font-name=\"%@\"",font] atIndex:match.range.location+@"<style:text-properties".length];
    }
    if(!fonts.count)return xml;
    NSMutableString *faces=[NSMutableString string];
    for(NSString *font in fonts)if(![result containsString:[NSString stringWithFormat:@"<style:font-face style:name=\"%@\"",font]])
        [faces appendFormat:@"<style:font-face style:name=\"%@\" svg:font-family=\"%@\" xmlns:svg=\"urn:oasis:names:tc:opendocument:xmlns:svg-compatible:1.0\"/>",font,font];
    NSRange open=[result rangeOfString:@"<office:font-face-decls>"],empty=[result rangeOfString:@"<office:font-face-decls/>"],styles=[result rangeOfString:@"<office:automatic-styles"];
    if(open.location!=NSNotFound)[result insertString:faces atIndex:NSMaxRange(open)];
    else if(empty.location!=NSNotFound)[result replaceCharactersInRange:empty withString:[NSString stringWithFormat:@"<office:font-face-decls>%@</office:font-face-decls>",faces]];
    else if(styles.location!=NSNotFound)[result insertString:[NSString stringWithFormat:@"<office:font-face-decls>%@</office:font-face-decls>",faces] atIndex:styles.location];
    else return xml;
    return result;
}
// The same OpenDocument file with its fonts named the way the converter reads
// them; the file itself when there is nothing to do or anything goes wrong.
static NSData *odtWithNamedFonts(NSData *data) {
    NSDictionary<NSString *,NSData *> *files=LWOfficeFiles(data,NULL);if(!files[@"content.xml"])return data;
    NSMutableDictionary<NSString *,NSData *> *changed=[files mutableCopy];BOOL any=NO;
    for(NSString *name in @[@"content.xml",@"styles.xml"]){
        NSString *xml=files[name]?[[NSString alloc]initWithData:files[name] encoding:NSUTF8StringEncoding]:nil;if(!xml)continue;
        NSString *fixed=odtXmlWithNamedFonts(xml);
        if(fixed!=xml){changed[name]=[fixed dataUsingEncoding:NSUTF8StringEncoding];any=YES;}
    }
    if(!any)return data;
    NSMutableArray<NSString *> *names=[[[changed allKeys] sortedArrayUsingSelector:@selector(compare:)] mutableCopy];
    if(changed[@"mimetype"]){[names removeObject:@"mimetype"];[names insertObject:@"mimetype" atIndex:0];}   // must come first
    NSData *package=zipStored(names,changed);
    return LWSafeOfficeArchive(package,NULL)?package:data;
}
NSArray<NSString *> *LWImportLosses(NSURL *url) {
    NSString *ext=url.pathExtension.lowercaseString;
    if(![@[@"docx",@"odt"] containsObject:ext])return @[];
    NSData *data=readBounded(url,NULL);NSDictionary<NSString *,NSData *> *files=data?LWOfficeFiles(data,NULL):nil;
    NSData *main=files[[ext isEqual:@"odt"]?@"content.xml":@"word/document.xml"];
    NSString *xml=main?[[NSString alloc]initWithData:main encoding:NSUTF8StringEncoding]:nil;if(!xml)return @[];
    BOOL (^has)(NSArray<NSString *> *)=^BOOL(NSArray<NSString *> *marks){for(NSString *mark in marks)if([xml containsString:mark])return YES;return NO;};
    NSMutableArray<NSString *> *losses=[NSMutableArray array];
    BOOL odt=[ext isEqual:@"odt"];
    if(has(odt?@[@"<table:table "]:@[@"<w:tbl>",@"<w:tbl "]))[losses addObject:@"tables (their cells arrive as plain lines)"];
    if(has(odt?@[@"<draw:image",@"<draw:frame"]:@[@"<w:drawing",@"<w:pict"]))[losses addObject:@"pictures and drawings"];
    if(has(odt?@[@"<office:annotation"]:@[@"<w:commentReference"]))[losses addObject:@"comments"];
    if(has(odt?@[@"<text:changed-region"]:@[@"<w:ins ",@"<w:del "]))[losses addObject:@"tracked changes (the text arrives as if all were accepted or as the converter leaves it)"];
    if(has(odt?@[@"<text:note "]:@[@"<w:footnoteReference",@"<w:endnoteReference"]))[losses addObject:@"footnotes and endnotes"];
    return losses;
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
        NSData *source=[ext isEqual:@"odt"]?odtWithNamedFonts(data):data;
        NSMutableAttributedString *text=[[NSMutableAttributedString alloc]initWithData:source options:@{NSDocumentTypeDocumentAttribute:documentType(ext)} documentAttributes:NULL error:error];
        if(!text)return nil;
        // Headings first: the Word file's paragraphs are matched by position, before any text is removed.
        if([ext isEqual:@"docx"])adoptWordStructure(text,data);
        adoptConverterLists(text);
        return importAttributed(text,error);
    } @catch(NSException *ex){if(error)*error=LWError([@"Document conversion failed: " stringByAppendingString:ex.reason?:@"unknown error"]);return nil;}
}
// RTF written by other programs (LibreOffice, TextEdit, Word) uses control
// words the engine's strict RTF reader refuses. Such a file is read with the
// macOS converter instead, exactly as a DOCX file is, and opens as an import.
NSDictionary *LWReadForeignRTF(NSURL *url,NSError **error) {
    @try {
        NSData *data=readBounded(url,error);if(!data)return nil;
        NSMutableAttributedString *text=[[NSMutableAttributedString alloc]initWithData:data options:@{NSDocumentTypeDocumentAttribute:NSRTFTextDocumentType} documentAttributes:NULL error:error];
        if(!text)return nil;
        adoptConverterLists(text);
        return importAttributed(text,error);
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
