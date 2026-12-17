#import "Layout.h"
#import "Interchange.h"
#import <PDFKit/PDFKit.h>
static NSUInteger count;
static void check(BOOL ok,NSString *message){if(!ok){fprintf(stderr,"FAIL: %s\n",message.UTF8String);exit(1);}printf("PASS: %s\n",message.UTF8String);count++;}
static NSDictionary *lwSend(LWCore *core,NSDictionary *j){NSError *e=nil;NSDictionary *r=[core send:j error:&e];if(!r){fprintf(stderr,"FAIL: %s\n",e.localizedDescription.UTF8String);exit(1);}return r;}
int main(int argc,const char *argv[]){@autoreleasepool{
    if(argc!=3)return 2;NSError *error=nil;
    LWCore *core=[[LWCore alloc] initWithExecutable:[NSString stringWithUTF8String:argv[1]] error:&error];check(core!=nil,@"extended core startup");
    NSURL *dir=[NSURL fileURLWithPath:[NSString stringWithUTF8String:argv[2]] isDirectory:YES];[[NSFileManager defaultManager] createDirectoryAtURL:dir withIntermediateDirectories:YES attributes:nil error:&error];
    NSDictionary *state=lwSend(core,@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"First page café 😀\fSecond page 世界"});
    state=lwSend(core,@{@"op":@"page",@"header":@"A running header",@"footer":@"A running footer"});
    NSData *data=LWCreatePDF(state,&error);if(!data)fprintf(stderr,"PDF error: %s\n",error.localizedDescription.UTF8String);
    check(data!=nil,@"headless PDF generation");PDFDocument *pdf=[[PDFDocument alloc] initWithData:data];check(pdf.pageCount==2,@"explicit page break produces two pages");
    check([[pdf pageAtIndex:0].string containsString:@"First page"] && [[pdf pageAtIndex:1].string containsString:@"Second page"],@"PDF retains content on correct pages");
    check([[pdf pageAtIndex:0].string containsString:@"A running header"] && [[pdf pageAtIndex:1].string containsString:@"A running footer"],@"repeating headers and footers");
    check(fabs([[pdf pageAtIndex:0] boundsForBox:kPDFDisplayBoxMediaBox].size.width-612)<0.1,@"PDF paper geometry");[data writeToURL:[dir URLByAppendingPathComponent:@"pages.pdf"] atomically:YES];
    NSDictionary *file=lwSend(core,@{@"op":@"exportNative"})[@"file"];NSURL *url=[dir URLByAppendingPathComponent:@"document.leanwrite"];
    check(LWWriteNative(url,file,&error),@"native file atomic save");check([LWReadNative(url,&error) isEqual:file],@"native file reload is exact");
    NSData *before=[NSData dataWithContentsOfURL:url];check(LWWriteNative(url,file,&error),@"overwrite creates backup");check([[NSData dataWithContentsOfURL:[url URLByAppendingPathExtension:@"bak"]] isEqual:before],@"backup preserves previous file bytes");
    error=nil;check(!LWWriteNative(dir,file,&error),@"failed native save reported");check([[NSData dataWithContentsOfURL:url] isEqual:before],@"failed native save preserves existing document");
    NSURL *support=[dir URLByAppendingPathComponent:@"RenameSupport" isDirectory:YES];
    [NSFileManager.defaultManager removeItemAtURL:support error:NULL];
    check(LWRecoveryFiles(support).count==0,@"missing recovery folders need no migration");
    NSMutableSet *expectedRecovery=[NSMutableSet set];
    for(NSString *folder in @[@"LeanWrite/Recovery",@"LeanWord/Recovery"]){
        NSURL *recovery=[support URLByAppendingPathComponent:folder isDirectory:YES];
        [NSFileManager.defaultManager createDirectoryAtURL:recovery withIntermediateDirectories:YES attributes:nil error:NULL];
        NSString *ext=[folder hasPrefix:@"LeanWrite"]?@"leanwrite":@"leanword";
        NSURL *sample=[recovery URLByAppendingPathComponent:[@"unsaved." stringByAppendingString:ext]];
        [before writeToURL:sample atomically:YES];[expectedRecovery addObject:sample.path];
        [before writeToURL:[recovery URLByAppendingPathComponent:@"ignore.bak"] atomically:YES];
        [NSFileManager.defaultManager createDirectoryAtURL:[recovery URLByAppendingPathComponent:@"not-a-file.leanwrite"] withIntermediateDirectories:NO attributes:nil error:NULL];
    }
    NSArray *candidates=LWRecoveryFiles(support);
    check([[NSSet setWithArray:[candidates valueForKey:@"path"]] isEqual:expectedRecovery],@"recovery discovery finds both names and excludes backups and directories");
    BOOL untouched=YES;for(NSURL *candidate in candidates)untouched &= [[NSData dataWithContentsOfURL:candidate] isEqual:before];
    check(untouched && LWRecoveryFiles(support).count==2,@"recovery discovery is nondestructive and repeatable");
    lwSend(core,@{@"op":@"new"});NSString *many=[@"Long line of text for pagination.\n" stringByPaddingToLength:12000 withString:@"Long line of text for pagination.\n" startingAtIndex:0];
    state=lwSend(core,@{@"op":@"replace",@"first":@0,@"last":@0,@"text":many});
    data=LWCreatePDF(state,&error);pdf=[[PDFDocument alloc] initWithData:data];check(pdf.pageCount>2,@"automatic multi-page layout");check([pdf.string containsString:@"Long line of text"],@"automatic layout is searchable text");
    [data writeToURL:[dir URLByAppendingPathComponent:@"long.pdf"] atomically:YES];
    lwSend(core,@{@"op":@"new"});state=lwSend(core,@{@"op":@"insertTable",@"rows":@2,@"columns":@2});
    NSAttributedString *table=LWAttributedDocument(state);NSParagraphStyle *paragraph=[table attribute:NSParagraphStyleAttributeName atIndex:0 effectiveRange:NULL];check(paragraph.textBlocks.count==1,@"table renders native cell blocks");
    data=LWCreatePDF(state,&error);check(data!=nil,@"table PDF export");[data writeToURL:[dir URLByAppendingPathComponent:@"table.pdf"] atomically:YES];
    lwSend(core,@{@"op":@"new"});lwSend(core,@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"ODT café 世界\nBold words\n"});
    lwSend(core,@{@"op":@"select",@"first":@12,@"last":@22});lwSend(core,@{@"op":@"setStyle",@"bold":@YES,@"size":@29,@"color":@"#123456"});
    NSDictionary *exported=lwSend(core,@{@"op":@"exportODT"});NSURL *odt=[dir URLByAppendingPathComponent:@"exchange.odt"];
    check(LWWriteODT(odt,exported[@"content"],&error),@"ODT package write");NSDictionary *xml=LWReadODT(odt,&error);if(!xml)fprintf(stderr,"ODT error: %s\n",error.localizedDescription.UTF8String);check(xml!=nil,@"ODT package and XML read");
    NSDictionary *original=lwSend(core,@{@"op":@"state"});NSDictionary *reopened=lwSend(core,@{@"op":@"openODT",@"xml":xml});
    if(![reopened[@"runs"] isEqual:original[@"runs"]]){fprintf(stderr,"Original: %s\nReopened: %s\n",[original[@"runs"] description].UTF8String,[reopened[@"runs"] description].UTF8String);}
    check([reopened[@"runs"] isEqual:original[@"runs"]],@"ODT text and inline styles round trip");
    xml=LWReadODT([NSURL fileURLWithPath:@"SRC/TEST/odt_fixtures/independent.odt"],&error);
    check(xml!=nil,@"independent deflated ODT with different namespace prefixes");
    state=lwSend(core,@{@"op":@"openODT",@"xml":xml});
    check([LWAttributedDocument(state).string isEqual:@"Independent  café\t世界\nSecond paragraph"],@"independent ODT text, repeated spaces and tabs");
    xml=LWReadODT([NSURL fileURLWithPath:@"SRC/TEST/odt_fixtures/unsupported.odt"],&error);
    error=nil;check(![core send:@{@"op":@"openODT",@"xml":xml} error:&error],@"unsupported ODT structure refused");
    check([LWAttributedDocument(lwSend(core,@{@"op":@"state"})).string isEqual:LWAttributedDocument(state).string],@"failed ODT open preserves current document");
    error=nil;check(!LWReadODT([NSURL fileURLWithPath:@"SRC/TEST/odt_fixtures/entities.odt"],&error),@"ODT external entity declarations refused");
    xml=LWReadODT([NSURL fileURLWithPath:@"SRC/TEST/odt_fixtures/wrong-namespace.odt"],&error);error=nil;
    check(![core send:@{@"op":@"openODT",@"xml":xml} error:&error],@"wrong namespace cannot impersonate ODT text elements");
    lwSend(core,@{@"op":@"new"});
    NSData *image=[NSData dataWithContentsOfFile:@"SRC/DATA/icons/option-c-writers-quill.png"];
    state=lwSend(core,@{@"op":@"insertImage",@"data":[image base64EncodedStringWithOptions:0],@"caption":@"Writer's Quill",@"width":@180});
    check([LWAttributedDocument(state) attribute:NSAttachmentAttributeName atIndex:0 effectiveRange:NULL]!=nil,@"embedded PNG renders as native attachment");
    data=LWCreatePDF(state,&error);check(data!=nil,@"embedded image and caption PDF export");[data writeToURL:[dir URLByAppendingPathComponent:@"image.pdf"] atomically:YES];
    state=lwSend(core,@{@"op":@"replace",@"first":@1,@"last":@1,@"text":@"After image"});
    check([state[@"annotations"][0][@"last"] integerValue]==1,@"typing after image preserves its one-scalar anchor");
    file=lwSend(core,@{@"op":@"exportNative"})[@"file"];
    check(LWWriteNative(url,file,&error) && LWReadNative(url,&error)!=nil,@"embedded image persists in native file");
    lwSend(core,@{@"op":@"new"});lwSend(core,@{@"op":@"replace",@"first":@0,@"last":@0,@"text":@"A claim needs a source.\fSecond page."});
    lwSend(core,@{@"op":@"select",@"first":@22,@"last":@22});state=lwSend(core,@{@"op":@"insertFootnote",@"text":@"The source is printed at the bottom of the first page."});
    data=LWCreatePDF(state,&error);pdf=[[PDFDocument alloc] initWithData:data];
    check(pdf.pageCount==2 && [[pdf pageAtIndex:0].string containsString:@"The source is printed"] && ![[pdf pageAtIndex:1].string containsString:@"The source is printed"],@"footnote stays on the page containing its reference");
    [data writeToURL:[dir URLByAppendingPathComponent:@"footnotes.pdf"] atomically:YES];
    NSURL *blocked=[dir URLByAppendingPathComponent:@"blocked.leanwrite"];
    [@"previous bytes" writeToURL:blocked atomically:YES encoding:NSUTF8StringEncoding error:NULL];
    NSURL *backup=[blocked URLByAppendingPathExtension:@"bak"];
    [[NSFileManager defaultManager] createDirectoryAtURL:backup withIntermediateDirectories:YES attributes:nil error:NULL];
    error=nil;check(!LWWriteNative(blocked,file,&error),@"backup failure prevents replacing the document");
    check([[NSString stringWithContentsOfURL:blocked encoding:NSUTF8StringEncoding error:NULL] isEqual:@"previous bytes"],@"backup failure preserves original bytes");
    printf("All %lu extended native checks passed.\n",(unsigned long)count);
}return 0;}
