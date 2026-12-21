#import "App.h"
#import "Layout.h"
#import <PDFKit/PDFKit.h>
#import <UniformTypeIdentifiers/UniformTypeIdentifiers.h>

@implementation LWController (Features)
- (void)writeRecovery {
    if(!self.recoveryURL)return;
    NSFileManager *files=NSFileManager.defaultManager;
    if(!self.application.recoveryEnabled || [self privateMode] || ![self.state[@"dirty"] boolValue]){
        [files removeItemAtURL:self.recoveryURL error:NULL];
        return;
    }
    NSError *error=nil;
    if(![files createDirectoryAtURL:self.recoveryURL.URLByDeletingLastPathComponent
        withIntermediateDirectories:YES attributes:nil error:&error]){
        self.status.stringValue=[@"Recovery copy failed: " stringByAppendingString:error.localizedDescription];
        return;
    }
    // "exportRecovery" names the purpose; Lean refuses it while Private mode is on.
    NSDictionary *exported=[self.core send:@{@"op":@"exportRecovery"} error:&error];
    NSData *data=exported?[NSJSONSerialization dataWithJSONObject:exported[@"file"] options:0 error:&error]:nil;
    if(!data || ![data writeToURL:self.recoveryURL options:NSDataWritingAtomic error:&error])self.status.stringValue=[@"Recovery copy failed: " stringByAppendingString:error.localizedDescription?:@"unknown error"];
}
- (NSArray<NSString *> *)ask:(NSString *)title labels:(NSArray<NSString *> *)labels values:(NSArray<NSString *> *)values {
    NSAlert *alert=[NSAlert new]; alert.messageText=title;
    [alert addButtonWithTitle:@"OK"]; [alert addButtonWithTitle:@"Cancel"];
    CGFloat labelWidth=150;
    for(NSString *text in labels)labelWidth=MAX(labelWidth,ceil([text sizeWithAttributes:@{NSFontAttributeName:[NSFont systemFontOfSize:NSFont.systemFontSize]}].width)+8);
    labelWidth=MIN(labelWidth,360);
    NSView *view=[[NSView alloc] initWithFrame:NSMakeRect(0,0,labelWidth+290,labels.count*32)];
    NSMutableArray *fields=[NSMutableArray array];
    for(NSUInteger i=0;i<labels.count;i++) {
        CGFloat y=(labels.count-1-i)*32;
        NSTextField *label=[NSTextField labelWithString:labels[i]]; label.frame=NSMakeRect(0,y+3,labelWidth,24); [view addSubview:label];
        NSTextField *field=[[NSTextField alloc] initWithFrame:NSMakeRect(labelWidth+4,y,282,26)];
        field.stringValue=i<values.count?values[i]:@""; [field setAccessibilityLabel:labels[i]]; [view addSubview:field]; [fields addObject:field];
    }
    alert.accessoryView=view;
    if([alert runModal]!=NSAlertFirstButtonReturn)return nil;
    NSMutableArray *result=[NSMutableArray array]; for(NSTextField *field in fields)[result addObject:field.stringValue];
    return result;
}
- (void)mailMerge:(id)sender {
    NSOpenPanel *input=[NSOpenPanel openPanel];input.allowedContentTypes=@[UTTypeJSON];input.message=@"Choose a JSON array of records, such as [{\"Name\":\"Ada\"}]. Template fields use {{Name}}.";
    if(LWRunPanel(input)!=NSModalResponseOK)return;
    NSError *error=nil;NSFileHandle *handle=[NSFileHandle fileHandleForReadingFromURL:input.URL error:&error];
    NSData *data=[handle readDataUpToLength:1000001 error:&error];[handle closeAndReturnError:NULL];
    if(!data || data.length>1000000){[self showError:LWError(@"Merge input must be at most 1 MB.")];return;}
    id records=[NSJSONSerialization JSONObjectWithData:data options:0 error:&error];
    if(![records isKindOfClass:NSArray.class]){[self showError:LWError(@"Choose a JSON array of records.")];return;}
    NSDictionary *result=[self.core send:@{@"op":@"mailMerge",@"records":records} error:&error];
    if(!result){[self showError:error];return;}
    NSOpenPanel *output=[NSOpenPanel openPanel];output.canChooseDirectories=YES;output.canChooseFiles=NO;output.message=@"Choose a parent folder. A new Merge folder will contain the personalized documents.";
    if(LWRunPanel(output)!=NSModalResponseOK)return;
    NSString *name=[@"Merge-" stringByAppendingString:NSUUID.UUID.UUIDString];
    NSURL *destination=[output.URL URLByAppendingPathComponent:name isDirectory:YES];
    NSURL *staging=[output.URL URLByAppendingPathComponent:[@"." stringByAppendingString:name] isDirectory:YES];
    if(![[NSFileManager defaultManager] createDirectoryAtURL:staging withIntermediateDirectories:NO attributes:nil error:&error]){[self showError:error];return;}
    NSUInteger i=0;BOOL success=YES;
    for(NSDictionary *file in result[@"files"]){i++;NSURL *url=[staging URLByAppendingPathComponent:[NSString stringWithFormat:@"Document-%04lu.leanwrite",(unsigned long)i]];if(!LWWriteNative(url,file,&error)){success=NO;break;}}
    if(success)success=[[NSFileManager defaultManager] moveItemAtURL:staging toURL:destination error:&error];
    if(!success){[[NSFileManager defaultManager] removeItemAtURL:staging error:NULL];[self showError:error];return;}
    [[NSWorkspace sharedWorkspace] activateFileViewerSelectingURLs:@[destination]];
}
- (void)pageSettings:(id)sender {
    NSDictionary *p=self.state[@"page"];
    NSArray *keys=@[@"width",@"height",@"left",@"right",@"top",@"bottom",@"header",@"footer",@"numbers"];
    NSMutableArray *values=[NSMutableArray array]; for(NSString *key in keys)[values addObject:[p[key] description]?:@""];
    NSArray *v=[self ask:@"Page layout (dimensions in whole points)" labels:@[@"Width",@"Height",@"Left margin",@"Right margin",@"Top margin",@"Bottom margin",@"Header",@"Footer",@"Page numbers (0/1)"] values:values];
    if(!v)return;
    NSMutableDictionary *cmd=[@{@"op":@"page"} mutableCopy];
    for(NSUInteger i=0;i<keys.count;i++) {
        if(i<6 || i==8) {
            NSScanner *scanner=[NSScanner scannerWithString:v[i]]; NSInteger number;
            if(![scanner scanInteger:&number] || !scanner.isAtEnd || number<0 || (i==8 && number>1)) { [self showError:LWError(@"Enter nonnegative whole numbers for dimensions, and 0 or 1 for page numbers.")]; return; }
            cmd[keys[i]]=i==8?@((BOOL)number):@(number);
        } else cmd[keys[i]]=v[i];
    }
    [self command:cmd render:YES];
}
- (void)pageBreak:(id)sender { [self syncSelection]; [self command:@{@"op":@"replace",@"first":self.state[@"first"],@"last":self.state[@"last"],@"text":@"\f"} render:YES]; }
- (NSData *)pdfData {
    // Page numbers, page counts and contents lists are brought up to date
    // before printing, preview and PDF export. Tracked changes block field
    // updates; then the document is printed as it stands.
    if([self hasPageFields]) [self bringFieldsUpToDate:NO];
    NSError *error=nil; NSData *data=LWCreatePDF(self.state,&error); if(!data)[self showError:error]; return data;
}
- (void)exportPDF:(id)sender {
    NSData *data=[self pdfData]; if(!data)return;
    NSSavePanel *panel=[NSSavePanel savePanel]; panel.allowedContentTypes=@[UTTypePDF]; panel.nameFieldStringValue=@"Document.pdf";
    if(LWRunPanel(panel)!=NSModalResponseOK)return;
    NSError *error=nil; if(![data writeToURL:panel.URL options:NSDataWritingAtomic error:&error])[self showError:error];
}
- (void)previewDocument:(id)sender {
    NSData *data=[self pdfData]; if(!data)return;
    PDFDocument *document=[[PDFDocument alloc] initWithData:data];
    NSWindow *window=[[NSWindow alloc] initWithContentRect:NSMakeRect(0,0,760,840) styleMask:NSWindowStyleMaskTitled|NSWindowStyleMaskClosable|NSWindowStyleMaskResizable backing:NSBackingStoreBuffered defer:NO];
    window.releasedWhenClosed=NO; window.title=@"Print Preview";
    PDFView *view=[[PDFView alloc] initWithFrame:window.contentView.bounds]; view.autoresizingMask=NSViewWidthSizable|NSViewHeightSizable; view.document=document; view.autoScales=YES;
    window.contentView=view; [self.window addChildWindow:window ordered:NSWindowAbove]; [window center]; [window makeKeyAndOrderFront:nil];
}
- (void)printDocument:(id)sender {
    NSData *data=[self pdfData]; if(!data)return;
    PDFDocument *document=[[PDFDocument alloc] initWithData:data];
    NSPrintInfo *info=[NSPrintInfo.sharedPrintInfo copy];
    info.paperSize=NSMakeSize([self.state[@"page"][@"width"] doubleValue],[self.state[@"page"][@"height"] doubleValue]);
    NSPrintOperation *operation=[document printOperationForPrintInfo:info scalingMode:kPDFPrintPageScaleNone autoRotate:NO];
    operation.showsPrintPanel=YES; [operation runOperation];
}
- (void)addAnnotation:(NSString *)kind title:(NSString *)title {
    [self syncSelection];
    NSArray *v=[self ask:title labels:@[@"Text / name"] values:@[@""]]; if(!v)return;
    [self command:@{@"op":@"annotate",@"kind":kind,@"text":v[0]} render:YES];
}
- (void)addBookmark:(id)sender { [self addAnnotation:@"bookmark" title:@"Bookmark the selection"]; }
- (void)addLink:(id)sender { [self addAnnotation:@"link" title:@"Link selection (https:// or #bookmark)"]; }
- (void)addComment:(id)sender { [self addAnnotation:@"comment" title:@"Comment on the selection"]; }
- (void)addFootnote:(id)sender {
    [self syncSelection];NSArray *v=[self ask:@"Insert page-bottom footnote" labels:@[@"Note text"] values:@[@""]];if(!v)return;
    if(![self command:@{@"op":@"insertFootnote",@"text":v[0]} render:NO])return;
    // Leave the caret after the new marker. If the marker stayed selected,
    // the next key pressed would replace it and delete the footnote.
    NSNumber *end=self.state[@"last"];
    if(![self command:@{@"op":@"select",@"first":end,@"last":end} render:YES])[self applyState];
}
- (void)insertReference:(id)sender {
    [self syncSelection];NSArray *v=[self ask:@"Insert text from a bookmark" labels:@[@"Bookmark name"] values:@[@""]];if(!v)return;
    if(![self command:@{@"op":@"insertReference",@"target":v[0]} render:NO])return;
    [self caretAfterInsertion];
}
// Leave the caret after newly inserted text. If it stayed selected, the next
// key pressed would replace it and delete the new field (#12).
- (void)caretAfterInsertion {
    NSNumber *end=self.state[@"last"];
    if(![self command:@{@"op":@"select",@"first":end,@"last":end} render:YES])[self applyState];
}
// Generated fields: contents lists, cross-references, page numbers and page
// counts. Page numbers come from the same layout that makes the PDF; the Lean
// engine turns that layout into the fields' text.
- (NSArray<NSNumber *> *)pageStarts {
    NSMutableArray<NSNumber *> *starts=[NSMutableArray array];
    return LWCreatePDFPages(self.state,starts,NULL)?starts:@[];
}
- (BOOL)hasPageFields {
    for(NSDictionary *mark in self.state[@"annotations"]) if([@[@"toc",@"pagenumber",@"pagecount"] containsObject:mark[@"kind"]]) return YES;
    return NO;
}
// Updating a field can move text to another page, so the layout is done
// again until the fields stop changing (three rounds at most).
- (BOOL)bringFieldsUpToDate:(BOOL)reportErrors {
    BOOL changed=NO;
    for(int round=0;round<3;round++){
        NSError *error=nil;
        NSDictionary *reply=[self.core send:@{@"op":@"updateFields",@"pageStarts":[self pageStarts]} error:&error];
        if(!reply){ if(reportErrors)[self showError:error]; break; }
        BOOL same=[reply[@"runs"] isEqual:self.state[@"runs"]];
        self.state=reply;
        if(same)break;
        changed=YES;
    }
    [self applyState];
    return changed;
}
- (void)updateFields:(id)sender { [self bringFieldsUpToDate:YES]; }
- (void)insertPageField:(BOOL)count {
    [self syncSelection];
    if(![self command:@{@"op":@"insertPageField",@"count":@(count),@"pageStarts":[self pageStarts]} render:YES])return;
    [self bringFieldsUpToDate:NO];
    [self caretAfterInsertion];
}
- (void)insertPageNumber:(id)sender { [self insertPageField:NO]; }
- (void)insertPageCount:(id)sender { [self insertPageField:YES]; }
- (void)addEndnote:(id)sender { [self addAnnotation:@"endnote" title:@"Endnote (printed in Notes appendix)"]; }
- (void)addSection:(id)sender { [self addAnnotation:@"section" title:@"Named navigation section"]; }
- (void)markHeading:(id)sender {
    [self syncSelection];
    NSArray *v=[self ask:@"Mark selected text as a heading" labels:@[@"Level (1–6)"] values:@[@"1"]]; if(!v)return;
    NSInteger level=[v[0] integerValue];
    if(level<1 || level>6){[self showError:LWError(@"Heading level must be 1 to 6.")];return;}
    if([self.state[@"first"] isEqual:self.state[@"last"]]){[self showError:LWError(@"Select the heading text first.")];return;}
    [self command:@{@"op":@"annotate",@"kind":@"heading",@"level":@(level)} render:YES];
}
- (void)insertTOC:(id)sender { [self syncSelection]; if([self command:@{@"op":@"insertTOC"} render:YES]) [self bringFieldsUpToDate:NO]; }
- (void)insertTable:(id)sender {
    [self syncSelection]; NSArray *v=[self ask:@"Insert a table" labels:@[@"Rows (1–100)",@"Columns (1–20)"] values:@[@"3",@"2"]]; if(!v)return;
    if(![self command:@{@"op":@"insertTable",@"rows":@([v[0] integerValue]),@"columns":@([v[1] integerValue])} render:NO])return;
    // Select only the first cell's placeholder text ("Cell 1,1"). If the whole
    // table stayed selected, the next key pressed would replace the table.
    NSUInteger start=[self.state[@"first"] unsignedIntegerValue];
    if(![self command:@{@"op":@"select",@"first":@(start),@"last":@(start+8)} render:YES])[self applyState];
}
- (void)insertImage:(id)sender {
    NSOpenPanel *panel=[NSOpenPanel openPanel]; panel.allowedContentTypes=@[UTTypePNG,UTTypeJPEG];
    if(LWRunPanel(panel)!=NSModalResponseOK)return;
    NSError *error=nil; NSNumber *size;
    if(![panel.URL getResourceValue:&size forKey:NSURLFileSizeKey error:&error]){[self showError:error];return;}
    if(size.unsignedLongLongValue>3000000){[self showError:LWError(@"Images must be at most 3 MB.")];return;}
    NSData *data=[NSData dataWithContentsOfURL:panel.URL options:0 error:&error];
    if(!data){[self showError:error];return;}
    NSBitmapImageRep *image=[NSBitmapImageRep imageRepWithData:data];
    if(!image || image.pixelsWide>12000 || image.pixelsHigh>12000){[self showError:LWError(@"Invalid or oversized image.")];return;}
    NSArray *v=[self ask:@"Image caption and display width" labels:@[@"Caption / alt text",@"Width (points, 1–480)"] values:@[@"",@"240"]]; if(!v)return;
    NSInteger width=[v[1] integerValue]; if(width<1 || width>480){[self showError:LWError(@"Width must be 1 to 480 points.")];return;}
    [self insertImageData:data caption:v[0] width:width];
}
// Insert a PNG or JPEG picture at the cursor. A width of 0 means its own
// width, up to 240 points. The cursor is left after the picture: left
// selected, the next key typed would replace it.
- (BOOL)insertImageData:(NSData *)data caption:(NSString *)caption width:(NSInteger)width {
    if(data.length>3000000){[self showError:LWError(@"Images must be at most 3 MB.")];return NO;}
    NSBitmapImageRep *image=[NSBitmapImageRep imageRepWithData:data];
    if(!image || image.pixelsWide>12000 || image.pixelsHigh>12000){[self showError:LWError(@"Invalid or oversized image.")];return NO;}
    if(width<1)width=MAX(1,MIN(240,(NSInteger)image.size.width));
    [self syncSelection];
    if(![self command:@{@"op":@"insertImage",@"data":[data base64EncodedStringWithOptions:0],@"caption":caption?:@"",@"width":@(width)} render:NO])return NO;
    NSNumber *after=self.state[@"last"];
    [self command:@{@"op":@"select",@"first":after,@"last":after} render:YES];
    return YES;
}
// The picture a pasteboard holds, as PNG or JPEG data: picture data itself,
// or a copied PNG or JPEG file.
NSData *LWPasteboardPicture(NSPasteboard *pasteboard) {
    NSData *png=[pasteboard dataForType:NSPasteboardTypePNG];if(png)return png;
    for(NSURL *url in [pasteboard readObjectsForClasses:@[NSURL.class] options:@{NSPasteboardURLReadingFileURLsOnlyKey:@YES}]?:@[]){
        if([@[@"png",@"jpg",@"jpeg"] containsObject:url.pathExtension.lowercaseString]){
            NSNumber *size=nil;[url getResourceValue:&size forKey:NSURLFileSizeKey error:NULL];
            if(size && size.unsignedLongLongValue<=3000000)return [NSData dataWithContentsOfURL:url];
        }
        return nil;
    }
    NSData *tiff=[pasteboard dataForType:NSPasteboardTypeTIFF];
    NSBitmapImageRep *rep=tiff?[NSBitmapImageRep imageRepWithData:tiff]:nil;
    return [rep representationUsingType:NSBitmapImageFileTypePNG properties:@{}];
}
- (void)defineNamedStyle:(id)sender {
    [self syncSelection];
    NSArray *v=[self ask:@"Save current formatting as a named preset" labels:@[@"Name",@"Paragraph preset (0/1)"] values:@[@"My Style",@"1"]]; if(!v)return;
    [self command:@{@"op":@"defineStyle",@"name":v[0],@"paragraph":@((BOOL)[v[1] boolValue]),@"patch":self.state[@"typing"]} render:YES];
}
- (void)applyNamedStyle:(id)sender {
    NSArray *names=[self.state[@"styles"] valueForKey:@"name"];
    NSArray *v=[self ask:[@"Apply preset: " stringByAppendingString:[names componentsJoinedByString:@", "]] labels:@[@"Name"] values:@[names.firstObject?:@""]]; if(!v)return;
    [self syncSelection]; [self command:@{@"op":@"applyNamedStyle",@"name":v[0]} render:YES];
}
- (void)toggleTracking:(id)sender { [self command:@{@"op":@"tracking",@"enabled":@((BOOL)![self.state[@"tracking"] boolValue])} render:YES]; }
// What the review dialog says about one tracked change.
- (NSString *)revisionSummary:(NSDictionary *)r {
    NSString *who=[r[@"author"] length]?r[@"author"]:@"Unknown author";
    NSString *when=[r[@"date"] length]?r[@"date"]:@"date not recorded";
    NSString *what=[r[@"formatting"] boolValue]?@"Formatting change. Accept keeps the new formatting; Reject puts the old formatting back.":[@"Previous text: " stringByAppendingString:r[@"deleted"]?:@""];
    return [NSString stringWithFormat:@"%@, %@\n\n%@",who,when,what];
}
- (void)reviewerName:(id)sender {
    NSArray *v=[self ask:([self privateMode]?@"Name recorded with your tracked changes. Private mode is on, so changes are recorded without a name until you turn it off.":@"Name recorded with your tracked changes") labels:@[@"Name (leave empty for none)"] values:@[self.state[@"preferences"][@"author"]?:@""]]; if(!v)return;
    if(self.application){ if(![self.application applyPreferences:@{@"author":v[0]} save:YES]) [self showError:LWError(@"Use at most 200 characters on one line.")]; }
    else [self command:@{@"op":@"preferences",@"author":v[0]} render:NO];
}
- (void)reviewChanges:(id)sender {
    NSArray *changes=self.state[@"revisions"];
    if(!changes.count){[self showError:LWError(@"There are no pending tracked text changes.")];return;}
    // The first change that can be dealt with on its own: a deletion that a
    // later, still pending change deleted across has to wait for that one.
    NSMutableSet *pending=[NSMutableSet set];for(NSDictionary *c in changes)if(c[@"id"])[pending addObject:c[@"id"]];
    NSDictionary *r=changes.firstObject;
    for(NSDictionary *c in changes){
        BOOL waits=NO;
        for(NSArray *note in ([c[@"parked"] isKindOfClass:NSArray.class]?c[@"parked"]:@[]))if([note isKindOfClass:NSArray.class] && note.count==2 && [pending containsObject:note[0]])waits=YES;
        if(!waits){r=c;break;}
    }
    [self command:@{@"op":@"select",@"first":r[@"first"],@"last":r[@"last"]} render:YES];
    NSAlert *alert=[NSAlert new]; alert.messageText=[NSString stringWithFormat:@"Tracked change %@",r[@"id"]];
    alert.informativeText=[self revisionSummary:r];
    [alert addButtonWithTitle:@"Accept"];[alert addButtonWithTitle:@"Reject"];[alert addButtonWithTitle:@"Cancel"];
    NSModalResponse result=[alert runModal]; if(result==NSAlertThirdButtonReturn)return;
    [self command:@{@"op":@"review",@"id":r[@"id"],@"accept":@((BOOL)(result==NSAlertFirstButtonReturn))} render:YES];
}
// Accept or reject every tracked change, one after another. The newest is
// taken first, so that undoing one never disturbs the ones still to come.
// Each change is its own Undo step.
- (void)reviewAll:(BOOL)accept {
    if(![self.state[@"revisions"] count]){[self showError:LWError(@"There are no pending tracked text changes.")];return;}
    NSUInteger guard=[self.state[@"revisions"] count];
    while([self.state[@"revisions"] count] && guard--){
        NSDictionary *r=[self.state[@"revisions"] lastObject];
        if(![self command:@{@"op":@"review",@"id":r[@"id"],@"accept":@(accept)} render:NO])break;
    }
    [self applyState];
}
- (void)acceptAllChanges:(id)sender { [self reviewAll:YES]; }
- (void)rejectAllChanges:(id)sender { [self reviewAll:NO]; }
- (void)showOutline:(id)sender {
    NSMutableString *list=[NSMutableString string];
    for(NSDictionary *m in self.state[@"outline"])[list appendFormat:@"%@: %@\n",m[@"id"],m[@"text"]];
    NSArray *v=[self ask:list.length?list:@"No headings, bookmarks, or sections yet" labels:@[@"Go to ID"] values:@[@""]]; if(!v)return;
    for(NSDictionary *m in self.state[@"outline"])if([m[@"id"] integerValue]==[v[0] integerValue]){
        [self command:@{@"op":@"select",@"first":m[@"first"],@"last":m[@"last"]} render:YES];return;
    }
}
- (void)inspectAnnotations:(id)sender {
    NSMutableString *list=[NSMutableString string];
    for(NSDictionary *m in self.state[@"annotations"]){
        // What each item is: its own text, or for a table its number of columns.
        NSString *what=[m[@"text"] isKindOfClass:NSString.class]?m[@"text"]:@"";
        if([m[@"kind"] isEqual:@"table"])what=[NSString stringWithFormat:@"%@ columns",m[@"level"]];
        if([m[@"kind"] isEqual:@"heading"] && !what.length)what=[NSString stringWithFormat:@"level %@",m[@"level"]];
        if([m[@"kind"] isEqual:@"image"] && !what.length)what=@"no caption";
        [list appendFormat:what.length?@"%@ %@: %@\n":@"%@ %@\n",m[@"id"],m[@"kind"],what];
    }
    NSUInteger changes=[self.state[@"revisions"] count];
    if(list.length && changes)[list appendFormat:@"\nTracked changes (%lu here) are not listed; use Review > Accept / Reject Next Change.",(unsigned long)changes];
    NSString *none=changes?[NSString stringWithFormat:@"No comments, notes, links or other annotations. Tracked changes (%lu here) are not listed; use Review > Accept / Reject Next Change.",(unsigned long)changes]:@"No comments, notes, links or other annotations";
    NSArray *v=[self ask:list.length?list:none labels:@[@"Delete ID (blank = keep)"] values:@[@""]];
    if(v && [v[0] length])[self command:@{@"op":@"removeAnnotation",@"id":@([v[0] integerValue])} render:YES];
}
- (void)toggleSpelling:(id)sender {
    // Spelling is checked by the Lean engine; the system checker is never used.
    // The choice is a preference, so it applies to every open document.
    BOOL on=![self.state[@"preferences"][@"checkSpelling"] boolValue];
    if(self.application)[self.application setPreference:@"checkSpelling" enabled:on];
    else if([self command:@{@"op":@"preferences",@"checkSpelling":@(on)} render:NO])[self preferencesChanged];
}
- (BOOL)textView:(NSTextView *)textView clickedOnLink:(id)link atIndex:(NSUInteger)charIndex {
    NSString *target=[link description];
    if([target hasPrefix:@"#"]) {
        for(NSDictionary *m in self.state[@"annotations"])if([m[@"kind"] isEqual:@"bookmark"] && [m[@"text"] isEqual:[target substringFromIndex:1]]){
            [self command:@{@"op":@"select",@"first":m[@"first"],@"last":m[@"last"]} render:YES];return YES;
        }
        [self showError:LWError(@"Bookmark target no longer exists.")]; return YES;
    }
    // Returning NO lets AppKit pass the address to the web browser or mail program.
    if([self privateMode]){[self showError:LWError(@"Private mode is on: links are not opened in other applications.")];return YES;}
    return NO;
}
@end
