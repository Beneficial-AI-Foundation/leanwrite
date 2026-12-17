#import "Layout.h"

NSArray<NSURL *> *LWRecoveryFiles(NSURL *applicationSupport) {
    NSMutableArray<NSURL *> *files=[NSMutableArray array];
    // Read the old location as well so renaming cannot hide unsaved documents.
    for(NSString *folder in @[@"LeanWrite/Recovery",@"LeanWord/Recovery"]){
        NSURL *directory=[applicationSupport URLByAppendingPathComponent:folder isDirectory:YES];
        for(NSURL *url in [NSFileManager.defaultManager contentsOfDirectoryAtURL:directory includingPropertiesForKeys:@[NSURLIsRegularFileKey] options:0 error:NULL]){
            NSNumber *regular=nil;[url getResourceValue:&regular forKey:NSURLIsRegularFileKey error:NULL];
            if(regular.boolValue && [@[@"leanwrite",@"leanword",@"lword"] containsObject:url.pathExtension.lowercaseString])[files addObject:url];
        }
    }
    return files;
}

BOOL LWBackupFile(NSURL *url, NSError **error) {
    if (![[NSFileManager defaultManager] fileExistsAtPath:url.path]) return YES;
    NSNumber *size;
    if (![url getResourceValue:&size forKey:NSURLFileSizeKey error:error]) return NO;
    if (size.unsignedLongLongValue > 1000000000) { if(error)*error=LWError(@"Refusing to overwrite a file larger than 1 GB."); return NO; }
    NSData *old = [NSData dataWithContentsOfURL:url options:0 error:error];
    if (!old) return NO;
    return [old writeToURL:[url URLByAppendingPathExtension:@"bak"] options:NSDataWritingAtomic error:error];
}
BOOL LWWriteNative(NSURL *url, NSDictionary *file, NSError **error) {
    NSData *data = [NSJSONSerialization dataWithJSONObject:file options:NSJSONWritingSortedKeys error:error];
    if (!data) return NO;
    if (data.length > 1000000000) { if(error)*error=LWError(@"LeanWrite documents are limited to 1 GB."); return NO; }
    if (!LWBackupFile(url,error)) return NO;
    return [data writeToURL:url options:NSDataWritingAtomic error:error];
}
NSDictionary *LWReadNative(NSURL *url, NSError **error) {
    NSFileHandle *file = [NSFileHandle fileHandleForReadingFromURL:url error:error];
    if (!file) return nil;
    NSData *data=[file readDataUpToLength:100000000001 error:error];
    [file closeAndReturnError:NULL];
    if (!data) return nil;
    if (data.length>1000000000) { if(error)*error=LWError(@"LeanWrite documents are limited to 1 GB."); return nil; }
    id object=[NSJSONSerialization JSONObjectWithData:data options:0 error:error];
    if (![object isKindOfClass:NSDictionary.class]) { if(error)*error=LWError(@"Invalid LeanWrite document."); return nil; }
    id marks=object[@"annotations"];
    if([marks isKindOfClass:NSArray.class])for(id m in marks){
        if(![m isKindOfClass:NSDictionary.class] || ![m[@"kind"] isEqual:@"image"])continue;
        if(![m[@"data"] isKindOfClass:NSString.class]){if(error)*error=LWError(@"Invalid image data.");return nil;}
        NSData *bytes=[[NSData alloc] initWithBase64EncodedString:m[@"data"] options:0];
        NSBitmapImageRep *image=bytes?[NSBitmapImageRep imageRepWithData:bytes]:nil;
        if(!image || image.pixelsWide>12000 || image.pixelsHigh>12000){if(error)*error=LWError(@"Invalid or oversized image in LeanWrite document.");return nil;}
    }
    return object;
}

// Pagination uses a separate immutable text storage and one TextKit container
// per page. The exact same PDF is used for preview, printing, and export.
NSData *LWCreatePDF(NSDictionary *state, NSError **error) { return LWCreatePDFPages(state,nil,error); }
// If a page starts in the middle of a table that has header rows, copy those
// rows to the top of the page. The rest of the table becomes a table of its
// own that begins with the copy. Returns the number of characters added.
static NSTextTableBlock *LWBlockLike(NSTextTableBlock *old, NSTextTable *table, NSInteger row) {
    NSTextTableBlock *block=[[NSTextTableBlock alloc] initWithTable:table startingRow:row rowSpan:1 startingColumn:old.startingColumn columnSpan:old.columnSpan];
    [block setWidth:[old widthForLayer:NSTextBlockBorder edge:NSRectEdgeMinX] type:NSTextBlockAbsoluteValueType forLayer:NSTextBlockBorder];
    [block setBorderColor:NSColor.grayColor];
    [block setWidth:4 type:NSTextBlockAbsoluteValueType forLayer:NSTextBlockPadding];
    [block setValue:[old valueForDimension:NSTextBlockWidth] type:NSTextBlockPercentageValueType forDimension:NSTextBlockWidth];
    block.backgroundColor=old.backgroundColor;
    return block;
}
static void LWMoveToTable(NSMutableAttributedString *text, NSRange range, NSTextTable *table, NSInteger rowShift) {
    NSMapTable<NSTextTableBlock *,NSTextTableBlock *> *made=[NSMapTable strongToStrongObjectsMapTable];
    NSUInteger at=range.location;
    while(at<NSMaxRange(range)) {
        NSRange line=NSIntersectionRange([text.string paragraphRangeForRange:NSMakeRange(at,0)],range);
        if(!line.length)break;
        NSMutableParagraphStyle *style=[[text attribute:NSParagraphStyleAttributeName atIndex:at effectiveRange:NULL] mutableCopy];
        NSTextTableBlock *old=(NSTextTableBlock *)style.textBlocks.firstObject;
        if([old isKindOfClass:NSTextTableBlock.class]) {
            NSTextTableBlock *block=[made objectForKey:old];
            if(!block){block=LWBlockLike(old,table,old.startingRow+rowShift);[made setObject:block forKey:old];}
            style.textBlocks=@[block];
            [text addAttribute:NSParagraphStyleAttributeName value:style range:line];
        }
        at=NSMaxRange(line);
    }
}
static NSUInteger LWRepeatTableHeader(NSTextStorage *storage, NSUInteger at) {
    if(at==0 || at>=storage.length) return 0;
    NSDictionary *here=[storage attribute:LWTableRowAttributeName atIndex:at effectiveRange:NULL];
    NSInteger header=[here[@"header"] integerValue], row=[here[@"row"] integerValue];
    if(!here || header<=0 || row<header || [here[@"column"] integerValue]!=0) return 0;
    if([storage.string characterAtIndex:at-1]!='\n') return 0;
    // The header rows: the nearest earlier run of this table's rows below `header`.
    NSUInteger end=at;
    while(end>0) {
        NSDictionary *d=[storage attribute:LWTableRowAttributeName atIndex:end-1 effectiveRange:NULL];
        if(![d[@"id"] isEqual:here[@"id"]]) return 0;
        if([d[@"row"] integerValue]<header) break;
        end--;
    }
    NSUInteger begin=end;
    while(begin>0) {
        NSDictionary *d=[storage attribute:LWTableRowAttributeName atIndex:begin-1 effectiveRange:NULL];
        if(![d[@"id"] isEqual:here[@"id"]] || [d[@"row"] integerValue]>=header) break;
        begin--;
    }
    if(end<=begin) return 0;
    NSUInteger last=at;
    while(last<storage.length && [[storage attribute:LWTableRowAttributeName atIndex:last effectiveRange:NULL][@"id"] isEqual:here[@"id"]]) last++;
    NSTextTableBlock *sample=(NSTextTableBlock *)[[storage attribute:NSParagraphStyleAttributeName atIndex:at effectiveRange:NULL] textBlocks].firstObject;
    if(![sample isKindOfClass:NSTextTableBlock.class]) return 0;
    NSTextTable *table=[NSTextTable new]; table.numberOfColumns=sample.table.numberOfColumns; table.layoutAlgorithm=NSTextTableFixedLayoutAlgorithm;
    [table setValue:100 type:NSTextBlockPercentageValueType forDimension:NSTextBlockWidth];
    NSMutableAttributedString *copy=[[storage attributedSubstringFromRange:NSMakeRange(begin,end-begin)] mutableCopy];
    NSInteger firstHeaderRow=[[copy attribute:LWTableRowAttributeName atIndex:0 effectiveRange:NULL][@"row"] integerValue];
    [storage beginEditing];
    // The rest of the table first (its rows follow the copied ones), then the copy.
    LWMoveToTable(storage,NSMakeRange(at,last-at),table,header-row);
    LWMoveToTable(copy,NSMakeRange(0,copy.length),table,-firstHeaderRow);
    [storage insertAttributedString:copy atIndex:at];
    [storage endEditing];
    return copy.length;
}
NSData *LWCreatePDFPages(NSDictionary *state, NSMutableArray<NSNumber *> *starts, NSError **error) {
    @try {
        NSDictionary *p=state[@"page"] ?: @{};
        CGFloat width=p[@"width"]?[p[@"width"] doubleValue]:612, height=p[@"height"]?[p[@"height"] doubleValue]:792;
        CGFloat left=p[@"left"]?[p[@"left"] doubleValue]:72, right=p[@"right"]?[p[@"right"] doubleValue]:72;
        CGFloat top=p[@"top"]?[p[@"top"] doubleValue]:72, bottom=p[@"bottom"]?[p[@"bottom"] doubleValue]:72;
        if(width-left-right<72 || height-top-bottom<72 || width>2880 || height>2880) {
            if(error)*error=LWError(@"Invalid printable page area."); return nil;
        }
        NSMutableAttributedString *content=[LWAttributedDocument(state) mutableCopy];
        LWShowTrackedDeletions(content,state);
        NSDictionary *body=LWAttributes(@{@"size":@20});
        NSMutableString *notes=[NSMutableString string];
        for(NSDictionary *m in state[@"annotations"]) {
            if([m[@"kind"] isEqual:@"endnote"]) [notes appendFormat:@"\n[%@] %@\n",m[@"id"],m[@"text"]];
            if([m[@"kind"] isEqual:@"image"] && [m[@"text"] length]) [notes appendFormat:@"\nFigure %@: %@\n",m[@"id"],m[@"text"]];
        }
        if(notes.length) [content appendAttributedString:[[NSAttributedString alloc] initWithString:[@"\nNotes and captions\n" stringByAppendingString:notes] attributes:body]];
        NSMutableData *data=[NSMutableData data];
        CGDataConsumerRef consumer=CGDataConsumerCreateWithCFData((__bridge CFMutableDataRef)data);
        CGRect media=CGRectMake(0,0,width,height);
        CGContextRef context=CGPDFContextCreate(consumer,&media,NULL);
        CGDataConsumerRelease(consumer);
        if(!context) { if(error)*error=LWError(@"Cannot create PDF context."); return nil; }
        NSUInteger page=0, segmentStart=0;
        while(segmentStart<=content.length) {
            NSRange br=[content.string rangeOfString:@"\f" options:0 range:NSMakeRange(segmentStart,content.length-segmentStart)];
            NSUInteger segmentEnd=br.location==NSNotFound?content.length:br.location;
            NSTextStorage *storage=[[NSTextStorage alloc] initWithAttributedString:[content attributedSubstringFromRange:NSMakeRange(segmentStart,segmentEnd-segmentStart)]];
            NSLayoutManager *layout=[LWListLayoutManager new];
            layout.usesFontLeading=YES;
            [storage addLayoutManager:layout];
            NSUInteger consumed=0;
            // Header rows copied to the top of later pages: where and how long,
            // so that positions can be counted in the document's own text.
            NSMutableArray<NSArray<NSNumber *> *> *added=[NSMutableArray array];
            NSUInteger (^original)(NSUInteger)=^NSUInteger(NSUInteger at){
                NSUInteger shift=0;
                for(NSArray<NSNumber *> *copy in added){
                    NSUInteger where=copy[0].unsignedIntegerValue,length=copy[1].unsignedIntegerValue;
                    if(at>=where+length)shift+=length; else if(at>where)shift+=at-where;
                }
                return at-shift;
            };
            do {
                if(++page>2000) { CGContextRelease(context); if(error)*error=LWError(@"PDF exceeds 2000 pages."); return nil; }
                if(starts) {
                    NSUInteger local=consumed<layout.numberOfGlyphs?[layout characterIndexForGlyphAtIndex:consumed]:storage.length;
                    [starts addObject:@(LWScalarIndex(content.string,segmentStart+original(local)))];
                }
                if(consumed>0 && consumed<layout.numberOfGlyphs) {
                    NSUInteger copied=LWRepeatTableHeader(storage,[layout characterIndexForGlyphAtIndex:consumed]);
                    if(copied) [added addObject:@[@([layout characterIndexForGlyphAtIndex:consumed]),@(copied)]];
                }
                NSTextContainer *container=[[NSTextContainer alloc] initWithContainerSize:NSMakeSize(width-left-right,height-top-bottom)];
                container.lineFragmentPadding=0;
                [layout addTextContainer:container];
                [layout ensureLayoutForTextContainer:container];
                // Images that text flows round take their room first.
                NSArray<NSDictionary *> *floats=LWPlaceFloats(layout,container);
                NSRange glyphs=[layout glyphRangeForTextContainer:container];
                NSDictionary *noteAttributes=LWAttributes(@{@"size":@18});
                NSMutableArray *pageNotes=[NSMutableArray array];
                CGFloat noteHeight=0;
                // Reserve monotonically: a note that moves to the next page may
                // leave extra white space, but pagination cannot oscillate.
                for(int pass=0;pass<2;pass++) {
                    [pageNotes removeAllObjects];noteHeight=0;
                    NSRange chars=[layout characterRangeForGlyphRange:glyphs actualGlyphRange:NULL];
                    for(NSDictionary *m in state[@"annotations"])if([m[@"kind"] isEqual:@"footnote"]){
                        NSUInteger position=LWUTF16Index(content.string,[m[@"first"] unsignedIntegerValue]);
                        if(position>=segmentStart+original(chars.location) && position<segmentStart+original(NSMaxRange(chars))){
                            // The note carries the same label as its marker in the text.
                            NSUInteger markerEnd=MIN(LWUTF16Index(content.string,[m[@"last"] unsignedIntegerValue]),content.length);
                            NSString *label=markerEnd>position?[content.string substringWithRange:NSMakeRange(position,markerEnd-position)]:[NSString stringWithFormat:@"[%@]",m[@"id"]];
                            NSString *note=[NSString stringWithFormat:@"%@ %@",label,m[@"text"]];
                            CGFloat h=ceil([note boundingRectWithSize:NSMakeSize(width-left-right,CGFLOAT_MAX) options:NSStringDrawingUsesLineFragmentOrigin attributes:noteAttributes].size.height)+5;
                            [pageNotes addObject:@{@"text":note,@"height":@(h)}];noteHeight+=h;
                        }
                    }
                    if(pass==0 && noteHeight>0){
                        if(noteHeight+16>(height-top-bottom)/2){CGContextRelease(context);if(error)*error=LWError(@"Footnotes need more than half a page. Shorten them or use endnotes.");return nil;}
                        container.containerSize=NSMakeSize(width-left-right,height-top-bottom-noteHeight-16);
                        [layout ensureLayoutForTextContainer:container];glyphs=[layout glyphRangeForTextContainer:container];
                    }
                }
                if(storage.length && NSMaxRange(glyphs)<=consumed) { CGContextRelease(context); if(error)*error=LWError(@"Content cannot fit the page. Increase the page area or reduce its font/image size."); return nil; }
                NSRect used=[layout usedRectForTextContainer:container];
                if(used.size.width>width-left-right+1 || used.size.height>height-top-bottom+1){CGContextRelease(context);if(error)*error=LWError(@"Content exceeds the printable area. Reduce image/table/font size or enlarge the page.");return nil;}
                consumed=NSMaxRange(glyphs);
                CGPDFContextBeginPage(context,NULL);
                CGContextSaveGState(context);
                CGContextTranslateCTM(context,0,height);
                CGContextScaleCTM(context,1,-1);
                [NSGraphicsContext saveGraphicsState];
                NSGraphicsContext.currentContext=[NSGraphicsContext graphicsContextWithCGContext:context flipped:YES];
                [NSColor.whiteColor setFill]; NSRectFill(NSMakeRect(0,0,width,height));
                [layout drawBackgroundForGlyphRange:glyphs atPoint:NSMakePoint(left,top)];
                [layout drawGlyphsForGlyphRange:glyphs atPoint:NSMakePoint(left,top)];
                for(NSDictionary *placed in floats) {
                    // Drawn only on the page that finally holds its anchor.
                    if(!NSLocationInRange([layout glyphIndexForCharacterAtIndex:[placed[@"index"] unsignedIntegerValue]],glyphs))continue;
                    NSRect where=NSOffsetRect([placed[@"rect"] rectValue],left,top);
                    [(NSImage *)placed[@"image"] drawInRect:where fromRect:NSZeroRect operation:NSCompositingOperationSourceOver fraction:1 respectFlipped:YES hints:nil];
                }
                if(pageNotes.count){
                    CGFloat y=height-bottom-noteHeight;
                    [NSColor.grayColor setStroke];NSBezierPath *rule=[NSBezierPath bezierPath];[rule moveToPoint:NSMakePoint(left,y-6)];[rule lineToPoint:NSMakePoint(left+100,y-6)];rule.lineWidth=0.5;[rule stroke];
                    for(NSDictionary *note in pageNotes){CGFloat h=[note[@"height"] doubleValue];[note[@"text"] drawWithRect:NSMakeRect(left,y,width-left-right,h) options:NSStringDrawingUsesLineFragmentOrigin attributes:noteAttributes];y+=h;}
                }
                NSDictionary *small=@{NSFontAttributeName:[NSFont fontWithName:@"Helvetica" size:9],NSForegroundColorAttributeName:NSColor.blackColor};
                NSString *header=p[@"header"]?:@"", *footer=p[@"footer"]?:@"";
                [header drawInRect:NSMakeRect(left,MAX(4,top-28),width-left-right,22) withAttributes:small];
                [footer drawInRect:NSMakeRect(left,height-MAX(22,bottom-14),width-left-right,18) withAttributes:small];
                if(!p[@"numbers"] || [p[@"numbers"] boolValue]) {
                    NSString *number=[NSString stringWithFormat:@"%lu",(unsigned long)page];
                    NSSize size=[number sizeWithAttributes:small];
                    [number drawAtPoint:NSMakePoint(width-right-size.width,height-18) withAttributes:small];
                }
                [NSGraphicsContext restoreGraphicsState];
                CGContextRestoreGState(context);
                CGPDFContextEndPage(context);
            } while(consumed<layout.numberOfGlyphs);
            if(br.location==NSNotFound) break;
            segmentStart=segmentEnd+1;
        }
        CGPDFContextClose(context); CGContextRelease(context);
        return data;
    } @catch(NSException *exception) { if(error)*error=LWError(exception.reason); return nil; }
}
