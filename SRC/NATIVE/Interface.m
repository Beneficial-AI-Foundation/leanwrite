#import "App.h"
#import "Layout.h"
#import "Interchange.h"
#import <PDFKit/PDFKit.h>
#import <UniformTypeIdentifiers/UniformTypeIdentifiers.h>

// Save As offers the native format and exactly three others.
NSArray<NSArray<NSString *> *> *LWSaveFormats(void) {
    return @[@[@"LeanWrite Document (.leanwrite)",@"leanwrite"],@[@"Rich Text (.rtf)",@"rtf"],@[@"Word (.docx)",@"docx"],
             @[@"Pages (.pages)",@"pages"],@[@"OpenDocument / LibreOffice (.odt)",@"odt"],@[@"Plain Text (.txt)",@"txt"]];
}

// Show Invisibles draws marks over spaces, tabs, line ends and page breaks.
// They are drawn on screen only and are not part of the text.
@implementation LWLayoutManager
- (void)drawGlyphsForGlyphRange:(NSRange)glyphs atPoint:(NSPoint)origin {
    [super drawGlyphsForGlyphRange:glyphs atPoint:origin];
    if (!self.showInvisibles) return;
    NSString *text = self.textStorage.string;
    NSRange chars = [self characterRangeForGlyphRange:glyphs actualGlyphRange:NULL];
    NSColor *color = [NSColor.systemBlueColor colorWithAlphaComponent:0.65];
    for (NSUInteger i = chars.location; i < NSMaxRange(chars) && i < text.length; i++) {
        unichar c = [text characterAtIndex:i];
        NSString *mark = c == ' ' ? @"·" : c == '\n' ? @"¶" : c == '\t' ? @"→" : c == 0x0c ? @"⤓" : c == 0xa0 ? @"°" : nil;
        if (!mark) continue;
        NSUInteger glyph = [self glyphIndexForCharacterAtIndex:i];
        NSRect line = [self lineFragmentRectForGlyphAtIndex:glyph effectiveRange:NULL];
        NSPoint at = [self locationForGlyphAtIndex:glyph];
        NSFont *font = [self.textStorage attribute:NSFontAttributeName atIndex:i effectiveRange:NULL] ?: [NSFont systemFontOfSize:12];
        font = [NSFont systemFontOfSize:font.pointSize];
        [mark drawAtPoint:NSMakePoint(origin.x+line.origin.x+at.x,origin.y+line.origin.y+at.y-font.ascender)
           withAttributes:@{NSFontAttributeName:font,NSForegroundColorAttributeName:color}];
    }
}
@end

static NSUInteger LWCountWords(NSString *text) {
    NSUInteger words = 0; BOOL inside = NO;
    NSCharacterSet *space = NSCharacterSet.whitespaceAndNewlineCharacterSet;
    for (NSUInteger i = 0; i < text.length; i++) {
        unichar c = [text characterAtIndex:i];
        BOOL blank = [space characterIsMember:c] || c == 0x0c;
        if (!blank && !inside) words++;
        inside = !blank;
    }
    return words;
}
static NSUInteger LWCountParagraphs(NSString *text) {
    NSUInteger count = 0; BOOL content = NO;
    for (NSUInteger i = 0; i < text.length; i++) {
        unichar c = [text characterAtIndex:i];
        if (c == '\n' || c == 0x0c) { if (content) count++; content = NO; }
        else content = YES;
    }
    return count + (content ? 1 : 0);
}
static NSString *LWPlural(NSUInteger n, NSString *unit) {
    return [NSString stringWithFormat:@"%lu %@%@",(unsigned long)n,unit,n == 1 ? @"" : @"s"];
}

@implementation LWFloatView
- (void)mouseDown:(NSEvent *)event {
    NSTextView *text=self.controller.textView;
    [text.window makeFirstResponder:text];
    if (self.anchor<text.string.length) [text setSelectedRange:NSMakeRange(self.anchor,1)];
}
@end
@implementation LWRulerView
- (BOOL)isFlipped { return YES; }
- (BOOL)acceptsFirstMouse:(NSEvent *)event { return YES; }
// Where the left edge of the text is in the ruler, and how many ruler points
// one document point takes (the zoom).
- (CGFloat)originX {
    NSTextView *text = self.controller.textView;
    return [text convertPoint:NSMakePoint(text.textContainerOrigin.x + text.textContainer.lineFragmentPadding,0) toView:self].x;
}
- (CGFloat)scale {
    NSTextView *text = self.controller.textView;
    CGFloat a = [text convertPoint:NSMakePoint(0,0) toView:self].x, b = [text convertPoint:NSMakePoint(100,0) toView:self].x;
    return (b > a) ? (b-a)/100.0 : 1.0;
}
- (CGFloat)textWidth {
    NSTextContainer *container = self.controller.textView.textContainer;
    return MAX(72.0, container.containerSize.width - 2*container.lineFragmentPadding);
}
- (CGFloat)style:(NSString *)key { return [self.controller.state[@"typing"][key] doubleValue] / 20.0; }
- (NSArray<NSNumber *> *)tabStops {
    NSMutableArray<NSNumber *> *stops = [NSMutableArray array];
    id text = self.controller.state[@"page"][@"tabs"];
    if ([text isKindOfClass:NSString.class] && [text length])
        for (NSString *part in [text componentsSeparatedByString:@","]) [stops addObject:@(part.integerValue)];
    return stops;
}
- (CGFloat)markerPoints:(NSString *)kind {
    if ([kind isEqual:@"first"]) return [self style:@"indent"] + [self style:@"firstIndent"];
    if ([kind isEqual:@"left"]) return [self style:@"indent"];
    return [self textWidth] - [self style:@"rightIndent"];
}
- (void)drawRect:(NSRect)dirty {
    [NSColor.windowBackgroundColor setFill]; NSRectFill(self.bounds);
    CGFloat x0 = [self originX], k = [self scale], width = [self textWidth], h = self.bounds.size.height;
    [NSColor.textBackgroundColor setFill]; NSRectFill(NSMakeRect(x0,2,width*k,h-4));
    NSDictionary *small = @{NSFontAttributeName:[NSFont systemFontOfSize:8],NSForegroundColorAttributeName:NSColor.secondaryLabelColor};
    [NSColor.tertiaryLabelColor setStroke];
    for (NSInteger eighth = 0; eighth*9.0 <= width; eighth++) {
        CGFloat x = floor(x0 + eighth*9.0*k) + 0.5;
        CGFloat tick = eighth % 8 == 0 ? 0 : eighth % 4 == 0 ? 7 : 3;
        if (eighth % 8 == 0) { if (eighth) [[NSString stringWithFormat:@"%ld",(long)(eighth/8)] drawAtPoint:NSMakePoint(x-2.5,5) withAttributes:small]; }
        else [NSBezierPath strokeLineFromPoint:NSMakePoint(x,h/2-tick/2) toPoint:NSMakePoint(x,h/2+tick/2)];
    }
    NSColor *ink = NSColor.controlAccentColor;
    void (^triangle)(CGFloat,BOOL) = ^(CGFloat points,BOOL top) {
        CGFloat x = x0 + points*k; NSBezierPath *path = [NSBezierPath bezierPath];
        if (top) { [path moveToPoint:NSMakePoint(x-5,1)]; [path lineToPoint:NSMakePoint(x+5,1)]; [path lineToPoint:NSMakePoint(x,9)]; }
        else { [path moveToPoint:NSMakePoint(x-5,h-1)]; [path lineToPoint:NSMakePoint(x+5,h-1)]; [path lineToPoint:NSMakePoint(x,h-9)]; }
        [path closePath]; [ink setFill]; [path fill];
    };
    for (NSString *kind in @[@"first",@"left",@"right"]) {
        CGFloat points = ([kind isEqual:self.dragKind]) ? self.dragPoints : [self markerPoints:kind];
        triangle(points,[kind isEqual:@"first"]);
    }
    NSArray<NSNumber *> *stops = [self tabStops];
    [NSColor.labelColor setStroke];
    for (NSUInteger i = 0; i < stops.count; i++) {
        CGFloat points = ([self.dragKind isEqual:@"tab"] && self.dragIndex == i) ? self.dragPoints : stops[i].doubleValue;
        CGFloat x = floor(x0 + points*k) + 0.5; NSBezierPath *path = [NSBezierPath bezierPath]; path.lineWidth = 1.5;
        [path moveToPoint:NSMakePoint(x,h-10)]; [path lineToPoint:NSMakePoint(x,h-3)]; [path lineToPoint:NSMakePoint(x+5,h-3)]; [path stroke];
    }
}
// The commands. Indents belong to the paragraphs of the selection; tab stops
// to the whole document.
- (void)setIndent:(NSString *)kind points:(CGFloat)points {
    CGFloat left = [self style:@"indent"], first = left + [self style:@"firstIndent"], right = [self style:@"rightIndent"], width = [self textWidth];
    if ([kind isEqual:@"first"]) first = MAX(0,MIN(points,width-right-36));
    else if ([kind isEqual:@"left"]) left = MAX(0,MIN(points,width-right-36));
    else right = MAX(0,MIN(width-points,width-MAX(left,first)-36));
    [self.controller syncSelection];
    // Send only what the dragged marker sets, so that with several paragraphs
    // selected each keeps its other settings: dragging the left marker moves
    // every paragraph's left edge and leaves its own first-line offset alone.
    NSDictionary *change = [kind isEqual:@"first"] ? @{@"firstIndent":@(lround((first-left)*20))}
        : [kind isEqual:@"left"] ? @{@"indent":@(lround(left*20))} : @{@"rightIndent":@(lround(right*20))};
    NSMutableDictionary *request = [@{@"op":@"paragraph"} mutableCopy]; [request addEntriesFromDictionary:change];
    [self.controller command:request render:YES];
}
- (void)sendTabStops:(NSArray<NSNumber *> *)stops {
    NSMutableOrderedSet<NSNumber *> *unique = [NSMutableOrderedSet orderedSet];
    for (NSNumber *stop in [stops sortedArrayUsingSelector:@selector(compare:)]) if (stop.integerValue >= 1 && stop.integerValue <= 2880) [unique addObject:@(stop.integerValue)];
    if (unique.count > 32) { NSBeep(); return; }
    [self.controller command:@{@"op":@"page",@"tabs":[unique.array componentsJoinedByString:@","]} render:YES];
}
- (void)addTabStopAt:(CGFloat)points { [self sendTabStops:[[self tabStops] arrayByAddingObject:@(lround(points))]]; }
- (void)moveTabStop:(NSUInteger)index to:(CGFloat)points {
    NSMutableArray<NSNumber *> *stops = [[self tabStops] mutableCopy]; if (index >= stops.count) return;
    stops[index] = @(lround(points)); [self sendTabStops:stops];
}
- (void)removeTabStop:(NSUInteger)index {
    NSMutableArray<NSNumber *> *stops = [[self tabStops] mutableCopy]; if (index >= stops.count) return;
    [stops removeObjectAtIndex:index]; [self sendTabStops:stops];
}
// The mouse. Press a marker and drag it; click an empty place to add a tab
// stop; drag a tab stop off the ruler to remove it.
- (CGFloat)pointsAt:(NSEvent *)event { return ([self convertPoint:event.locationInWindow fromView:nil].x - [self originX]) / [self scale]; }
- (void)mouseDown:(NSEvent *)event {
    NSPoint at = [self convertPoint:event.locationInWindow fromView:nil];
    CGFloat points = [self pointsAt:event], reach = 6.0/[self scale];
    self.dragKind = nil;
    BOOL top = at.y < self.bounds.size.height/2;
    if (top && fabs(points-[self markerPoints:@"first"]) <= reach) self.dragKind = @"first";
    else if (!top && fabs(points-[self markerPoints:@"left"]) <= reach) self.dragKind = @"left";
    else if (!top && fabs(points-[self markerPoints:@"right"]) <= reach) self.dragKind = @"right";
    else if (fabs(points-[self markerPoints:@"first"]) <= reach) self.dragKind = @"first";
    else {
        NSArray<NSNumber *> *stops = [self tabStops];
        for (NSUInteger i = 0; i < stops.count; i++) if (fabs(points-stops[i].doubleValue) <= reach) { self.dragKind = @"tab"; self.dragIndex = i; }
        if (!self.dragKind) { if (points >= 1 && points <= [self textWidth]) [self addTabStopAt:points]; return; }
    }
    self.dragPoints = points;
}
- (void)mouseDragged:(NSEvent *)event {
    if (!self.dragKind) return;
    self.dragPoints = MAX(0,MIN([self pointsAt:event],[self textWidth])); self.needsDisplay = YES;
}
- (void)mouseUp:(NSEvent *)event {
    NSString *kind = self.dragKind; if (!kind) return;
    self.dragKind = nil;
    NSPoint at = [self convertPoint:event.locationInWindow fromView:nil];
    if ([kind isEqual:@"tab"]) {
        if (at.y < -20 || at.y > self.bounds.size.height + 20) [self removeTabStop:self.dragIndex];
        else [self moveTabStop:self.dragIndex to:self.dragPoints];
    } else [self setIndent:kind points:self.dragPoints];
    self.needsDisplay = YES;
}
@end

@implementation LWController (Interface)
// The four counts, for the whole document: words, characters, paragraphs, pages.
- (NSArray<NSNumber *> *)documentCounts {
    NSString *text = self.textView.string ?: @"";
    return @[@(LWCountWords(text)),@([self.state[@"characters"] unsignedIntegerValue]),@(LWCountParagraphs(text)),@(MAX(self.pageCount,(NSUInteger)1))];
}
- (NSString *)countSummary {
    NSArray *units = @[@"word",@"character",@"paragraph",@"page"];
    NSInteger kind = MAX(0,MIN(3,self.countKind));
    NSArray<NSNumber *> *counts = [self documentCounts];
    NSString *whole = LWPlural(counts[kind].unsignedIntegerValue,units[kind]);
    NSUInteger first = [self.state[@"first"] unsignedIntegerValue], last = [self.state[@"last"] unsignedIntegerValue];
    if (last <= first || kind == 3) return whole;
    NSString *text = self.textView.string ?: @"";
    NSUInteger a = LWUTF16Index(text,first), b = LWUTF16Index(text,last);
    if (b <= a || b > text.length) return whole;
    NSString *selected = [text substringWithRange:NSMakeRange(a,b-a)];
    NSUInteger part = kind == 0 ? LWCountWords(selected) : kind == 1 ? last-first : LWCountParagraphs(selected);
    return [NSString stringWithFormat:@"%lu of %@ selected",(unsigned long)part,whole];
}
// Pages come from the same layout that printing uses. It is recomputed a
// moment after the last change rather than on every keystroke.
- (void)schedulePageCount {
    if (!NSApp.running) return;
    [self.pageTimer invalidate];
    __weak LWController *weakSelf = self;
    self.pageTimer = [NSTimer scheduledTimerWithTimeInterval:0.7 repeats:NO block:^(NSTimer *timer){
        LWController *me = weakSelf; if (!me || !me.state) return;
        NSData *data = LWCreatePDF(me.state,NULL);
        NSUInteger pages = data ? [[PDFDocument alloc] initWithData:data].pageCount : 0;
        if (pages && pages != me.pageCount) { me.pageCount = pages; [me refreshCountOnly]; }
    }];
}
- (void)refreshCountOnly {
    NSString *line = self.status.stringValue;
    NSRange dot = [line rangeOfString:@"   ·   "];
    if (dot.location != NSNotFound) self.status.stringValue = [[self countSummary] stringByAppendingString:[line substringFromIndex:dot.location]];
}
- (void)chooseCount:(NSMenuItem *)sender { self.countKind = sender.tag; [self updateStatus]; }
- (void)showCountMenu:(id)sender {
    NSMenu *menu = [NSMenu new];
    NSArray *units = @[@"word",@"character",@"paragraph",@"page"];
    NSArray<NSNumber *> *counts = [self documentCounts];
    for (NSInteger i = 0; i < 4; i++) {
        NSMenuItem *item = [menu addItemWithTitle:LWPlural(counts[i].unsignedIntegerValue,units[i]) action:@selector(chooseCount:) keyEquivalent:@""];
        item.target = self; item.tag = i; item.state = i == self.countKind ? NSControlStateValueOn : NSControlStateValueOff;
    }
    [menu popUpMenuPositioningItem:nil atLocation:NSMakePoint(0,self.status.bounds.size.height+4) inView:self.status];
}
// Zoom scales the view only. Text wraps to the window at every zoom level.
- (void)setZoom:(CGFloat)zoom {
    zoom = MAX(0.5,MIN(4.0,zoom));
    self.scrollView.magnification = zoom;
    NSSize visible = self.scrollView.contentView.bounds.size;
    self.textView.minSize = NSMakeSize(0,visible.height);
    [self.textView setFrameSize:NSMakeSize(MAX(120,visible.width),visible.height)];
    [self.textView sizeToFit];
    [self.textView setFrameOrigin:NSZeroPoint];
    // Magnifying scrolls about the centre of the view; return to the text.
    NSClipView *clip = self.scrollView.contentView;
    [clip scrollToPoint:[clip constrainBoundsRect:clip.bounds].origin];
    [self.scrollView reflectScrolledClipView:clip];
    [self.textView scrollRangeToVisible:self.textView.selectedRange];
    [self updateStatus];
}
- (void)zoomIn:(id)sender { [self setZoom:self.scrollView.magnification*1.25]; }
- (void)zoomOut:(id)sender { [self setZoom:self.scrollView.magnification/1.25]; }
- (void)zoomActual:(id)sender { [self setZoom:1]; }
- (void)toggleInvisibles:(id)sender {
    LWLayoutManager *layout = (LWLayoutManager *)self.textView.layoutManager;
    if (![layout isKindOfClass:LWLayoutManager.class]) return;
    layout.showInvisibles = !layout.showInvisibles;
    [self.textView setNeedsDisplay:YES];
}
- (void)toggleToolbar:(id)sender {
    BOOL hide = !self.toolbarView.hidden;
    self.toolbarView.hidden = hide;
    self.scrollTopWithTools.active = NO; self.scrollTopBare.active = NO;
    (hide ? self.scrollTopBare : self.scrollTopWithTools).active = YES;
}
// The Table menu. Every item is one command to the Lean engine, which finds
// the table and the cell from the cursor.
- (NSDictionary *)currentTable {
    NSUInteger at = [self.state[@"first"] unsignedIntegerValue];
    for (NSDictionary *m in self.state[@"annotations"])
        if ([m[@"kind"] isEqual:@"table"] && [m[@"first"] unsignedIntegerValue] <= at && at < [m[@"last"] unsignedIntegerValue]) return m;
    return nil;
}
- (BOOL)moveToTableCell:(NSInteger)direction {
    NSDictionary *table = [self currentTable]; if (!table) return NO;
    NSString *text = self.textView.string;
    NSUInteger first = LWUTF16Index(text,[table[@"first"] unsignedIntegerValue]), last = MIN(text.length,LWUTF16Index(text,[table[@"last"] unsignedIntegerValue]));
    NSUInteger caret = MIN(text.length,LWUTF16Index(text,[self.state[@"first"] unsignedIntegerValue]));
    NSRange cell = [text paragraphRangeForRange:NSMakeRange(caret,0)];
    if (direction > 0) {
        if (NSMaxRange(cell) >= last) return YES;                      // already in the last cell: stay
        cell = [text paragraphRangeForRange:NSMakeRange(NSMaxRange(cell),0)];
    } else {
        if (cell.location <= first) return YES;                        // already in the first cell: stay
        cell = [text paragraphRangeForRange:NSMakeRange(cell.location-1,0)];
    }
    // The cell's contents, without the paragraph end that closes it.
    NSUInteger end = NSMaxRange(cell);
    if (end > cell.location && [text characterAtIndex:end-1] == '\n') end--;
    [self command:@{@"op":@"select",@"first":@(LWScalarIndex(text,cell.location)),@"last":@(LWScalarIndex(text,end))} render:YES];
    return YES;
}
- (BOOL)table:(NSString *)action settings:(NSDictionary *)settings {
    [self syncSelection];
    NSMutableDictionary *request = [@{@"op":@"table",@"action":action} mutableCopy];
    [request addEntriesFromDictionary:settings ?: @{}];
    return [self command:request render:YES];
}
- (void)tableRowAbove:(id)sender { [self table:@"rowAbove" settings:nil]; }
- (void)tableRowBelow:(id)sender { [self table:@"rowBelow" settings:nil]; }
- (void)tableColumnLeft:(id)sender { [self table:@"columnLeft" settings:nil]; }
- (void)tableColumnRight:(id)sender { [self table:@"columnRight" settings:nil]; }
- (void)tableDeleteRow:(id)sender { [self table:@"deleteRow" settings:nil]; }
- (void)tableDeleteColumn:(id)sender { [self table:@"deleteColumn" settings:nil]; }
- (void)tableDelete:(id)sender { [self table:@"deleteTable" settings:nil]; }
- (void)tableMerge:(id)sender { [self table:@"merge" settings:nil]; }
- (void)tableSplit:(id)sender { [self table:@"split" settings:nil]; }
- (NSArray<NSString *> *)tableSettingParts {
    NSDictionary *table = [self currentTable];
    NSArray<NSString *> *parts = [table[@"options"] isKindOfClass:NSString.class] ? [table[@"options"] componentsSeparatedByString:@";"] : @[];
    return parts.count == 4 ? parts : @[@"0",@"1",@"",@""];
}
- (void)tableHeaderRows:(id)sender {
    [self syncSelection]; if (![self currentTable]) return;
    NSArray *v = [self ask:@"Header rows" labels:@[@"Rows repeated at the top of each printed page (0 for none)"] values:@[[self tableSettingParts][0]]]; if (!v) return;
    [self table:@"set" settings:@{@"header":@(MAX(0,[v[0] integerValue]))}];
}
- (void)tableBorder:(id)sender {
    [self syncSelection]; if (![self currentTable]) return;
    NSArray *v = [self ask:@"Table borders" labels:@[@"Border width in points (0 to 8; 0 for none)"] values:@[[self tableSettingParts][1]]]; if (!v) return;
    [self table:@"set" settings:@{@"border":@(MAX(0,[v[0] integerValue]))}];
}
- (void)tableColumnWidths:(id)sender {
    [self syncSelection]; NSDictionary *table = [self currentTable]; if (!table) return;
    NSString *now = [self tableSettingParts][2];
    if (!now.length) {
        NSMutableArray *equal = [NSMutableArray array];
        for (NSInteger i = 0; i < [table[@"level"] integerValue]; i++) [equal addObject:@"1"];
        now = [equal componentsJoinedByString:@","];
    }
    NSArray *v = [self ask:@"Column widths" labels:@[@"One number per column, separated by commas. 1,2 makes the second column twice as wide."] values:@[now]]; if (!v) return;
    [self table:@"set" settings:@{@"widths":[v[0] stringByReplacingOccurrencesOfString:@" " withString:@""]}];
}
- (void)tableBackground:(NSMenuItem *)sender {
    NSUInteger index = [LWHighlightNames() indexOfObject:sender.title];
    [self table:@"set" settings:@{@"background":@(index == NSNotFound ? 0 : index)}];
}
// Images that text flows round: make room for them and show them.
- (void)placeFloats {
    // The desktop-free tests use a stand-in that is not a real text view.
    if (self.placingFloats || ![self.textView isKindOfClass:NSTextView.class]) return;
    self.placingFloats = YES;
    for (NSView *view in [self.textView.subviews copy]) if ([view isKindOfClass:LWFloatView.class]) [view removeFromSuperview];
    NSArray<NSDictionary *> *placed = LWPlaceFloats(self.textView.layoutManager,self.textView.textContainer);
    NSPoint origin = self.textView.textContainerOrigin;
    for (NSDictionary *item in placed) {
        LWFloatView *view = [[LWFloatView alloc] initWithFrame:NSOffsetRect([item[@"rect"] rectValue],origin.x,origin.y)];
        view.image = item[@"image"]; view.imageScaling = NSImageScaleAxesIndependently;
        view.controller = self; view.anchor = [item[@"index"] unsignedIntegerValue];
        [self.textView addSubview:view];
    }
    self.floatWidth = self.textView.textContainer.containerSize.width;
    self.placingFloats = NO;
}
// The image the selection is on: the selected one, or the one just before or
// after the cursor.
- (NSDictionary *)selectedImage {
    [self syncSelection];
    NSUInteger first = [self.state[@"first"] unsignedIntegerValue], last = [self.state[@"last"] unsignedIntegerValue];
    NSDictionary *before = nil;
    for (NSDictionary *m in self.state[@"annotations"]) {
        if (![m[@"kind"] isEqual:@"image"]) continue;
        NSUInteger at = [m[@"first"] unsignedIntegerValue];
        if (at == first && last <= first+1) return m;
        if (first == last && at+1 == first) before = m;
    }
    return before;
}
- (NSArray<NSNumber *> *)imageOptions:(NSDictionary *)image {
    NSMutableArray<NSNumber *> *numbers = [@[@0,@0,@0,@0,@0,@0] mutableCopy];
    if ([image[@"options"] isKindOfClass:NSString.class]) {
        NSArray<NSString *> *parts = [image[@"options"] componentsSeparatedByString:@","];
        if (parts.count == 6) for (NSUInteger i = 0; i < 6; i++) numbers[i] = @(parts[i].integerValue);
    }
    return numbers;
}
- (void)setImage:(NSDictionary *)image options:(NSArray<NSNumber *> *)options {
    [self command:@{@"op":@"setImage",@"id":image[@"id"],@"options":[options componentsJoinedByString:@","]} render:YES];
}
- (void)rotateImageBy:(NSInteger)degrees {
    NSDictionary *image = [self selectedImage];
    if (!image) { [self showError:LWError(@"Click an image, or put the cursor next to it, first.")]; return; }
    NSMutableArray<NSNumber *> *options = [[self imageOptions:image] mutableCopy];
    options[0] = @((options[0].integerValue + degrees + 360) % 360);
    [self setImage:image options:options];
}
- (void)rotateImageRight:(id)sender { [self rotateImageBy:90]; }
- (void)rotateImageLeft:(id)sender { [self rotateImageBy:-90]; }
- (void)imageSettings:(id)sender {
    NSDictionary *image = [self selectedImage];
    if (!image) { [self showError:LWError(@"Click an image, or put the cursor next to it, first.")]; return; }
    NSArray<NSNumber *> *now = [self imageOptions:image];
    NSArray<NSString *> *wraps = @[@"none",@"left",@"right"];
    NSArray *v = [self ask:@"Image" labels:@[@"Caption / alt text",@"Width (points, 1–480)",@"Rotation (0, 90, 180 or 270)",@"Crop left (%)",@"Crop top (%)",@"Crop right (%)",@"Crop bottom (%)",@"Text wrap (none, left or right)"]
        values:@[image[@"text"]?:@"",[image[@"level"] stringValue],now[0].stringValue,now[1].stringValue,now[2].stringValue,now[3].stringValue,now[4].stringValue,wraps[MIN(2,now[5].unsignedIntegerValue)]]];
    if (!v) return;
    NSUInteger wrap = [wraps indexOfObject:[[v[7] lowercaseString] stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceCharacterSet]];
    if (wrap == NSNotFound) { [self showError:LWError(@"Text wrap must be none, left or right.")]; return; }
    for (NSUInteger i = 1; i < 7; i++) if ([v[i] integerValue] < 0) { [self showError:LWError(@"Use whole numbers that are not negative.")]; return; }
    NSString *options = [NSString stringWithFormat:@"%ld,%ld,%ld,%ld,%ld,%lu",(long)[v[2] integerValue],(long)[v[3] integerValue],(long)[v[4] integerValue],(long)[v[5] integerValue],(long)[v[6] integerValue],(unsigned long)wrap];
    [self command:@{@"op":@"setImage",@"id":image[@"id"],@"caption":v[0],@"width":@([v[1] integerValue]),@"options":options} render:YES];
}
- (void)toggleRuler:(id)sender {
    BOOL show = self.rulerView.hidden;
    self.rulerView.hidden = !show;
    // The ruler takes 24 points from the top of the text area.
    self.scrollTopWithTools.constant = show ? 36 : 12;
    self.scrollTopBare.constant = show ? 36 : 12;
    self.rulerView.needsDisplay = YES;
}
- (void)toggleStatusBar:(id)sender {
    BOOL hide = !self.status.hidden;
    self.status.hidden = hide;
    self.scrollBottomWithStatus.active = NO; self.scrollBottomBare.active = NO;
    (hide ? self.scrollBottomBare : self.scrollBottomWithStatus).active = YES;
}
// Indent by half an inch (36 points; the engine counts twentieths of a point).
- (void)shiftIndent:(NSInteger)delta {
    [self syncSelection];
    NSInteger indent = [self.state[@"typing"][@"indent"] integerValue] + delta;
    [self command:@{@"op":@"paragraph",@"indent":@(MAX(0,MIN(14400,indent)))} render:YES];
}
- (void)increaseIndent:(id)sender { [self shiftIndent:720]; }
- (void)decreaseIndent:(id)sender { [self shiftIndent:-720]; }
- (void)useSelectionForFind:(id)sender {
    NSRange range = self.textView.selectedRange;
    if (range.length == 0 || range.length > 1000) { NSBeep(); return; }
    [self showFind:nil];
    self.findField.stringValue = [self.textView.string substringWithRange:range];
}
// Revert reads the saved file again. It writes nothing, so the backup and
// fingerprint of the file on disk are left exactly as they were.
- (void)revertDocument:(id)sender {
    if (!self.fileURL) { NSBeep(); return; }
    if ([self.state[@"dirty"] boolValue] && !self.smokeMode) {
        NSAlert *alert = [NSAlert new];
        alert.messageText = [NSString stringWithFormat:@"Revert to the saved version of “%@”?",self.fileURL.lastPathComponent];
        alert.informativeText = @"Your unsaved changes will be lost. The file on disk is not changed.";
        [alert addButtonWithTitle:@"Revert"]; [alert addButtonWithTitle:@"Cancel"];
        if ([alert runModal] != NSAlertFirstButtonReturn) return;
    }
    NSError *error = nil;
    if (![self openURL:self.fileURL error:&error]) [self showError:error];
}
// Duplicate opens the current content in a new, unsaved window.
- (void)duplicateDocument:(id)sender {
    NSError *error = nil;
    NSDictionary *exported = [self.core send:@{@"op":@"exportNative"} error:&error];
    if (!exported) { [self showError:error]; return; }
    LWController *copy = [self.application newController];
    if (!copy) return;
    NSString *base = (self.fileURL.lastPathComponent.stringByDeletingPathExtension ?: self.untitledName);
    copy.untitledName = [base stringByAppendingString:@" copy"];
    if ([copy command:@{@"op":@"recoverNative",@"file":exported[@"file"]} render:YES]) [copy show];
}
- (void)saveFormatChanged:(NSPopUpButton *)sender {
    NSArray *formats = LWSaveFormats();
    NSInteger index = sender.indexOfSelectedItem;
    if (index < 0 || index >= (NSInteger)formats.count) return;
    UTType *type = [UTType typeWithFilenameExtension:formats[index][1]];
    NSSavePanel *panel = self.savePanel;
    if (!type || !panel) return;
    NSString *base = panel.nameFieldStringValue.stringByDeletingPathExtension;
    panel.allowedContentTypes = @[type];
    panel.nameFieldStringValue = [base stringByAppendingPathExtension:formats[index][1]];
}
- (NSView *)saveFormatAccessoryFor:(NSSavePanel *)panel {
    NSArray *formats = LWSaveFormats();
    NSView *view = [[NSView alloc] initWithFrame:NSMakeRect(0,0,460,44)];
    NSTextField *label = [NSTextField labelWithString:@"File Format:"];
    label.frame = NSMakeRect(20,12,90,20); label.alignment = NSTextAlignmentRight; [view addSubview:label];
    NSPopUpButton *popup = [[NSPopUpButton alloc] initWithFrame:NSMakeRect(116,8,320,26) pullsDown:NO];
    for (NSArray *format in formats) [popup addItemWithTitle:format[0]];
    NSString *current = self.fileURL.pathExtension.lowercaseString;
    NSUInteger chosen = 0;
    if (!current.length || !LWIsOfficeExtension(current) || [current isEqual:@"txt"]) {
        for (NSUInteger i = 0; i < formats.count; i++) if ([formats[i][1] isEqual:current]) chosen = i;
    }
    [popup selectItemAtIndex:chosen];
    popup.target = self; popup.action = @selector(saveFormatChanged:);
    [popup setAccessibilityLabel:@"File format"];
    [view addSubview:popup];
    self.savePanel = panel;
    UTType *type = [UTType typeWithFilenameExtension:formats[chosen][1]];
    if (type) panel.allowedContentTypes = @[type];
    NSString *base = self.fileURL.lastPathComponent.stringByDeletingPathExtension ?: self.untitledName;
    panel.nameFieldStringValue = [base stringByAppendingPathExtension:formats[chosen][1]];
    return view;
}
// Copy Style remembers the formatting at the cursor; Paste Style applies it
// to the selection and its paragraphs as one undoable engine command.
- (void)copyStyle:(id)sender {
    [self syncSelection];
    self.application.copiedStyle = [self.state[@"typing"] copy];
}
- (void)pasteStyle:(id)sender {
    NSDictionary *style = self.application.copiedStyle;
    if (!style) { NSBeep(); return; }
    [self syncSelection];
    NSMutableDictionary *command = [@{@"op":@"pasteStyle"} mutableCopy];
    for (NSString *key in @[@"font",@"size",@"color",@"colorSpace",@"bold",@"italic",@"underline",@"strike",@"position",@"highlight",@"alignment",@"indent",@"firstIndent",@"rightIndent",@"lineSpacing",@"lineMultiple",@"spaceBefore",@"spaceAfter"])
        if (style[key]) command[key] = style[key];
    [self command:command render:YES];
}
// Title, Heading 1 to 6 and Body. The engine sets the formatting and the
// heading mark together, so the outline and table of contents follow.
- (void)paragraphStyle:(id)sender {
    NSString *name = [sender isKindOfClass:NSPopUpButton.class] ? [(NSPopUpButton *)sender titleOfSelectedItem] : [sender title];
    [self syncSelection];
    [self command:@{@"op":@"paragraphStyle",@"name":name ?: @"Body"} render:YES];
    [self.window makeFirstResponder:self.textView];
}
// The style shown in the toolbar: the heading level at the cursor, else Body.
- (NSString *)currentParagraphStyle {
    NSUInteger at = [self.state[@"first"] unsignedIntegerValue];
    for (NSDictionary *mark in self.state[@"annotations"])
        if ([mark[@"kind"] isEqual:@"heading"] && [mark[@"first"] unsignedIntegerValue] <= at && at <= [mark[@"last"] unsignedIntegerValue])
            return [NSString stringWithFormat:@"Heading %@",mark[@"level"]];
    NSDictionary *typing = self.state[@"typing"];
    if ([typing[@"size"] integerValue] == 56 && [typing[@"bold"] boolValue] && [typing[@"alignment"] isEqual:@"center"]) return @"Title";
    return @"Body";
}
// Comment threads. A reply is a comment whose data names the comment it
// answers; a resolved comment has data "resolved". All of it is stored in the
// document by the Lean engine.
- (NSArray<NSDictionary *> *)commentThreads {
    NSMutableArray *threads = [NSMutableArray array];
    for (NSDictionary *mark in self.state[@"annotations"])
        if ([mark[@"kind"] isEqual:@"comment"] && ![mark[@"data"] hasPrefix:@"reply:"]) [threads addObject:mark];
    return threads;
}
- (NSString *)commentThreadText:(NSInteger)identifier {
    NSMutableString *text = [NSMutableString string];
    NSString *tag = [NSString stringWithFormat:@"reply:%ld",(long)identifier];
    for (NSDictionary *mark in self.state[@"annotations"]) {
        if (![mark[@"kind"] isEqual:@"comment"]) continue;
        if ([mark[@"id"] integerValue] == identifier && ![mark[@"data"] hasPrefix:@"reply:"]) {
            NSString *all = self.textView.string;
            NSUInteger a = LWUTF16Index(all,[mark[@"first"] unsignedIntegerValue]), b = LWUTF16Index(all,[mark[@"last"] unsignedIntegerValue]);
            NSString *on = b > a && b <= all.length ? [all substringWithRange:NSMakeRange(a,MIN(b-a,(NSUInteger)80))] : @"";
            [text appendFormat:@"On “%@”%@\n\n%@\n",on,[mark[@"data"] isEqual:@"resolved"] ? @"   — resolved" : @"",mark[@"text"]];
        } else if ([mark[@"data"] isEqual:tag]) [text appendFormat:@"\n↳ %@\n",mark[@"text"]];
    }
    return text;
}
- (void)commentChosen:(NSPopUpButton *)sender {
    self.commentChoice = sender.selectedItem.tag;
    self.commentThreadLabel.stringValue = [self commentThreadText:self.commentChoice];
}
- (void)showComments:(id)sender {
    while (YES) {
        NSArray<NSDictionary *> *threads = [self commentThreads];
        NSAlert *alert = [NSAlert new];
        alert.messageText = threads.count ? @"Comments" : @"There are no comments";
        if (!threads.count) { alert.informativeText = @"Select some text and choose Review > Add Comment."; [alert runModal]; return; }
        NSView *view = [[NSView alloc] initWithFrame:NSMakeRect(0,0,440,250)];
        NSPopUpButton *popup = [[NSPopUpButton alloc] initWithFrame:NSMakeRect(0,222,440,26) pullsDown:NO];
        BOOL found = NO;
        for (NSDictionary *thread in threads) {
            NSString *summary = [thread[@"text"] length] > 50 ? [[thread[@"text"] substringToIndex:50] stringByAppendingString:@"…"] : thread[@"text"];
            [popup addItemWithTitle:[NSString stringWithFormat:@"%@. %@%@",thread[@"id"],summary,[thread[@"data"] isEqual:@"resolved"] ? @" (resolved)" : @""]];
            popup.lastItem.tag = [thread[@"id"] integerValue];
            if (popup.lastItem.tag == self.commentChoice) { [popup selectItem:popup.lastItem]; found = YES; }
        }
        if (!found) { [popup selectItemAtIndex:0]; self.commentChoice = popup.selectedItem.tag; }
        popup.target = self; popup.action = @selector(commentChosen:); [popup setAccessibilityLabel:@"Comment"];
        [view addSubview:popup];
        NSTextField *thread = [NSTextField wrappingLabelWithString:[self commentThreadText:self.commentChoice]];
        thread.frame = NSMakeRect(0,40,440,174); thread.selectable = YES; self.commentThreadLabel = thread; [view addSubview:thread];
        NSTextField *reply = [[NSTextField alloc] initWithFrame:NSMakeRect(0,4,440,26)];
        reply.placeholderString = @"Type a reply, then choose Reply"; [reply setAccessibilityLabel:@"Reply"]; [view addSubview:reply];
        alert.accessoryView = view;
        [alert addButtonWithTitle:@"Reply"]; [alert addButtonWithTitle:@"Resolve / Reopen"]; [alert addButtonWithTitle:@"Delete Thread"]; [alert addButtonWithTitle:@"Done"];
        alert.window.initialFirstResponder = reply;
        NSModalResponse answer = [alert runModal];
        self.commentThreadLabel = nil;
        NSInteger identifier = self.commentChoice;
        if (answer == NSAlertFirstButtonReturn) {
            if (reply.stringValue.length) [self command:@{@"op":@"replyComment",@"id":@(identifier),@"text":reply.stringValue} render:YES]; else NSBeep();
        } else if (answer == NSAlertSecondButtonReturn) {
            BOOL resolved = NO;
            for (NSDictionary *mark in threads) if ([mark[@"id"] integerValue] == identifier) resolved = [mark[@"data"] isEqual:@"resolved"];
            [self command:@{@"op":@"resolveComment",@"id":@(identifier),@"resolved":@((BOOL)!resolved)} render:YES];
        } else if (answer == NSAlertThirdButtonReturn) {
            [self command:@{@"op":@"removeComment",@"id":@(identifier)} render:YES];
        } else return;
    }
}
// More character formatting. Each is one engine command and one Undo step.
- (void)setPosition:(NSInteger)position {
    [self syncSelection];
    NSInteger now = [self.state[@"typing"][@"position"] integerValue];
    [self command:@{@"op":@"setStyle",@"position":@(now == position ? 0 : position)} render:YES];
    [self.window makeFirstResponder:self.textView];
}
- (void)superscript:(id)sender { [self setPosition:1]; }
- (void)subscript:(id)sender { [self setPosition:2]; }
- (void)highlight:(NSMenuItem *)sender {
    NSUInteger index = [LWHighlightNames() indexOfObject:sender.title];
    if (index == NSNotFound) return;
    [self syncSelection];
    [self command:@{@"op":@"setStyle",@"highlight":@(index)} render:YES];
}
- (void)biggerText:(id)sender { [self syncSelection]; [self command:@{@"op":@"resize",@"bigger":@YES} render:YES]; }
- (void)smallerText:(id)sender { [self syncSelection]; [self command:@{@"op":@"resize",@"bigger":@NO} render:YES]; }
// Clear Formatting: back to the font and size new documents start with, no
// bold, italic, underline, strikethrough, raised or lowered text, colour or
// highlight. Paragraph settings (alignment, indents, spacing) are kept.
- (void)clearFormatting:(id)sender {
    [self syncSelection];
    NSDictionary *defaults = self.state[@"preferences"];
    [self command:@{@"op":@"setStyle",@"font":defaults[@"defaultFont"] ?: @"Helvetica",@"size":defaults[@"defaultSize"] ?: @24,
        @"bold":@NO,@"italic":@NO,@"underline":@NO,@"strike":@NO,@"position":@0,@"highlight":@0,@"color":@"auto"} render:YES];
}
- (void)addContextItemsToMenu:(NSMenu *)menu {
    NSMenuItem *(^add)(NSMenu *,NSString *,SEL) = ^NSMenuItem *(NSMenu *target,NSString *title,SEL action) {
        NSMenuItem *item = [target addItemWithTitle:title action:action keyEquivalent:@""]; item.target = self; return item;
    };
    [menu addItem:[NSMenuItem separatorItem]];
    NSMenu *font = [NSMenu new];
    add(font,@"Bold",@selector(bold:)); add(font,@"Italic",@selector(italic:)); add(font,@"Underline",@selector(underline:)); add(font,@"Strikethrough",@selector(strikethrough:));
    [font addItem:[NSMenuItem separatorItem]];
    add(font,@"Text Color…",@selector(chooseTextColor:)); add(font,@"Automatic Text Color",@selector(automaticTextColor:));
    [menu addItemWithTitle:@"Font" action:nil keyEquivalent:@""].submenu = font;
    NSMenu *paragraph = [NSMenu new];
    add(paragraph,@"Align Left",@selector(alignLeft:)); add(paragraph,@"Center",@selector(alignCenter:));
    add(paragraph,@"Align Right",@selector(alignRight:)); add(paragraph,@"Justify",@selector(alignJustified:));
    [paragraph addItem:[NSMenuItem separatorItem]];
    add(paragraph,@"Increase Indent",@selector(increaseIndent:)); add(paragraph,@"Decrease Indent",@selector(decreaseIndent:));
    add(paragraph,@"Paragraph…",@selector(paragraphOptions:));
    [menu addItemWithTitle:@"Paragraph" action:nil keyEquivalent:@""].submenu = paragraph;
    NSMenu *list = [NSMenu new];
    add(list,@"Bulleted List",@selector(bulletList:)); add(list,@"Numbered List",@selector(numberList:)); add(list,@"Remove List",@selector(removeList:));
    [menu addItemWithTitle:@"List" action:nil keyEquivalent:@""].submenu = list;
    [menu addItem:[NSMenuItem separatorItem]];
    add(menu,@"Link…",@selector(addLink:)); add(menu,@"Comment…",@selector(addComment:));
    // Commands for the table the cursor is in, and for the image beside it.
    [self syncSelection];
    if ([self currentTable]) {
        NSMenu *table = [NSMenu new];
        add(table,@"Insert Row Above",@selector(tableRowAbove:)); add(table,@"Insert Row Below",@selector(tableRowBelow:));
        add(table,@"Insert Column Left",@selector(tableColumnLeft:)); add(table,@"Insert Column Right",@selector(tableColumnRight:));
        [table addItem:[NSMenuItem separatorItem]];
        add(table,@"Delete Row",@selector(tableDeleteRow:)); add(table,@"Delete Column",@selector(tableDeleteColumn:)); add(table,@"Delete Table",@selector(tableDelete:));
        [table addItem:[NSMenuItem separatorItem]];
        add(table,@"Merge Cell with Next",@selector(tableMerge:)); add(table,@"Split Merged Cell",@selector(tableSplit:));
        [menu addItemWithTitle:@"Table" action:nil keyEquivalent:@""].submenu = table;
    }
    if ([self selectedImage]) {
        NSMenu *image = [NSMenu new];
        add(image,@"Crop, Rotate, Wrap…",@selector(imageSettings:));
        add(image,@"Rotate Right",@selector(rotateImageRight:)); add(image,@"Rotate Left",@selector(rotateImageLeft:));
        [menu addItemWithTitle:@"Image" action:nil keyEquivalent:@""].submenu = image;
    }
}
@end
