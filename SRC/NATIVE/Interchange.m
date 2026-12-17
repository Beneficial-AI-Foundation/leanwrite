#import "Interchange.h"
#import "Layout.h"
#include <zlib.h>

static void put16(NSMutableData *d,uint16_t n){uint8_t b[]={n&255,n>>8};[d appendBytes:b length:2];}
static void put32(NSMutableData *d,uint32_t n){put16(d,n&65535);put16(d,n>>16);}
static uint16_t get16(const uint8_t *p){return p[0]|(p[1]<<8);}
static uint32_t get32(const uint8_t *p){return get16(p)|((uint32_t)get16(p+2)<<16);}
BOOL LWWriteODT(NSURL *url, NSString *content, NSError **error){
    NSString *manifest=@"<?xml version=\"1.0\" encoding=\"UTF-8\"?><manifest:manifest xmlns:manifest=\"urn:oasis:names:tc:opendocument:xmlns:manifest:1.0\" manifest:version=\"1.3\"><manifest:file-entry manifest:full-path=\"/\" manifest:media-type=\"application/vnd.oasis.opendocument.text\" manifest:version=\"1.3\"/><manifest:file-entry manifest:full-path=\"content.xml\" manifest:media-type=\"text/xml\"/></manifest:manifest>";
    NSArray *names=@[@"mimetype",@"content.xml",@"META-INF/manifest.xml"];
    NSArray *values=@[@"application/vnd.oasis.opendocument.text",content,manifest];
    NSMutableData *zip=[NSMutableData data],*central=[NSMutableData data];
    for(NSUInteger i=0;i<names.count;i++){
        NSData *name=[names[i] dataUsingEncoding:NSUTF8StringEncoding],*data=[values[i] dataUsingEncoding:NSUTF8StringEncoding];
        uint32_t crc=(uint32_t)crc32(0,data.bytes,(uInt)data.length),offset=(uint32_t)zip.length;
        put32(zip,0x04034b50);put16(zip,20);put16(zip,0);put16(zip,0);put16(zip,0);put16(zip,33);put32(zip,crc);put32(zip,(uint32_t)data.length);put32(zip,(uint32_t)data.length);put16(zip,(uint16_t)name.length);put16(zip,0);[zip appendData:name];[zip appendData:data];
        put32(central,0x02014b50);put16(central,20);put16(central,20);put16(central,0);put16(central,0);put16(central,0);put16(central,33);put32(central,crc);put32(central,(uint32_t)data.length);put32(central,(uint32_t)data.length);put16(central,(uint16_t)name.length);put16(central,0);put16(central,0);put16(central,0);put16(central,0);put32(central,0);put32(central,offset);[central appendData:name];
    }
    uint32_t offset=(uint32_t)zip.length;[zip appendData:central];put32(zip,0x06054b50);put16(zip,0);put16(zip,0);put16(zip,3);put16(zip,3);put32(zip,(uint32_t)central.length);put32(zip,offset);put16(zip,0);
    if(zip.length>10000000){if(error)*error=LWError(@"ODT exceeds 10 MB.");return NO;}
    if(!LWBackupFile(url,error))return NO;
    return [zip writeToURL:url options:NSDataWritingAtomic error:error];
}
static NSDictionary *unzip(NSData *data,NSError **error){
    const uint8_t *p=data.bytes; NSUInteger size=data.length;
    NSMutableDictionary *files=[NSMutableDictionary dictionary];
    if(size<22)goto invalid;
    NSUInteger eocd=NSNotFound;
    for(NSUInteger i=size-22;;i--){if(get32(p+i)==0x06054b50 && i+22+get16(p+i+20)==size){eocd=i;break;}if(i==0 || size-i>65557)break;}
    if(eocd==NSNotFound)goto invalid;
    if(get16(p+eocd+4)||get16(p+eocd+6)||get16(p+eocd+8)!=get16(p+eocd+10))goto invalid;
    NSUInteger count=get16(p+eocd+10), pos=get32(p+eocd+16),end=pos+(NSUInteger)get32(p+eocd+12),total=0;
    if(count>128 || end>eocd)goto invalid;
    for(NSUInteger i=0;i<count;i++){
        if(pos+46>end || get32(p+pos)!=0x02014b50)goto invalid;
        uint16_t flags=get16(p+pos+8),method=get16(p+pos+10),nameLength=get16(p+pos+28),extra=get16(p+pos+30),comment=get16(p+pos+32);
        NSUInteger compressed=get32(p+pos+20),plain=get32(p+pos+24),local=get32(p+pos+42);
        uint32_t crc=get32(p+pos+16);
        if((flags&1)||!(method==0 || method==8)||pos+46+nameLength+extra+comment>end||local+30>size||get32(p+local)!=0x04034b50)goto invalid;
        NSString *name=[[NSString alloc] initWithBytes:p+pos+46 length:nameLength encoding:NSUTF8StringEncoding];
        if(!name || files[name] || [name hasPrefix:@"/"] || [[name pathComponents] containsObject:@".."])goto invalid;
        NSUInteger start=local+30+get16(p+local+26)+get16(p+local+28);
        if(start+compressed>size || plain>10000000 || total+plain>10000000)goto invalid;
        total+=plain;
        NSMutableData *value=[NSMutableData dataWithLength:plain];
        if(method==0){if(compressed!=plain)goto invalid;if(plain)memcpy(value.mutableBytes,p+start,plain);}
        else {
            z_stream stream={0};stream.next_in=(Bytef *)(p+start);stream.avail_in=(uInt)compressed;
            uint8_t empty; stream.next_out=plain?value.mutableBytes:&empty;stream.avail_out=(uInt)MAX(1,plain);
            if(inflateInit2(&stream,-MAX_WBITS)!=Z_OK)goto invalid;
            int result=inflate(&stream,Z_FINISH);inflateEnd(&stream);
            if(result!=Z_STREAM_END || stream.total_out!=plain || stream.total_in!=compressed)goto invalid;
        }
        if((uint32_t)crc32(0,value.bytes,(uInt)value.length)!=crc)goto invalid;
        files[name]=value;pos+=46+nameLength+extra+comment;
    }
    return files;
invalid:
    if(error)*error=LWError(@"Invalid, encrypted, oversized, or unsupported Office ZIP package.");return nil;
}
static NSString *canonical(NSXMLNode *node){
    NSDictionary *prefix=@{@"urn:oasis:names:tc:opendocument:xmlns:office:1.0":@"office",@"urn:oasis:names:tc:opendocument:xmlns:text:1.0":@"text",@"urn:oasis:names:tc:opendocument:xmlns:style:1.0":@"style",@"urn:oasis:names:tc:opendocument:xmlns:xsl-fo-compatible:1.0":@"fo"};
    NSString *p=prefix[node.URI?:@""];return p?[NSString stringWithFormat:@"%@:%@",p,node.localName]:[NSString stringWithFormat:@"{%@}%@",node.URI?:@"",node.localName];
}

BOOL LWSafeOfficeArchive(NSData *data,NSError **error){
    NSDictionary *files=unzip(data,error);if(!files)return NO;
    for(NSString *name in files){
        if(![@[@"xml",@"rels"] containsObject:name.pathExtension])continue;
        NSData *bytes=files[name];NSString *source=[[NSString alloc]initWithData:bytes encoding:NSUTF8StringEncoding];
        if(!source)source=[[NSString alloc]initWithData:bytes encoding:NSUTF16StringEncoding];
        // Cocoa's ODT writer emits this fixed legacy manifest declaration.
        // Permit only this exact local declaration; no arbitrary DTD or entities.
        if([name isEqual:@"META-INF/manifest.xml"])source=[source stringByReplacingOccurrencesOfString:@"<!DOCTYPE manifest:manifest PUBLIC \"-//OpenOffice.org//DTD Manifest 1.0//EN\" \"Manifest.dtd\">" withString:@""];
        if(!source || [source rangeOfString:@"<!DOCTYPE" options:NSCaseInsensitiveSearch].location!=NSNotFound || [source rangeOfString:@"<!ENTITY" options:NSCaseInsensitiveSearch].location!=NSNotFound){if(error)*error=LWError(@"Office XML with DTDs or entity declarations is not supported.");return NO;}
        NSXMLDocument *xml=[[NSXMLDocument alloc]initWithData:bytes options:NSXMLNodeLoadExternalEntitiesNever error:error];if(!xml)return NO;
        for(NSXMLElement *rel in [xml nodesForXPath:@"//*[local-name()='Relationship']" error:error]){
            NSString *target=[[rel attributeForName:@"Target"] stringValue]?:@"",*type=[[rel attributeForName:@"Type"] stringValue]?:@"";
            NSString *mode=[[rel attributeForName:@"TargetMode"] stringValue]?:@"";
            BOOL external=[mode caseInsensitiveCompare:@"External"]==NSOrderedSame;
            if((external || [target containsString:@"://"]) && ![type hasSuffix:@"/hyperlink"]){if(error)*error=LWError(@"Externally linked Office resources are not loaded. Embed them before importing.");return NO;}
        }
        for(NSXMLElement *node in [xml nodesForXPath:@"//*[local-name()='image' or local-name()='object']" error:error]){
            for(NSXMLNode *attr in node.attributes)if([attr.localName isEqual:@"href"] && ([attr.stringValue containsString:@":"] || [attr.stringValue hasPrefix:@"/"] || [[attr.stringValue pathComponents] containsObject:@".."])){
                if(error)*error=LWError(@"Externally linked OpenDocument resources are not loaded.");return NO;
            }
        }
    }return YES;
}
static id xmlNode(NSXMLNode *node,NSUInteger depth,NSUInteger *count,NSError **error){
    if(depth>64 || ++*count>200000){if(error)*error=LWError(@"ODT XML exceeds nesting or node limits.");return nil;}
    if(node.kind==NSXMLTextKind)return node.stringValue;
    if(node.kind!=NSXMLElementKind)return nil;
    NSXMLElement *element=(NSXMLElement *)node;
    NSMutableDictionary *attributes=[NSMutableDictionary dictionary];for(NSXMLNode *a in element.attributes)attributes[canonical(a)]=a.stringValue;
    NSMutableArray *children=[NSMutableArray array];
    for(NSXMLNode *child in element.children){
        if(child.kind==NSXMLCommentKind || child.kind==NSXMLProcessingInstructionKind)continue;
        if(child.kind==NSXMLTextKind && ![canonical(node) isEqual:@"text:p"] && ![canonical(node) isEqual:@"text:span"] && [child.stringValue stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceAndNewlineCharacterSet].length==0)continue;
        id value=xmlNode(child,depth+1,count,error);if(!value)return nil;[children addObject:value];
    }
    return @{@"tag":canonical(node),@"attrs":attributes,@"children":children};
}
NSDictionary *LWReadODT(NSURL *url,NSError **error){
    NSFileHandle *handle=[NSFileHandle fileHandleForReadingFromURL:url error:error];if(!handle)return nil;
    NSData *data=[handle readDataUpToLength:10000001 error:error];[handle closeAndReturnError:NULL];
    if(!data || data.length>10000000){if(error)*error=LWError(@"ODT files must be at most 10 MB.");return nil;}
    NSDictionary *files=unzip(data,error);if(!files)return nil;
    if(!files[@"mimetype"] || !files[@"content.xml"] || !files[@"META-INF/manifest.xml"]){if(error)*error=LWError(@"ODT package is missing a required entry.");return nil;}
    NSString *mime=[[NSString alloc] initWithData:files[@"mimetype"] encoding:NSUTF8StringEncoding];
    if(![mime isEqual:@"application/vnd.oasis.opendocument.text"] || !files[@"META-INF/manifest.xml"]){if(error)*error=LWError(@"Not an OpenDocument text package.");return nil;}
    // Reject separate styles, assets, scripts and other data rather than silently dropping them.
    for(NSString *name in files)if(![@[@"mimetype",@"content.xml",@"META-INF/manifest.xml",@"meta.xml"] containsObject:name]){if(error)*error=LWError([@"ODT profile does not yet support package entry: " stringByAppendingString:name]);return nil;}
    NSData *xml=files[@"content.xml"];NSString *source=[[NSString alloc] initWithData:xml encoding:NSUTF8StringEncoding];
    if(!source || [source rangeOfString:@"<!DOCTYPE" options:NSCaseInsensitiveSearch].location!=NSNotFound || [source rangeOfString:@"<!ENTITY" options:NSCaseInsensitiveSearch].location!=NSNotFound){if(error)*error=LWError(@"ODT XML must be UTF-8 without DTDs or entity declarations.");return nil;}
    NSXMLDocument *document=[[NSXMLDocument alloc] initWithData:xml options:NSXMLNodeLoadExternalEntitiesNever error:error];
    if(!document)return nil;NSUInteger count=0;return xmlNode(document.rootElement,0,&count,error);
}

NSDictionary<NSString *, NSData *> *LWOfficeFiles(NSData *data, NSError **error) { return unzip(data, error); }
