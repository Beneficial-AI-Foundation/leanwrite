#!/usr/bin/env python3
"""Independent stdlib reader checks ODT packaging, XML text and style values."""
import zipfile
from pathlib import Path
import xml.etree.ElementTree as ET
p=Path('tmp/phase-work/native/exchange.odt')
ns={'office':'urn:oasis:names:tc:opendocument:xmlns:office:1.0','text':'urn:oasis:names:tc:opendocument:xmlns:text:1.0','style':'urn:oasis:names:tc:opendocument:xmlns:style:1.0','fo':'urn:oasis:names:tc:opendocument:xmlns:xsl-fo-compatible:1.0'}
with zipfile.ZipFile(p) as z:
    first=z.infolist()[0]
    assert first.filename=='mimetype' and first.compress_type==zipfile.ZIP_STORED and not first.extra
    assert z.read('mimetype')==b'application/vnd.oasis.opendocument.text'
    assert z.testzip() is None
    root=ET.fromstring(z.read('content.xml'))
    ET.fromstring(z.read('META-INF/manifest.xml'))
def content(n):
    result=n.text or ''
    for child in n:
        result+=(' ' if child.tag==f"{{{ns['text']}}}s" else '\t' if child.tag==f"{{{ns['text']}}}tab" else content(child))+(child.tail or '')
    return result
assert '\n'.join(content(n) for n in root.findall('.//text:p',ns))=='ODT café 世界\nBold words\n'
props=root.findall('.//style:text-properties',ns)
assert any(x.get(f"{{{ns['fo']}}}font-weight")=='bold' and x.get(f"{{{ns['fo']}}}font-size")=='14.5pt' and x.get(f"{{{ns['fo']}}}color")=='#123456' for x in props)
print('PASS: independent ZIP/XML reader verifies ODT text, bold, size, color and package layout')
