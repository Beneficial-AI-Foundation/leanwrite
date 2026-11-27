#!/usr/bin/env python3
"""Native format compatibility after renaming the production Lean modules."""
import json
from integration import Core, check, text

c = Core()
try:
    c.call('replace', first=0, last=0, text='Preserved café 😀')
    c.call('page', header='Kept header')
    c.call('select', first=0, last=9)
    c.call('annotate', kind='comment', text='Kept comment')
    native = c.call('exportNative')['file']
    check(native['format'] == 'LeanWrite', 'new native files use the LeanWrite format marker')
    legacy = dict(native, format='LeanWord')
    c.call('new')
    state = c.call('openNative', file=legacy)
    check(text(state) == 'Preserved café 😀' and c.call('exportNative')['file'] == native,
          'legacy native format preserves Unicode, page settings and annotations')
    before = c.call('state')
    rejected = c.raw(json.dumps({'op': 'openNative', 'file': dict(native, format='Unknown')}))
    check(not rejected['ok'] and c.call('state') == before,
          'unknown native format remains rejected without changing the document')
    print('All 3 rename compatibility checks passed.')
finally:
    c.close()
