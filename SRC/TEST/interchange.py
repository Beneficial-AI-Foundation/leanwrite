#!/usr/bin/env python3
"""Exercise the new import boundary in the actual Lean-to-C executable."""
import json
from integration import Core, text, check

c = Core()
try:
    state = c.call('openInterchange', runs=[
        {'text': 'Hello café 😀\r\n', 'style': {'bold': True, 'font': 'Georgia'}},
        {'text': 'Second', 'style': {'alignment': 'right', 'spaceAfter': 120}},
    ])
    check(text(state) == 'Hello café 😀\nSecond' and not state['dirty'],
          'interchange normalizes newlines and counts Unicode scalars')
    check(state['runs'][0]['style']['bold'] and state['runs'][0]['style']['font'] == 'Georgia',
          'interchange retains validated inline formatting')
    check(state['runs'][-1]['style']['alignment'] == 'right',
          'interchange retains paragraph alignment')
    for runs, label in [
        ([{'text': 'x', 'style': {'bold': 1}}], 'numeric boolean'),
        ([{'text': 'x', 'style': {'size': 401}}], 'oversized font'),
        ([{'text': 'x', 'style': {'font': ''}}], 'empty font'),
        ([{'text': 'x', 'style': {'firstIndent': -1}}], 'negative first-line position'),
        ([{'text': 'x' * 10000001, 'style': {}}], 'oversized text'),
        ([{'text': 'x', 'style': {'color': 'red'}}], 'invalid color'),
        ([{'text': 10, 'style': {}}], 'non-string text'),
    ]:
        before = c.call('state')
        result = c.raw(json.dumps({'op': 'openInterchange', 'runs': runs}))
        check(not result['ok'] and c.call('state') == before,
              f'interchange rejects {label} without changing the document')
    state = c.call('openInterchange', runs=[])
    check(text(state) == '' and not state['canUndo'], 'empty imported file clears prior undo history')
    print('All 11 interchange protocol checks passed.')
finally:
    c.close()
