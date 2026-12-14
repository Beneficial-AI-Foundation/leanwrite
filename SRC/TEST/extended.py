#!/usr/bin/env python3
"""Behavioral checks across the compiled Lean JSON protocol."""
import copy
import json
import random
import time
from pathlib import Path
from integration import Core, check, text

c=Core()
def command(op, **kw): return c.call(op, **kw)
def rejected(op, **kw):
    before=command('exportNative')['file']
    result=c.raw(json.dumps(dict(op=op, **kw)))
    assert not result['ok'], result
    assert command('exportNative')['file']==before, 'failed command mutated the document'
    return True

state=command('page',header='Chapter header',width=595,height=842)
check(state['dirty'] and state['page']['width']==595,'page changes are undoable document content')
check(command('undo')['page']['width']==612,'undo page settings')
command('redo')
check(rejected('page',left=9999),'invalid margins rejected transactionally')
command('replace',first=0,last=0,text='Alpha 😀\nBeta\nGamma')
command('select',first=8,last=12)
state=command('annotate',kind='bookmark',text='beta')
bookmark=state['annotations'][0]['id']
command('select',first=8,last=12)
command('annotate',kind='comment',text='Check this sentence')
check(rejected('annotate',kind='bookmark',text='beta'),'duplicate bookmarks rejected')
state=command('replace',first=0,last=0,text='Prefix ')
check(state['annotations'][0]['first']==15 and state['annotations'][0]['last']==19,'Unicode annotation boundaries shift after insertion')
check(command('undo')['annotations'][0]['first']==8,'undo restores annotation anchors')
command('redo')
file=command('exportNative')['file']
command('new')
state=command('openNative',file=file)
check(not state['dirty'] and command('exportNative')['file']==file,'native reopen preserves page, comments, bookmarks and IDs')
check(rejected('export'),'RTF save refuses metadata loss')
check(rejected('exportODT'),'ODT save refuses unsupported structure')
for key,value in [('version',999),('nextId',1),('annotations',[dict(file['annotations'][0],last=100000)])]:
    broken=copy.deepcopy(file);broken[key]=value
    check(rejected('openNative',file=broken),'invalid native '+key+' leaves document unchanged')
command('removeAnnotation',id=bookmark)
check(command('undo')['annotations'][0]['id']==bookmark,'annotation deletion is undoable')
command('new')
command('replace',first=0,last=0,text='one two three')
command('tracking',enabled=True)
state=command('replace',first=4,last=7,text='TWO')
rid=state['revisions'][0]['id']
check(text(state)=='one TWO three' and len(state['revisions'])==1,'track replacement retains revision')
check(rejected('replace',first=5,last=6,text='x'),'overlapping edits are refused until review')
state=command('replace',first=13,last=13,text='!')
check(len(state['revisions'])==2,'nonoverlapping tracked edits coexist')
state=command('review',id=rid,accept=False)
check(text(state)=='one two three!' and len(state['revisions'])==1,'reject replacement preserves unrelated change')
state=command('undo')
check(text(state)=='one TWO three!' and len(state['revisions'])==2,'undo rejection restores revision and content')
command('review',id=rid,accept=True)
check(text(command('state'))=='one TWO three!','accept keeps current text')
command('new');command('tracking',enabled=True)
for i,ch in enumerate('typing'): command('replace',first=i,last=i,text=ch)
state=command('state')
check(text(state)=='typing' and len(state['revisions'])==6,'adjacent tracked keystrokes remain editable')
for r in reversed(state['revisions']): command('review',id=r['id'],accept=False)
check(text(command('state'))=='','reject adjacent insertions in reverse order')
command('new');command('replace',first=0,last=0,text='hello world')
command('select',first=0,last=5);command('annotate',kind='heading',level=1)
check(command('state')['outline'][0]['text']=='hello','outline derives heading text')
command('select',first=11,last=11);command('insertTOC')
check('Contents\nhello\n' in text(command('state')),'contents generated from heading metadata')
command('new');command('replace',first=0,last=0,text='Sample')
command('defineStyle',name='Emphasis',paragraph=False,patch={'bold':True,'size':30})
command('select',first=0,last=6);state=command('applyNamedStyle',name='Emphasis')
check(state['runs'][0]['style']['bold'] and state['runs'][0]['style']['size']==30,'named preset applies formatting')
check(not command('undo')['runs'][0]['style']['bold'],'named preset application is one undo step')
command('redo');command('defineStyle',name='Emphasis',paragraph=False,patch={'bold':False,'size':40})
check(command('state')['runs'][0]['style']['size']==40,'redefining linked style updates its uses')
command('new');command('replace',first=0,last=0,text='Alpha title\nBody\n')
command('select',first=0,last=11);command('annotate',kind='heading',level=1)
command('annotate',kind='bookmark',text='title')
command('select',first=17,last=17);command('insertTOC')
end=command('state')['characters'];command('select',first=end,last=end);command('insertReference',target='title')
command('replace',first=1,last=2,text='X')
state=command('updateFields')
check(text(state).count('AXpha title')==3,'contents and cross-reference fields update from changed source')
command('undo');check('Alpha title' in text(command('state')),'updating all fields is one undo step')
command('new');command('insertTable',rows=2,columns=3)
state=command('state');check(state['annotations'][0]['kind']=='table' and text(state).count('Cell ')==6,'table has six editable cells')
check(rejected('insertTable',rows=101,columns=1),'oversized table rejected')
command('new');command('replace',first=0,last=0,text='ab');command('select',first=2,last=2)
state=command('insertTable',rows=1,columns=2)
check(text(state)=='ab\nCell 1,1\nCell 1,2\n' and state['annotations'][0]['first']==3 and state['first']==3,'a table asked for at the end of a line starts a new paragraph')
state=command('undo');check(text(state)=='ab','that table and its paragraph break are one undo step')
command('select',first=1,last=1);state=command('insertTable',rows=1,columns=1)
check(text(state)=='a\nCell 1,1\nb' and state['annotations'][0]['first']==2 and state['annotations'][0]['last']==11,'a table asked for inside a line splits the line')
command('new');command('replace',first=0,last=0,text='a\fb')
rtf=command('export')['rtf'];check('\\page ' in rtf,'explicit page break writes standard RTF control')
check(text(command('open',rtf=rtf))=='a\fb','RTF page break round trip')
# Seeded annotation-boundary reference: edits wholly before a mark shift by delta.
rng=random.Random(71118)
for _ in range(75):
    command('new');command('replace',first=0,last=0,text='abcdefghij😀klmnop')
    command('select',first=10,last=15);command('annotate',kind='bookmark',text='anchor')
    a=rng.randrange(0,8);b=rng.randrange(a,9);added='X'*rng.randrange(0,7)
    state=command('replace',first=a,last=b,text=added);m=state['annotations'][0]
    assert (m['first'],m['last'])==(10+len(added)-(b-a),15+len(added)-(b-a))
check(True,'75 seeded annotation anchor edits match independent range arithmetic')
command('new');command('replace',first=0,last=0,text='Dear {{Name}}, {{Greeting}}!')
source=command('exportNative')['file']
files=command('mailMerge',records=[{'Name':'Ada','Greeting':'hello'},{'Name':'世界','Greeting':'{{Name}}'}])['files']
check(len(files)==2 and command('exportNative')['file']==source,'mail merge creates files without changing template')
check(rejected('mailMerge',records=[{'Name':'Missing greeting'}]),'missing merge fields reject the entire batch')
check(text(command('openNative',file=files[0]))=='Dear Ada, hello!','merge replaces fields across template text')
check(text(command('openNative',file=files[1]))=='Dear 世界, {{Name}}!','merge replacement values remain literal')
command('new');large='word '*18000
start=time.monotonic();command('replace',first=0,last=0,text=large);command('find',query='missing')
elapsed=time.monotonic()-start
check(elapsed<15,'90,000-character insert and search complete under 15 seconds')
Path('tmp/phase-work/benchmark.json').write_text(json.dumps({'characters':len(large),'insert_and_search_seconds':elapsed},indent=2)+'\n')
snapshot=command('exportNative')['file']
Path('tmp/phase-work/recovery-test.leanwrite').write_text(json.dumps(snapshot))
c.process.kill();c.process.wait(timeout=5)
c=Core();state=command('recoverNative',file=json.loads(Path('tmp/phase-work/recovery-test.leanwrite').read_text()))
check(state['dirty'] and command('exportNative')['file']==snapshot,'persisted recovery snapshot survives forced engine termination')
old=json.loads(Path('SRC/TEST/native_fixtures/version1.leanwrite').read_text());new=json.loads(Path('SRC/TEST/native_fixtures/version2.leanwrite').read_text())
def upgraded(value):
    # Files written before strikethrough, superscript/subscript and highlight
    # existed hold 15 values per formatting; they are read with those three
    # at their defaults. The list setting came later still. All are written
    # back with 19 values.
    if isinstance(value,dict): return {k:(v+[False,0,0,0] if k=='style' and isinstance(v,list) and len(v)==15 else v+[0] if k=='style' and isinstance(v,list) and len(v)==18 else upgraded(v)) for k,v in value.items()}
    if isinstance(value,list): return [upgraded(v) for v in value]
    return value
earlier=new;new=upgraded(earlier)
# Tracked changes written before author and date were recorded get empty ones.
new['revisions']=[dict(r,author=r.get('author',''),date=r.get('date','')) for r in new['revisions']]
# Page settings written before tab stops existed are read as having none.
new['page']=dict(new['page'],tabs=new['page'].get('tabs'))
# Items written before images had rotation, crop and wrap settings get none.
new['annotations']=[dict(m,options=m.get('options')) for m in new['annotations']]
check(earlier!=new and command('openNative',file=earlier) and command('exportNative')['file']==new,'a file written before the newer formatting and revision details existed opens as the same document')
state=command('openNative',file=old);resaved=command('exportNative')['file']
check(old['version']==1 and 'rtf' in old and resaved==new and resaved['version']==2 and 'rtf' not in resaved,'a version 1 LeanWrite file opens and is saved as the same document in version 2')
state=command('openNative',file=resaved)
check(text(state)=='Alpha 😀 café\nBeta\nDelta' and not state['dirty'] and command('exportNative')['file']==resaved,'a version 2 LeanWrite file reopens to the identical file')
check(rejected('openNative',file=dict(resaved,runs=[{'text':'x','style':[True]}])) and rejected('openNative',file=dict(resaved,runs='x')),'malformed text runs are rejected')
# A run of typing with Track Changes on is one tracked change once stamped.
command('new');command('type',first=0,last=0,text='Start. End.');command('tracking',enabled=True)
for i,ch in enumerate('Inserted. '):
    command('type',first=7+i,last=7+i,text=ch);state=command('stampRevisions',author='Tester',date='2026-12-13 11:30')
check(len(state['revisions'])==1 and (state['revisions'][0]['first'],state['revisions'][0]['last'])==(7,17),'a run of tracked typing is one tracked change')
command('type',first=17,last=17,text='x');state=command('stampRevisions',author='Other',date='2026-12-13 11:31')
check(len(state['revisions'])==2,'typing by another author is a separate tracked change')
command('replace',first=0,last=1,text='');state=command('stampRevisions',author='Other',date='2026-12-13 11:32')
check(len(state['revisions'])==3,'a tracked deletion is never joined to typing')
state=command('review',id=state['revisions'][0]['id'],accept=False)
check(text(state)=='tart. xEnd.','rejecting the joined change removes the whole run')
command('new');command('tracking',enabled=True)
for i in range(1100):
    command('type',first=i,last=i,text='a');state=command('stampRevisions',author='Tester',date='d')
check(state['characters']==1100 and len(state['revisions'])==1,'more than 1000 tracked characters can be typed')
c.close()
print('Extended protocol checks passed.')
