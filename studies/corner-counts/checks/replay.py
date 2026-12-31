"""Build the standalone companion study into a NEW directory. Python 3.9+."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent
proj = root/'project'
def check(p,msg):
    if not p:
        raise SystemExit(msg)

def manifest():
    sources = [p for p in proj.rglob('*') if p.is_file()]
    sources.extend([root/'replay.py',root/'generate.py'])
    return ''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(root))+'\n'
                   for p in sorted(sources))

def replay(work):
    check(work != root and root not in work.parents, 'Build outside this packet')
    check(manifest()==(root/'INPUTS.sha256').read_text(),'Project source hashes differ')
    work.mkdir()
    shutil.copytree(proj,work,dirs_exist_ok=True)
    for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','ELAN_TOOLCHAIN'):
        os.environ.pop(k,None)
    (work/'tmp').mkdir()
    os.environ['TMPDIR']=str(work/'tmp')
    def run(log,*cmd):
        print('Running',' '.join(cmd),flush=True)
        with (work/log).open('wb') as out:
            code=subprocess.call(cmd,stdout=out,stderr=subprocess.STDOUT,cwd=work)
        check(code==0,f'Failed, see {work/log}')
    run('version.txt','lean','--version')
    check('version 4.34.1,' in (work/'version.txt').read_text(),'Expected Lean 4.34.1')
    run('generate.log',sys.executable,'-B',str(root/'generate.py'))
    for path in (proj/'Corner').glob('*Run.lean'):
        check((work/'Corner'/path.name).read_bytes()==path.read_bytes(),'Generated checkpoint mismatch')
    for path in work.rglob('*.lean'):
        if path.name=='CornerEntries.lean':
            continue
        check(not re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat|trustCompiler|unsafe|extern|implemented_by|run_cmd)\b',path.read_text()),path)
    run('lake.log','lake','build','Corner')
    lib=work/'.lake/build/lib/lean'
    expected={str(f.relative_to(proj).with_suffix('')) for f in proj.rglob('*.lean') if f.name!='CornerEntries.lean'}
    got={str(f.relative_to(lib).with_suffix('')) for f in lib.rglob('*.olean')}
    check(expected==got and len(got)==52,'Unexpected module set')
    check('warning:' not in (work/'lake.log').read_text(),'Build warnings')
    run('entries.txt','lake','env','lean','CornerEntries.lean')
    rows=[r.split() for r in (work/'entries.txt').read_text().splitlines()]
    names=[n for _,n in rows]
    check(len(names)==len(set(names))==476 and sum(t=='theorem' for t,n in rows)==276,'Incomplete audit')
    for n in ('exactly296','exactly130','exactly201','sixAll','fourAll','atMost284','linear','upper','westForcesSouth'):
        check('TurmiteLean.EvenDilation.Corner.'+n in names, n+' missing')
    (work/'Audit.lean').write_text('import Corner\n'+''.join('#print axioms '+n+'\n' for n in names))
    run('axioms.txt','lake','env','lean','Audit.lean')
    reports=(work/'axioms.txt').read_text().splitlines()
    check(len(reports)==len(names),'Missing axiom reports')
    for n,r in zip(names,reports):
        if r==repr(n)+' does not depend on any axioms':
            continue
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",r)
        check(m and m[1]==n and set(m[2].split(', '))<={'propext','Classical.choice','Quot.sound'}, r)
    print('Axiom audit passed for',len(names),'declarations.',flush=True)
    run('kernel.log','lake','env','leanchecker','--fresh','-v','Corner')
    check('replaying Corner with --fresh' in (work/'kernel.log').read_text(),'No fresh replay marker')
    print('Fresh kernel replay of Corner and all imports passed.',flush=True)

if __name__=='__main__':
    check(len(sys.argv)==2,'usage: python3 -B replay.py NEW_DIRECTORY')
    replay(Path(sys.argv[1]).resolve())
