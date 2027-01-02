"""Replay one freshly assembled Lake project (see README). Python 3.9+, assertions required."""
from pathlib import Path
import os,sys,json,re,subprocess,hashlib,shutil
from audit import audit
from controls import controls
if not __debug__:raise ValueError('Do not use -O')
here=Path(__file__).resolve().parent
src=here.parent
project=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=False)
lean_only = sys.argv[3:] == ['--lean-only']
nano_only = sys.argv[3:] == ['--nanoda-only']
if not (lean_only or nano_only) and sys.argv[3:]:raise ValueError('Unexpected arguments')
if not lean_only:
    exporter=Path(os.environ['LEAN4EXPORT']).resolve()
    nano=Path(os.environ['NANODA_BIN']).resolve()
prefix=Path(subprocess.check_output(['lean','--print-prefix'],cwd=project,text=True).strip())
lean=prefix/'bin/lean'
env=dict(os.environ,LEAN_NUM_THREADS='2',PATH=str(lean.parent)+os.pathsep+os.environ['PATH'])
base=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=project,text=True).strip()
extra=[] if lean_only else [str(exporter.parents[1]/'lib/lean')]
env['LEAN_PATH']=os.pathsep.join(extra+[str((project/p).resolve()) for p in base.split(os.pathsep) if p])
modules=sorted((src/'ReturnLaw').glob('*.lean'))
assert modules and {f.name for f in modules}=={f.name for f in (project/'ReturnLaw').glob('*.lean')}
assert (src/'ReturnLaw.lean').read_bytes()==(project/'ReturnLaw.lean').read_bytes()
roots=[];role={}
for f in modules:
    assert f.read_bytes()==(project/'ReturnLaw'/f.name).read_bytes()
    s=f.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s)
    prefixName='Biased.'
    for kind,name in re.findall(r'^(theorem|def|abbrev|instance) ([\w.]+)',s,re.M):
        roots.append(prefixName+name)
        role[roots[-1]]='thm' if kind in ('theorem','instance') else 'def'
assert len(roots)==len(set(roots))>0
(out/'roots.txt').write_text('\n'.join(roots)+'\n')
(out/'Audit.lean').write_text('import ReturnLaw\n'+''.join('#print axioms '+n+'\n' for n in roots))
if not lean_only:
    (out/'binaries.sha256').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.name+'\n' for p in (lean,exporter,nano)))
cfg=json.loads((here/'strict.json').read_text())
cfg['pp_declars']=[n for n in roots if role[n]=='thm']
(out/'strict.json').write_text(json.dumps(cfg,indent=2)+'\n')
def run(cmd,log,err=None):
    print('Running '+Path(cmd[0]).name+' '+' '.join(map(str,cmd[1:4]))+chr(10),end='',flush=True)
    with (out/log).open('wb') as f,(out/(err or log+'.err')).open('wb') as g:
        p=subprocess.run(cmd,cwd=out,env=env,stdout=f,stderr=g)
    if p.returncode or (out/(err or log+'.err')).stat().st_size:
        for name in (log,err or log+'.err'):
            if not name.endswith('.ndjson'):print((out/name).read_text()[-2200:])
        raise RuntimeError(log)
run([lean,'Audit.lean'],'axioms.txt')
lines=(out/'axioms.txt').read_text().replace(',\n ',', ').splitlines()
assert len(lines)==len(roots)
for n,line in zip(roots,lines):
    if line==repr(n)+" does not depend on any axioms":continue
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
    assert m and m[1]==n and set(m[2].split(', '))<={'Classical.choice','propext','Quot.sound'},line
print('Axiom check passed for',len(roots),'declarations.',flush=True)
def replay_kernel():
    run([lean.with_name('leanchecker'),'-v','ReturnLaw'],'kernel.log')
    mods={l[10:] for l in (out/'kernel.log').read_text().splitlines() if l.startswith('replaying ')}
    assert mods-{'ReturnLaw'}>={'ReturnLaw.'+m.stem for m in modules},mods
    print('Kernel replay passed for',len(modules),'source modules.',flush=True)
if lean_only:
    replay_kernel()
    sys.exit(0)
from concurrent.futures import ThreadPoolExecutor
pool=ThreadPoolExecutor(max_workers=1)
if not nano_only:kernel=pool.submit(replay_kernel)
else:print("Nanoda mode after Lake build. Additional leanchecker replay not selected.",flush=True)
run([exporter,'ReturnLaw','--',*roots],'proofs.ndjson','export.err')
(out/'statements.txt').write_text('')
run([nano,'strict.json'],'nanoda.log','nanoda.err')
print((out/'nanoda.log').read_text(),flush=True)
rows=audit(out)
for n in roots:assert rows[n][0]==role[n],n
controls(out,str(nano))
print('All eight negative controls rejected.',flush=True)
if not nano_only:kernel.result()
pool.shutdown()
print('All selected checks passed.',flush=True)
