"""Run with the pinned Lean toolchain, after building the 9626323 study.
Usage: python3 -B checks/replay.py /absolute/assembled /new/replay-dir [--lean-only]
For the full independent replay set LEAN4EXPORT and NANODA_BIN to the two executables. Keep lean4export in its build tree.
"""
from pathlib import Path
import hashlib,re,subprocess,os,shutil,sys,json
from audit import audit
from controls import controls

def main():
    if not __debug__:raise RuntimeError("Run without -O")
    here=Path(__file__).resolve().parent
    project=Path(sys.argv[1]).resolve()
    out=Path(sys.argv[2]).resolve()
    lean_only = sys.argv[3:] == ['--lean-only']
    if not lean_only and sys.argv[3:]:raise ValueError("Unexpected arguments")
    if not lean_only:
        exporter=Path(os.environ['LEAN4EXPORT']).resolve()
        nanoda=Path(os.environ['NANODA_BIN']).resolve()
    prefix=subprocess.check_output(['lean','--print-prefix'],cwd=project,text=True).strip()
    lean=Path(prefix)/'bin/lean'
    out.mkdir(parents=True,exist_ok=False)
    (out/'Paired').mkdir()
    env=dict(os.environ,LEAN_NUM_THREADS='2')
    base=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip()
    paths=[str(out)]
    if not lean_only: paths.append(str(exporter.parents[1]/'lib/lean'))
    paths += [str((project/entry).resolve()) for entry in base.split(os.pathsep) if entry]
    env['LEAN_PATH']=os.pathsep.join(paths)
    modules='Span Trace Geometry Mean Returns History Locked Corollaries'.split()
    src=here.parent/'Paired'
    assert {f.stem for f in src.glob('*.lean')}==set(modules)
    roots=[];roles={}
    for m in modules:
        text=(src/(m+'.lean')).read_text()
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',text)
        shutil.copyfile(src/(m+'.lean'),out/'Paired'/(m+'.lean'))
        for kind,name in re.findall(r'^(theorem|def|abbrev) ([\w.]+)',text,re.M):
            full='TurmiteLean.Redraw.Probability.'+('Ports.' if m=='Span' else 'Paired.')+name
            roots.append(full)
            roles[full]='thm' if kind=='theorem' else 'def'
    assert len(set(roots))==len(roots)
    (out/'roots.txt').write_text('\n'.join(roots)+'\n')
    (out/'Audit.lean').write_text('import Paired.Corollaries\n'+''.join('#print axioms '+n+'\n' for n in roots))
    shutil.copyfile(here/'strict.json',out/'strict.json')
    if not lean_only:
        (out/'binaries.sha256').write_text(''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.name}\n' for f in (lean,exporter,nanoda)))
    def run(cmd,log,err=None):
        print('Running',Path(cmd[0]).name,' '.join(map(str,cmd[1:4])),flush=True)
        with (out/log).open('wb') as f,(out/(err or log+'.err')).open('wb') as g:
            p=subprocess.run(cmd,cwd=out,env=env,stdout=f,stderr=g)
        if p.returncode or (out/(err or log+'.err')).stat().st_size:
            for name in (log,err or log+'.err'):
                if not name.endswith('.ndjson'):print((out/name).read_text()[-4000:])
            raise RuntimeError(log)
    for m in modules:
        run([lean,'-o','Paired/'+m+'.olean','Paired/'+m+'.lean'],m+'.log')
        assert not (out/(m+'.log')).stat().st_size,m
    run([lean,'Audit.lean'],'axioms.txt')
    lines=(out/'axioms.txt').read_text().replace(',\n ',', ').splitlines()
    assert len(lines)==len(roots)
    for n,line in zip(roots,lines):
        if line==repr(n)+" does not depend on any axioms":continue
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
        assert match and match[1]==n and set(match[2].split(', '))<={'Classical.choice','propext','Quot.sound'},line
    print('Axiom check passed for',len(roots),'declarations.',flush=True)
    env['LEAN_NUM_THREADS']='1'
    # leanchecker invokes lean by name outside the project's toolchain directory.
    env['PATH']=os.pathsep.join((str(lean.parent),env['PATH']))
    run([lean.with_name('leanchecker'),'-v','Paired'],'kernel.log')
    assert {l[10:] for l in (out/'kernel.log').read_text().splitlines() if l.startswith('replaying ')}=={'Paired.'+m for m in modules}
    print("Kernel replay passed for all eight modules.",flush=True)
    if lean_only:return
    env['LEAN_NUM_THREADS']='2'
    run([exporter,'Paired.Corollaries','--',*roots],'proofs.ndjson','export.err')
    (out/'statements.txt').write_text('')
    run([nanoda,'strict.json'],'nanoda.log','nanoda.err')
    print((out/'nanoda.log').read_text(),flush=True)
    rows=audit(out)
    for n in roots: assert rows[n][0]==roles[n],n
    controls(out,str(nanoda))
    print('All checks passed. All three negative controls were rejected.',flush=True)
if __name__=='__main__': main()
