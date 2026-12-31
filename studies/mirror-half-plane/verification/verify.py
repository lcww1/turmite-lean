"""Run from the project root under lake env. Give a new output directory as argument."""
from pathlib import Path
import os, json, subprocess, shutil, sys, hashlib, re
from audit import audit
from controls import controls

def main():
    if not __debug__: raise RuntimeError("Use Python without -O")
    src=Path(__file__).resolve().parent
    root=src.parent
    out=Path(sys.argv[1]).resolve()
    out.mkdir(parents=True,exist_ok=False)
    exporter=Path(os.environ['LEAN4EXPORT']).resolve(strict=True)
    checker=Path(os.environ['NANODA_BIN']).resolve(strict=True)
    lean=Path(shutil.which('lean')).resolve()
    env=dict(os.environ)
    env['LEAN_PATH']=os.pathsep.join([str(out),str(exporter.parents[1]/'lib/lean'),*[
        str(Path(p).resolve()) for p in env['LEAN_PATH'].split(os.pathsep) if p]])
    env.setdefault('LEAN_NUM_THREADS','2')
    assert 'version 4.34.1,' in subprocess.check_output([lean,'--version'],text=True)
    for line in (root/'INPUTS.sha256').read_text().splitlines():
        h,path=line.split('  ',1)
        assert hashlib.sha256((root/path).read_bytes()).hexdigest()==h,path
    with (out/'binaries.sha256').open('w') as hashes:
        for path in (lean,exporter,checker):
            print(hashlib.sha256(path.read_bytes()).hexdigest(),path.name,sep='  ',file=hashes)
    for name in ('strict.json','North.lean','roots.txt'): shutil.copyfile(src/name,out/name)
    entries=[line.split() for line in (root/'evidence/entries.txt').read_text().splitlines()]
    extra=re.findall(r'^(def|theorem) (\w+) ',(src/'North.lean').read_text(),re.M)
    roots=[n for t,n in entries]+['ReviewExample.'+n for t,n in extra]
    assert len(entries)==422 and len(extra)==9 and roots==(src/'roots.txt').read_text().splitlines()
    def run(cmd,stdout,stderr):
        print('Running',Path(cmd[0]).name,flush=True)
        with (out/stdout).open('wb') as a,(out/stderr).open('wb') as b:
            proc=subprocess.run(cmd,stdout=a,stderr=b,cwd=out,env=env)
        if proc.returncode or (out/stderr).stat().st_size:
            raise RuntimeError('See '+stdout+' and '+stderr)
    run([lean,'-o','North.olean','North.lean'],'north.log','north.err')
    assert (out/'north.log').read_bytes()==(src/'north.log').read_bytes()
    run([exporter,'MirrorProbability','Companion','GridComparison','North','--',*roots],
        'proofs.ndjson','export.err')
    (out/'statements.txt').write_text('')
    run([checker,'strict.json'],'nanoda.log','nanoda.err')
    rows=audit(out)
    for role,n in entries:
        assert rows[n][0]==('thm' if role in ('theorem','projection') else 'def'),n
    for role,n in extra:
        assert rows['ReviewExample.'+n][0]==('thm' if role=='theorem' else 'def'),n
    summary=json.loads((out/'audit.json').read_text())
    reference=json.loads((src/'audit.json').read_text())
    for key in ['axioms','requested','closure','bodies','kinds','principal']:
        assert summary[key]==reference[key],key
    print('Export SHA-256',summary['sha256'],'same bytes as reference:',summary['sha256']==reference['sha256'],flush=True)
    controls(out,str(checker))
    print('All checks passed. Three negative controls rejected as expected.')
if __name__=='__main__': main()

