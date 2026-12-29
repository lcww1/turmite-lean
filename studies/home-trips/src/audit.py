"""Audit the packaged files against the published 6T study. No new simulations."""
from pathlib import Path
import sys,subprocess,hashlib,gzip,csv,re,collections
if not __debug__:raise RuntimeError("assertions required")
D=Path(__file__).resolve().parents[1];E=D/'evidence'
pub=Path(sys.argv[1]).resolve()
rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=pub,text=True).strip()
assert rev=='79ce03a8a623b609d3919b1468cee03a8a09990c' and not subprocess.check_output(['git','status','--porcelain'],cwd=pub)
def run(code,*args):
 print('Checking',code,flush=True)
 subprocess.run([sys.executable,'-B',str(D/'src'/code),*args],check=True,cwd=D)
def rows(path):
 with path.open() as f:return list(csv.DictReader(f))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def assets():
 assert digest(E/'height-tests.txt')==(E/'height-freeze.txt').read_text().splitlines()[-1].split()[0]
 old=pub/'studies/completed-trips/evidence'
 files=[old/'test'/n for n in ('leaders.csv.gz','pairs.csv.gz','test.end')]+[old/'lrrll/end.bin']
 for p in files:assert digest(p) in (E/'forecast.txt').read_text()
 assert digest(E/'test/test.end') in (E/'six/freeze.txt').read_text()
 assert '88 modules' in (D/'kernel.txt').read_text()
 assert (D/'src/axioms.txt').read_text().count('depends on axioms')==121
def profile():
 for d in ['test','six']:
    flags=['--six'] if d=='six' else []
    run('heights.py',*flags)
    run('bands.py',*flags)
    x=rows(E/d/'bands.csv')
    for p in [0,1]:
        selected=[a for a in x if int(a['shift'])==p]
        sealed=[int(a['k']) for a in selected if int(a['stopByMove'])>0]
        assert sealed==list(range(1,1+max(sealed)))
        print(d,'shift',p,'permanently covered through',max(sealed),'total tests',sum(int(a['atRisk']) for a in selected),flush=True)
 with gzip.open(E/'test/plan.csv.gz','rt') as f,gzip.open(E/'six/plan.csv.gz','rt') as g:
    first=list(csv.DictReader(f));last=list(csv.DictReader(g))
    keep='first third shell x y homeFirst homeThird fx fy chosenHome'.split()
    assert all([a[k] for k in keep]==[b[k] for k in keep] for a,b in zip(first,last,strict=False)) and len(last)>=len(first)
    print('Preserved global greedy assignments',len(first),'added',len(last)-len(first),flush=True)
def lrrll():
 run('check25.py',pub)
 run('record.py',pub)
 run('survival.py',pub)
 run('golly_checks.py')
 derived=subprocess.check_output([sys.executable,'-B','src/next26.py',str(pub)],cwd=D)
 assert derived==(D/'forecast26.txt').read_bytes()
 m=E/'metal.txt'
 if m.is_file():
    a=(E/'lrrll/replay.txt').read_text().splitlines();b=m.read_text().splitlines()
    assert len(a)==len(b)==1397 and [s.split(' matched ')[0] for s in a]==[s.split(' matched ')[0] for s in b]
    print('Metal and Vulkan agree on all group summaries')
 if (E/'gollyfinal.txt').exists():
    g=(E/'gollyfinal.txt').read_text().splitlines()
    assert len(g)==1+len(rows(E/'endpoints.csv'))
    for s,a in zip(g,rows(E/'endpoints.csv')):
        assert s=='Golly RuleLoader 5.0 PASS {word} {from} {to} {nonzero}'.format(**a)
    print('Golly logs match',len(g)-1,'endpoint references')
assets()
run('small.py','--union')
for code in ('gpu_check','leaders','greedy','pairs','flags'):
 run(code+'.py',pub,'--extended')
run('density.py')
run('sixcheck.py')
profile()
lrrll()
print('Packaged-evidence audit passed')
