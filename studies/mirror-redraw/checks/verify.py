"""Replay all numerical tables without writing to the study directory."""
from pathlib import Path
import tempfile, sys, os, subprocess, json, csv
from io import StringIO
from itertools import product

here=Path(__file__).resolve().parent
def require(b,msg):
    if not b: raise ValueError(msg)
def run(cmd,d):
    return subprocess.check_output(cmd,cwd=d,text=True)
def main():
    require(sys.flags.optimize==0,'Do not disable assertions')
    with tempfile.TemporaryDirectory(prefix='mirror-checks-') as tmp:
        d=Path(tmp)
        os.environ['TMPDIR']=tmp
        for n in ['redraw','paired','patterns']:
            print('Checking',n,flush=True)
            actual=json.loads(run([sys.executable,'-B',str(here/(n+'.py'))],d))
            require(actual==json.loads((here/(n+'.json')).read_text()),n)
        print('Checking the nine one-billion-step controls',flush=True)
        subprocess.run([os.getenv('CXX','c++'),'-std=c++17','-O3',str(here/'pilot.cpp'),'-o',str(d/'pilot')],check=True,cwd=d)
        text=run([str(d/'pilot')],d)
        require(text==(here/'pilot.csv').read_text(),'direct walk mismatch')
        rows=list(csv.DictReader(StringIO(text)))
        rules=('RRRRLL','RRLLRR','LLRRRR','RRRRRRLLRRLL','RRRRLLRRRRLL','RRRRRRRRLLLL','RRRRLLLLLL','RRLLRRLLLL','RRLLLL')
        require([(a['rule'],int(a['moves'])) for a in rows]==list(product(rules,(10**6,10**7,10**8,10**9))),'missing controls')
        require(all(sum(int(r[k]) for k in 'NESW')==int(r['home']) for r in rows),'home columns')
        print('All direct and randomised comparisons matched.')
if __name__=='__main__': main()

