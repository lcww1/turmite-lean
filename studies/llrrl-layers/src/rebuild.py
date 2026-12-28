from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,os,runpy,hashlib,subprocess
here=Path(__file__).resolve().parent
pin="ba3cd0c4813e60fae2bbc3763b9fcbe2d9bc9513"
parser=argparse.ArgumentParser()
parser.add_argument('--baseline',type=Path)
parser.add_argument('--welsh',type=Path)
parser.add_argument('--built',type=Path)
opts=parser.parse_args()
os.environ.pop("LEAN_PATH",None)
os.environ.setdefault('LEAN_NUM_THREADS','4')
def run(w,*args,**kw):
    return subprocess.run(args,cwd=w,check=True,**kw)
def source(w,existing,key,directory):
    if existing:
        root=existing.resolve()
    else:
        root=w/directory
        run(w,'git','clone','--no-checkout','https://github.com/lcww1/turmite-lean.git',root)
        run(root,'git','checkout','--detach',key)
    if subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip()!=key or subprocess.check_output(['git','status','--porcelain'],cwd=root):
        raise ValueError("Expected clean checkout of "+key)
    return root
with TemporaryDirectory() as temp:
    w=Path(temp)
    base=source(w,opts.baseline,pin,'base')/'studies/llrrl'
    for line in (base/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split(maxsplit=1)
        if hashlib.sha256((base/name).read_bytes()).hexdigest()!=digest:
            raise ValueError(name)
    old=runpy.run_path(str(base/'study/verify_lean.py'))
    welsh=source(w,opts.welsh,old['WELSH'],'welsh')
    parent=runpy.run_path(str(welsh/'studies/lllrr/check.py'))
    if parent['PIN']!=old['MILLER']:raise ValueError("Unexpected Miller revision")
    miller=opts.built.resolve() if opts.built else w/'miller'
    parent['upstream'](miller,opts.built is not None)
    lib=parent['local'](w/'local',miller)
    parent['check'](miller,lib)
    env=dict(os.environ,LEAN_PATH=str(lib))
    modules=[]
    for folder,names in [(base/'study',['PhaseOne','Rings','Density','Board']), (here,['Uniform','Collar','LayerTest','Payments','ChecksP','Patch'])]:
        for name in names:
            report=run(miller,'lake','env','lean','-s65536','-R',str(folder),'-o',str(lib/(name+'.olean')),str(folder/(name+'.lean')),env=env,stdout=subprocess.PIPE).stdout
            print(report.decode(),end='',flush=True)
            if report!=((here/'axioms.txt').read_bytes() if name=='ChecksP' else (here/'patch-axioms.txt').read_bytes() if name=='Patch' else b''):
                raise RuntimeError("Unexpected output "+name)
            modules.append(name)
    run(miller,'lake','env','leanchecker',*modules,env=env)
    print('Kernel replay passed for '+', '.join(modules)+'. 21 axiom reports matched.')
