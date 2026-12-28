from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,os,runpy,hashlib,subprocess
here=Path(__file__).resolve().parent
pin="ba3cd0c4813e60fae2bbc3763b9fcbe2d9bc9513"
layerspin="ae3d984c256e2f212a5f98f4f8d6cce6f4e8f7fe"
parser=argparse.ArgumentParser()
parser.add_argument('--layers',type=Path)
parser.add_argument('--baseline',type=Path)
parser.add_argument('--welsh',type=Path)
parser.add_argument('--built',type=Path)
parser.add_argument('--visits',type=Path)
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
    prior=source(w,opts.visits,'06ca820b16e5e3e249bc2813984b2a5fb02cc5e0','visits')/'studies/layer-visits'
    for line in (prior/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split(maxsplit=1)
        if hashlib.sha256((prior/name).read_bytes()).hexdigest()!=digest:
            raise ValueError(name)
    base=source(w,opts.baseline,pin,'base')/'studies/llrrl'
    latest=source(w,opts.layers,layerspin,'layers')/'studies/llrrl-layers'
    for line in (latest/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split(maxsplit=1)
        if hashlib.sha256((latest/name).read_bytes()).hexdigest()!=digest:
            raise ValueError(name)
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
    for folder,names in [(base/'study',['PhaseOne','Rings','Density','Board']), (latest/'src',['Uniform','Collar','LayerTest','Payments','ChecksP','Patch']), (prior/'src','Exterior Diagonals Lower Thin Equivalent Gaps Energy Budget Relaxed ChecksNew'.split()), (here,'Outflow PhaseFlow ReverseFlow West ChecksFlow'.split())]:
        for name in names:
            report=run(miller,'lake','env','lean','-s65536','-R',str(folder),'-o',str(lib/(name+'.olean')),str(folder/(name+'.lean')),env=env,stdout=subprocess.PIPE).stdout
            print(report.decode(),end='',flush=True)
            if report!=((folder/'axioms.txt').read_bytes() if name=='ChecksP' else (folder/'patch-axioms.txt').read_bytes() if name=='Patch' else (folder/'axioms.txt').read_bytes() if name in ('ChecksNew','ChecksFlow') else b''):
                raise RuntimeError("Unexpected output "+name)
            modules.append(name)
    run(miller,'lake','env','leanchecker',*modules,env=env)
    print('Kernel replay passed for '+', '.join(modules)+'. 22 new and 51 prior axiom reports matched.')
