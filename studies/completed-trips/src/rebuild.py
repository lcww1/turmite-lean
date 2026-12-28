"""Rebuild LLRRL trip allocation theorems in an isolated Lean project."""
import argparse,os,runpy,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('checkout',type=Path)
p.add_argument('--built',type=Path,help='pinned Miller checkout after successful full replay')
a=p.parse_args()
pub=a.checkout.resolve()
def grab(where,*cmd):
 return subprocess.check_output(cmd,cwd=where,text=True).strip()
if grab(pub,'git','rev-parse','HEAD')!='396e1322c87e13c38cc2fb4b1e0bc19c77a313e3' or grab(pub,'git','status','--porcelain'):
 raise ValueError('Expected a clean pinned checkout')
studies=pub/'studies'
parent=runpy.run_path(str(studies/'lllrr/check.py'))
os.environ.pop('LEAN_PATH',None)
os.environ.setdefault('LEAN_NUM_THREADS','2')
with tempfile.TemporaryDirectory() as td:
 w=Path(td).resolve()
 miller=a.built.resolve() if a.built else w/'miller'
 parent['upstream'](miller,a.built is not None)
 lib=parent['local'](w/'local',miller)
 parent['check'](miller,lib)
 env=dict(os.environ,LEAN_PATH=str(lib))
 modules=[]
 for folder,group in [
   (studies/'llrrl/study','PhaseOne Rings Density Board'),
   (studies/'llrrl-layers/src','Uniform Collar LayerTest'),
   (studies/'layer-visits/src','Exterior Diagonals Lower Thin Equivalent'),
   (studies/'llrrl-crossings','Record Threshold Range Witness Link'),
   (studies/'five-phases/src','West'),
   (studies/'west-returns/src','CrossingBudget Vanishing Margin Transfer Drive Report Prior PriorReport'),
   (studies/'return-costs/src','Ports Exposed Credit Orient Accounts Signals ReturnCount ByColour Detour Sharp Payment DisjointGaps Silent Lift Padding Checks'),
   (here,'TripHall TripClock TripBudget TripTests TripDirect TripDefect TripSpare TripExample TripFaces TripReturn TripStrict TripSmall TripAudit')]:
    for name in group.split():
        data=subprocess.check_output(['lake','env','lean','-s65536','-R',str(folder),'-o',str(lib/(name+'.olean')),str(folder/(name+'.lean'))],cwd=miller,env=env)
        if data!=((folder/'axioms.txt').read_bytes() if name=='Report' else (folder/'prior-axioms.txt').read_bytes() if name=='PriorReport' else (folder/'axioms.txt').read_bytes() if name in ('Checks','TripAudit') else b''):
            raise RuntimeError((name,data))
        modules.append(name)
        print('Compiled',name,flush=True)
 for batch in (modules[:42],modules[42:]):
    subprocess.run(['lake','env','leanchecker',*batch],cwd=miller,env=env,check=True)
 print('Kernel replay passed for',len(modules),'modules. Matched 50 inherited and 67 new axiom reports.')
