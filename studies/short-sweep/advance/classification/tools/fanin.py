"""Measure imports, full state joins and selected regular-size segments on n=23."""
from probe import *
n=23
r=ledger[n]
count=int(r['completed_rights'])
o,w=params[n]
stride=983040
blocks=(count+stride-1)//stride
selected=(0,blocks//2,blocks-2)
size=8192
segments=32
folder=Path('tail23')
def prepare():
    folder.mkdir(exist_ok=True)
    program=(root/'scripts/single_right_classification/finite.cpp').read_text()
    # Retain three ordinary checkpoints and the last 32 short segments.
    guard='(i>0 && i<count && i%stride==0)'
    new=f'''(i>0 && i<count && ((i%stride==0 && (i/stride=={selected[1]} || i/stride=={selected[2]})) ||
           (i>=count-{segments*size} && (count-i)%{size}==0)))'''
    label='to_string(i/stride)'
    replacement=f'to_string((i>=count-{segments*size})?((i-count+{segments*size})/{size}):i/stride)'
    assert program.count(guard)==1 and program.count(label)==1
    cpp=Path('tail.cpp')
    cpp.write_text(program.replace(guard,new).replace(label,replacement))
    sp.run(['c++','-std=c++17','-O3','tail.cpp','-o','tail'],check=True)
    cmd=['./tail',str(folder),str(n),str(o),str(w),str(count),str(stride)]
    times=timeit(cmd,'tail.log')
    assert Path('tail.log').read_text().split()[:4]==[r[k] for k in ['step','x','y','heading']]
    files=sorted(folder.glob('*.txt'))
    assert len(files)==segments+2
    metrics=dict(cmd=cmd,metrics=times,files=len(files),bytes=sum(f.stat().st_size for f in files),
                 labels={f.stem:hashlib.sha256(f.read_bytes()).hexdigest()for f in files})
    Path('tail.json').write_text(json.dumps(metrics,indent=2)+'\n')
    print('generated',times,metrics['bytes'],flush=True)
def part(i,regular=False):
    m=f'Part23x{i}' if not regular else f'Sample23x{i}'
    name=f'short{i}' if not regular else f'regular{i}'
    if Path(m+'.0.json').exists():
        assert json.loads(Path(m+'.0.json').read_text())['sha256']==hashlib.sha256(Path(m+'.olean').read_bytes()).hexdigest()
        return
    key=str(folder/f'{i}.txt') if i or not regular else ''
    run=stride if regular else size
    before=i*stride if regular else count-(segments-i)*size
    return build(m,f'import {src}.QuickChunks\n{options}#quick_part {name} 21 {o} "{key}" {size} {run}\n',
       mode='regular' if regular else 'tail',n=n,before=before,rights=run)
def fanin(k,trial,join):
    modules=[f'Part23x{i}'for i in range(k)]
    total=sum(Path(m+'.olean').stat().st_size for m in modules)
    header=''.join(f'import {m}\n'for m in modules) or f'import {src}.QuickChunks\n'
    marker='Join23x' if join else 'Import23x'
    name=marker+str(k)
    proof='' if not join else f'''open Lean Elab Command TurmiteLean.Highways.SingleRight.KernelMachine

run_cmd do
  liftCoreM do
    let part (i : Nat) := Name.mkSimple s!"short{{i}}"
    let mut proof := mkConst (part 0)
    let a := (← getConstInfo (part 0)).type.getAppArgs
    let m := mkRawNatLit 21
    let s := mkRawNatLit {size}
    let mut t := a[3]!
    for i in [1:{k}] do
      let b := (← getConstInfo (part i)).type.getAppArgs
      let p := mkAppN (mkConst @@Quick.join) #[m,mkRawNatLit (i*{size}),s,a[2]!,t,b[3]!,proof,mkConst (part i)]
      let goal := mkApp4 (mkConst @@Quick.Block) m (mkRawNatLit ((i+1)*{size})) a[2]! b[3]!
      let key := Name.mkSimple s!"chain{int(k)}x{{i}}"
      addDecl (.thmDecl {{ name := key, levelParams := [], type := goal, value := p }})
      t := b[3]!
      proof := mkConst key
'''.replace('@@',chr(96)*2)
    return build(name,header+options+proof,trial,n=n,mode='join' if join else 'import',count=k,imported=total)
if __name__=='__main__':
    if sys.argv[1]=='prepare':prepare()
    if sys.argv[1]=='fan':
        for i in range(segments):part(i)
        for t in range(3):
            for k in ([0,1,2,4,8,16,32] if t!=1 else [32,16,8,4,2,1,0]):
                fanin(k,t,False)
                if k>1:fanin(k,t,True)
    if sys.argv[1]=='regular':
        for i in selected:part(i,True)
