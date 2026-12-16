"""Compare both endpoints of both checkers by kernel conversion. Measure imports and proposals."""
from probe import *
def cross(n):
    modules=[f'{mode}{n}x{c}' for mode in 'QR'for c in (4096,8192)]
    header=''.join(f'import {m}\n'for m in modules)
    code=header+options+f'''open Lean Elab Command TurmiteLean.Highways.SingleRight.KernelMachine

private def checkGrid (id : Name) (a b : Expr) : CoreM Unit := do
  let t := mkConst @@Grid
  let eq := mkApp3 (mkConst @@Eq [.succ .zero]) t a b
  let pf := mkApp2 (mkConst @@Eq.refl [.succ .zero]) t a
  addDecl (.thmDecl {{ name := id, levelParams := [], type := eq, value := pf }})

run_cmd do
  liftCoreM do
    let ref := (← getConstInfo (Name.mkSimple "quick{n}x4096")).type.getAppArgs
    for c in [4096,8192] do
      let q := (← getConstInfo (Name.mkSimple s!"quick{n}x{{c}}")).type.getAppArgs
      let r := (← getConstInfo (Name.mkSimple s!"roll{n}x{{c}}" ++ Name.mkSimple "_tail")).type
      let it := r.getAppArgs[1]!.getAppArgs
      unless it[0]!.rawNatLit? == some {n-2} && it[1]!.rawNatLit? == some 65536 &&
             q[0]!.rawNatLit? == some {n-2} && q[1]!.rawNatLit? == some 65536 do
        throwError "wrong word or block length"
      checkGrid (Name.mkSimple s!"startQuick{n}x{{c}}") ref[2]! q[2]!
      checkGrid (Name.mkSimple s!"endQuick{n}x{{c}}") ref[3]! q[3]!
      checkGrid (Name.mkSimple s!"startRolling{n}x{{c}}") ref[2]! it[2]!
      checkGrid (Name.mkSimple s!"endRolling{n}x{{c}}") ref[3]! r.appArg!
'''.replace('@@',chr(96)*2)
    return build(f'Cross{n}',code,mode='conversion',n=n)
def imports(m):
    code=f'import {m}\nopen Lean Elab Command\nrun_cmd do\n  let names := (← getEnv).header.moduleNames\n  for name in names do\n    IO.println name\n'
    Path('Imports.lean').write_text(code)
    res=sp.check_output(['lean','-j1','Imports.lean'],text=True)
    Path('Imports-'+m+'.txt').write_text(res)
def measure_proposal(n,stride,nfiles):
    o,w=params[n]
    r=ledger[n]
    count=int(r['completed_rights'])
    tag=f'proposal-{n}-{stride}'
    out=Path(tag);out.mkdir(exist_ok=True)
    cmd=['../propose',tag,str(n),str(o),str(w),str(count),str(stride)]
    metrics=timeit(cmd,tag+'.log')
    assert Path(tag+'.log').read_text().split()[:4]==[r[k]for k in ['step','x','y','heading']]
    files=sorted(out.glob('*.txt')); assert len(files)==nfiles
    x=dict(n=n,stride=stride,command=cmd,metrics=metrics,files=len(files),bytes=sum(f.stat().st_size for f in files),
        sha256={f.name:hashlib.sha256(f.read_bytes()).hexdigest()for f in files})
    Path(tag+'.json').write_text(json.dumps(x,indent=2)+'\n')
    print(tag,metrics,x['bytes'],flush=True)
    for f in files:f.unlink()
    out.rmdir()
if __name__=='__main__':
    for n in (41,45):
        cross(n)
        imports(f'Seed{n}')
        measure_proposal(n,int(ledger[n]['completed_rights'])-65536,1)
        measure_proposal(n,983040,(int(ledger[n]['completed_rights'])-1)//983040)
    imports(src+'.QuickChunks')

