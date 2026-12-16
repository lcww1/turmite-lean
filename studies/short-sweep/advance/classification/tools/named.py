"""Keep each entry and endpoint in its own module and join through transparent names."""
from probe import *
def group(name,modules,proof,j,mode):
    code='import Grouping\n'+''.join(f'import {m}\n'for m in modules)+options+proof+'\n'
    return build(name,code,j,mode=mode,n=23,count=len(modules),
            imported=sum(Path(m+'.olean').stat().st_size for m in modules))
def prepare():
    build('Grouping',Path('Grouping.lean').read_text(),mode='tool')
    for i in range(32):
        m=f'Named23x{i}'
        if Path(m+'.0.json').exists():
            assert json.loads(Path(m+'.0.json').read_text())['sha256']==hashlib.sha256(Path(m+'.olean').read_bytes()).hexdigest()
            continue
        plain=Path(f'Part23x{i}.lean').read_text()
        code=plain.replace(src+'.QuickChunks','Grouping').replace(f'short{i}',f'raw{i}')+f'#quick_name via{i} raw{i}\n'
        build(m,code,mode='namedPart',n=23,rights=8192)
def measure():
    inputs=[f'Named23x{i}'for i in range(32)]
    for trial in range(3):
        for k in ([2,4,8,16,32]if trial!=1 else [32,16,8,4,2]):
            group('Via23x'+str(k),inputs[:k],f'#quick_group via23x{k} via 0 {k}',trial,'named')
    proof='''open Lean Elab Command
run_cmd do
  liftCoreM do
    let a := (← getConstInfo (Name.mkSimple "chain32x31")).type
    let b := (← getConstInfo (Name.mkSimple "via23x32")).type
    unless a.getAppArgs[1]!.rawNatLit? == some 262144 do throwError "wrong join length"
    let p := mkSort .zero
    let eq := mkApp3 (mkConst @@Eq [.succ .zero]) p a b
    let refl := mkApp2 (mkConst @@Eq.refl [.succ .zero]) p a
    addDecl (.thmDecl { name := Name.mkSimple "sameNamedBlock23", levelParams := [], type := eq, value := refl })'''.replace('@@',chr(96)*2)
    group('SameNamed23',['Join23x32','Via23x32'],proof,0,'sameNamed')
def negative():
    # A noncontiguous pair must not acquire a proof.
    code='''import Named23x0
import Named23x2
set_option pp.maxSteps 40
#quick_name bad0 raw0
#quick_name bad1 raw2
#quick_group skip bad 0 2
'''
    test=Path('Gap.lean')
    test.write_text(code)
    run=sp.run(['lean','-j1',str(test)],capture_output=True,text=True)
    test.unlink()
    log=run.stdout+run.stderr
    print('expected non-contiguity rejection',run.returncode,log[:240],flush=True)
    Path('gap.log').write_text(log[:400]+'\n')
    assert run.returncode!=0 and 'kernel' in log.lower() and 'Gap.lean:6:' in log
if __name__=='__main__':
    for arg in sys.argv[1:]:dict(prepare=prepare,measure=measure,negative=negative)[arg]()
