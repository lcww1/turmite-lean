"""Produce literal read words and Lean equality proofs checked against the original steps."""
from pathlib import Path
import sys,csv
p=Path(sys.argv[1])
v=list(csv.DictReader(open('sweeper/inputs/tiles.csv')))
out=['''import CycleWord
namespace Sweeper.Memory
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
''']
for q in range(3):
    u=43+int(q==1)
    for stage,name,st in [('down','dropTile',f'[A{q},bulk{q},bulk{q}],-1,1,2'),('up','riseTile',f'rp{q} ++ [Ap{q}],1,1,0'),('start',f'begin{q}',f'(List.replicate 14 Sweeper.blank ++ top{q}) ++ [bulk{q}],0,{u-23},3'),('bottom',f'lower{q}',f'[A{q},bulk{q}] ++ (bottom{q} ++ List.replicate 14 Sweeper.blank),-1,1,2'),('finish',f'close{q}',f'U{q} ++ [Ap{q}],1,{u-1},0')]:
        es=[f"⟨{r['x']},{r['z']},{r['c']}⟩" for r in v if int(r['phase'])==q and r['stage']==stage]
        if not q or stage not in ('down','up'):
            out.append(f'def {name} : List Event := [\n  '+',\n  '.join(es)+']')
        var=f'rise {u} {name}' if stage in ('start','finish') else name
        out.append(f'theorem patch_{stage}{q} : logN {len(es)} ⟨{st}⟩ = {var} := by decide +kernel\n')
for fun,names in [('opening','begin'),('closing','close'),('bottomWord','lower')]:
    out.append(f'def {fun} : Nat → List Event\n  | 0 => {names}0\n  | 1 => {names}1\n  | _ => {names}2')
out.append('end Sweeper.Memory')
(p/'Letters.lean').write_text('\n'.join(out)+'\n')
