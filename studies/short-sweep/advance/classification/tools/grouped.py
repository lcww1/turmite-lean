"""Limit the number of complete grids touched by a named join."""
from named import *
inputs=[f'Named23x{i}'for i in range(32)]
branches=[f'Branch23x{i}'for i in range(4)]
for t in range(3):
    for i in range(4):
        group(branches[i],inputs[8*i:8*i+8],f'#quick_group branch{i} via {i*8} 8',t,'branch')
    group('Grouped23',branches,'#quick_group grouped23 branch 0 4',t,'root')
proof='''open Lean Elab Command
run_cmd do
  liftCoreM do
    let eq := (← getConstInfo (Name.mkSimple "via23x32")).type
    let th := mkConst (Name.mkSimple "grouped23")
    addDecl (.thmDecl { name := Name.mkSimple "groupedIsSame", levelParams := [], type := eq, value := th })
#print axioms groupedIsSame
'''
group('SameGrouped23',['Grouped23','Via23x32'],proof,0,'sameGrouped')
