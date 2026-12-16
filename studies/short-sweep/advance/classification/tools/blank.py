"""Exercise the real join command on a short prefix of length 23, with and without naming."""
from named import *
prefix='n23prefix'
Path(prefix).mkdir(exist_ok=True)
cmd=['../propose',prefix,'23','1368','3236','65536','8192']
res=sp.check_output(cmd,text=True)
Path('Prefix23.json').write_text(json.dumps(dict(command=cmd,terminal=res.strip()),indent=2)+'\n')
for i in range(8):
    prop=''if i==0 else prefix+'/'+str(i)+'.txt'
    build(f'Prefix23x{i}',f'import Grouping\n{options}#quick_part p23x{i} 21 1368 "{prop}" 8192 8192\n#quick_name v23x{i} p23x{i}\n',mode='prefix',n=23,rights=8192)
code=''.join(f'import Prefix23x{i}\n'for i in range(8))+options+'''#join_quick fromBlank p23x 8 1368
#join_quick fromNamed v23x 8 1368
open Lean Elab Command
run_cmd do
  liftCoreM do
    let eq := (← getConstInfo (Name.mkSimple "fromBlank")).type
    let th := mkConst (Name.mkSimple "fromNamed")
    addDecl (.thmDecl { name := Name.mkSimple "namedIsSame", levelParams := [], type := eq, value := th })
#print axioms namedIsSame
'''
build('PrefixWhole',code,mode='prefixJoin',n=23,rights=65536)
