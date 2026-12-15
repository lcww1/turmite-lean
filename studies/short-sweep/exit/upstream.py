"""Prepare a scratch copy of the pinned public model and its source dependencies."""
from pathlib import Path
from subprocess import check_output
import sys

PIN='b778a82591a37b917489a9938c323fc2fde68c0d'

def prepare(repo,target):
    order=[]
    def visit(name):
        if name in order:
            return
        parts=name.split('.')
        if not all(k.isidentifier() for k in parts):
            raise ValueError(name)
        rel=Path(*parts).with_suffix('.lean')
        code=check_output(['git','-C',repo,'show',PIN+':'+rel.as_posix()],text=True)
        for line in code.splitlines():
            if line.startswith('import TurmiteLean.'):
                visit(line.split()[1])
        dst=target/rel
        dst.parent.mkdir(exist_ok=True,parents=True)
        dst.write_text(code)
        order.append(name)
    visit('TurmiteLean.Highways.WordWalker')
    (target/'Physical.lean').write_text('import TurmiteLean.Highways.WordWalker\n')
    (target/'upstream.txt').write_text('\n'.join(order)+'\n')
    print('WordWalker source',PIN,'with',len(order),'modules')

if __name__=='__main__':
    prepare(sys.argv[1],Path(sys.argv[2]))
