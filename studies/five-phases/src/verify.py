"""Verify the distribution and cut tables and replay the two saved intervals."""
from pathlib import Path
import csv,hashlib,re,subprocess,sys,shutil,tempfile
here=Path(__file__).resolve().parent
study=here.parent
if not __debug__:raise RuntimeError('assertions required')
if (study/'SHA256SUMS').is_file():
    for row in (study/'SHA256SUMS').read_text().splitlines():
        digest,name=row.split(maxsplit=1)
        if hashlib.sha256((study/name).read_bytes()).hexdigest()!=digest:
            raise RuntimeError("checksum mismatch "+name)
    print("All packaged checksums matched.",flush=True)
with tempfile.TemporaryDirectory() as temp:
    root=Path(temp)/'evidence'
    source=study/'evidence'
    shutil.copytree(source,root)
    def run(name,sub='',**opts):
        return subprocess.run([sys.executable,'-B',str(here/name),str(root/sub)],check=True,**opts)
    blocks=0
    for p in range(5):
        lines=(root/f'p{p}'/'checks.txt').read_text().splitlines()
        t=0
        for z in lines:
            m=re.fullmatch(r'phase (\d+) through (\d+) blocks (\d+) site and board match [\d.]+s GPU',z)
            assert m,z
            phase,u,b=map(int,m.groups())
            assert phase==p and u>t and b>0 and u-t in (b<<18,b<<21)
            blocks+=b;t=u
        assert t==2**38
    print('Five common-horizon GPU logs, total matched blocks',blocks,flush=True)
    for name in ['check_forecast.py','double.py']:run(name,'lrrll')
    if (root/'deficit').is_dir():run('deficit.py')
    tables='comparison layer_counts pairwise template cuts density extension-cuts sensitivity west'.split()
    for name in tables:(root/(name+'.csv')).unlink()
    run('compare.py')
    run('cuts.py')
    run('west.py')
    run('sensitivity.py')
    for name in tables:
        p=name+'.csv'
        assert (root/p).read_bytes()==(source/p).read_bytes(),name
    f=run('next22.py',stdout=subprocess.PIPE).stdout
    assert f==(study/'forecast22.txt').read_bytes()
    print("Both 262,144-move replays, all nine reconstructed tables and the layer-22 predictions matched.")
