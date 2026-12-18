"""Check fixed blocks by colour replay and allow unaligned sources and targets."""
import argparse
import csv
from pathlib import Path
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--logs',required=True,type=Path)
args=parser.parse_args()
args.logs.mkdir(parents=True,exist_ok=True)
out=Path('docs/single_right_reuse_data')

def read(path):
    with path.open() as f:
        return list(csv.DictReader(f))

samples=read(out/'samples.csv')
lengths=read(Path('docs/single_right_finite_data/outstanding.csv'))
rows={r['n']:r for r in read(Path('docs/single_right_blank_data/entrances.csv'))}
assert len(samples)==1824 and len(lengths)==608
lines=[]
for i,entry in enumerate(lengths):
    n=entry['n']
    r=rows[n]
    windows=samples[3*i:3*i+3]
    assert all(z['n']==n and int(z['window'])==j for j,z in enumerate(windows))
    lines.append(' '.join([r[k] for k in ('n','completed_rights','step','x','y','heading')]+
                          [z['start'] for z in windows]))
exe=args.logs/'sliding'
subprocess.run(['c++','-O3','-std=c++17','-Wall','-Wextra',
                Path(__file__).with_name('sliding.cpp'),'-o',exe], check=True)
raw=args.logs/'raw.csv'
with raw.open('w') as f:
    f.write('n,window,start,exact32,prior_template32,own_hits,own_blocks,prior_hits,'
            'prior_blocks,lag42_suffix,own_before_suffix\n')
    f.flush()
    subprocess.run(['nice','-n','15',exe],input='\n'.join(lines)+'\n',text=True,
                   stdout=f,check=True)
records=read(raw)
for row,z in zip(records,samples,strict=True):
    for key in ('n','window','start','exact32','prior_template32'):
        assert row[key]==z[key],(key,row,z)
    for a,b in [('own','exact32'),('prior','prior_template32')]:
        assert int(row[b])<=int(row[a+'_blocks'])<=2048
        assert int(row[a+'_blocks'])<=int(row[a+'_hits'])<=65536-31
    assert 0<=int(row['own_before_suffix'])<=int(row['own_blocks'])
(out/'sliding.csv').write_text(raw.read_text())
print('Colour replay matched both fixed counts in all',len(records),'windows')
for k in ('own_blocks','prior_blocks','own_before_suffix'):
    for w in ['0','1','2','all']:
        group=[z for z in records if w in [z['window'],'all'] and
               not (z['n']=='7' and k=='prior_blocks')]
        num=sum(int(z[k]) for z in group)
        cap=len(group)*2048
        print(k,w,num,cap,f'{100*num/cap:.5f}%')
