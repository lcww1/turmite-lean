"""Check every ledger endpoint and measure reuse on three disjoint windows per length."""
import argparse
import csv
import io
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--logs', type=Path, required=True)
parser.add_argument('--jobs', type=int, default=2)
args = parser.parse_args()
if not 1 <= args.jobs <= 4:
    parser.error('select 1 to 4 jobs')
args.logs.mkdir(exist_ok=True, parents=True)
data = Path('docs/single_right_finite_data')
out = Path('docs/single_right_reuse_data')
out.mkdir(exist_ok=True)

def read(path):
    with path.open() as f:
        return list(csv.DictReader(f))

rows = {int(r['n']): r for r in read(Path('docs/single_right_blank_data/entrances.csv'))}
counts = {int(r['n']): int(r['completed_rights']) for r in read(data/'outstanding.csv')}
ns = list(counts)
pairs = read(data/'outstanding-prefixes.csv')
assert len(ns)==608 and list(zip(ns, ns[1:]))==[(int(p['lo']), int(p['hi'])) for p in pairs]
prefix = [0]+[int(p['common']) for p in pairs]+[0]
begin = {n:max(prefix[i], prefix[i+1])+1 for i,n in enumerate(ns)}
exe = args.logs/'local'
subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra',Path(__file__).with_name('local.cpp'),
                '-o',exe], check=True)
cuts = [0]
total = sum(counts.values())
done = 0
for i,n in enumerate(ns):
    done += counts[n]
    if len(cuts)<args.jobs and done*args.jobs>=total*len(cuts):
        cuts.append(i+1)
cuts.append(len(ns))

def run(pair):
    first,last = pair
    # Include the predecessor at each internal boundary solely for comparison.
    request = ''
    for n in ns[max(0,first-1):last]:
        target = ' '.join(rows[n][k] for k in ('step','x','y','heading'))
        assert counts[n]==int(rows[n]['completed_rights'])
        request += f'{n} {begin[n]} {counts[n]} {target}\n'
    path = args.logs/f'sample{first}.csv'
    with path.open('w') as f:
        subprocess.run(['nice','-n','15',exe],input=request,text=True,stdout=f,check=True)
    lines = path.read_text().splitlines()[3 if first else 0:]
    assert len(lines)==3*(last-first)
    return lines

header = ['n','window','start']+[f'{name}{k}' for k in [1,4,16,32]
    for name in ('exact','prior_template','prior_path','path')]
lines = [','.join(header)]
with ThreadPoolExecutor(args.jobs) as pool:
    for group in pool.map(run, zip(cuts,cuts[1:])):
        lines.extend(group)
text = '\n'.join(lines)+'\n'
samples = list(csv.DictReader(io.StringIO(text)))
for i,r in enumerate(samples):
    n = ns[i//3]
    assert (int(r['n']),int(r['window']))==(n,i%3)
    assert begin[n]<=int(r['start'])<=counts[n]-65536
    for k in (1,4,16,32):
        assert 0<=int(r[f'exact{k}'])<=int(r[f'path{k}'])<65536//k
        assert 0<=int(r[f'prior_template{k}'])<=int(r[f'prior_path{k}'])<=65536//k
(out/'samples.csv').write_text(text)
print('Checked',len(ns),'pending turns at',total,'completed rights')
for k in [1,4,16,32]:
    for name in ('exact','prior_template','prior_path','path'):
        group = samples if not name.startswith('prior') else samples[3:]
        num = sum(int(r[f'{name}{k}']) for r in group)
        denom = len(group)*(65536//k)
        print(k,name,num,denom,f'{100*num/denom:.4f}%')
