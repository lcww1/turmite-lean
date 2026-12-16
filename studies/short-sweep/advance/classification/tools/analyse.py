"""Recompute comparison and budget tables from the stored build receipts. Standard library only."""
from pathlib import Path
import csv,json,statistics,sys,math,hashlib
from collections import defaultdict
base=Path(__file__).resolve().parent.parent
e=base/'evidence'
ben=e/'benchmark'
data=base/'data'
def table(path):
    with path.open()as inp:return list(csv.DictReader(inp))
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def load(path):return json.loads(path.read_text())
def fmt(x):return round(x,4)
def source(m):return base/'lean'/(m.replace('.','/')+'.lean')
def median(xs):return fmt(statistics.median(xs))
def add(x,q):return x['build'][q]+x['replay'][q]
def report():
    if not __debug__:raise RuntimeError('Enable assertions')
    combined,low,frontier,todo=[table(data/(k+'.csv'))for k in ('combined','combined-low','frontier','frontier-low')]
    assert [len(k)for k in (combined,low,frontier,todo)]==[574,34,572,32]
    assert len({x['n']for x in combined})==574
    assert frontier==[x for x in combined if x['n']not in ('41','45')]
    for rows,queue in [(combined,low),(frontier,todo)]:
        assert queue==sorted([x for x in rows if int(x['n'])<65],key=lambda x:int(x['completed_rights']))
        assert all(int(x['period'])==56*int(x['n'])-52 for x in rows)
    inherited=table(e/'inherited.csv')
    assert len({x['module'] for x in inherited})==len(inherited)==1606
    for k,total in [('shared',894),('reuse',311),('low',401)]:
        group=[x for x in inherited if x['layer']==k]
        assert len(group)==total
        if k=='low':
            assert all(digest(source(x['module']))==x['source_sha256']for x in group)
    assert sum(int(x['shared'])for x in inherited)==49
    fresh=table(e/'build.csv')
    assert len({x['module']for x in fresh})==len(fresh)==163
    for x in fresh:
        m=x['module']
        s=source(m)
        if s.exists():assert digest(s)==x['source_sha256']
        else:assert next(y for y in inherited if y['module']==m)['source_sha256']==x['source_sha256']
        for key in ('build','replay'):
            log=e/'proofs'/(m.split('SingleRight.')[1]+'.'+key+'.log')
            assert digest(log)==x[key+'_log_sha256']
        assert ('replaying '+m)in log.read_text().splitlines()
    assert len(list((base/'lean').rglob('*.lean')))==562
    for layer in ('Combined','Frontier'):
        q=load(e/(layer+'Audit.json'))
        assert sorted(q['axioms'])==['Classical.choice','Quot.sound','propext']
        assert set(['first_iff','finite_iff','least_first_iff','classification','least_first'])<=set(q['verified'])
    trials=defaultdict(list)
    for p in sorted(ben.glob('*.*.json')):
        x=load(p)
        if 'mode' not in x:continue
        trials[x['name']].append(x)
        replay=p.with_name(p.name.removesuffix('json')+'check.log')
        assert ('replaying '+x['name']) in replay.read_text().splitlines()
    assert 'Gap.lean:6:0: error: (kernel) application type mismatch' in (ben/'gap.log').read_text()
    for test in ('Cross41','Cross45','SameNamed23','SameGrouped23','PrefixWhole'):
        assert len(trials[test])==1
    def stat(name):
        group=trials[name]
        assert len(group) in (1,3),name
        assert len({x['bytes']for x in group})==1
        return {'trials':len(group),'build_s':median(x['build']['wall']for x in group),
                'replay_s':median(x['replay']['wall']for x in group),
                'wall_s':median(add(x,'wall')for x in group),
                'cpu_s':median(add(x,'cpu')for x in group),
                'peak_rss':max(max(x['build']['rss'],x['replay']['rss'])for x in group),
                'bytes':group[0]['bytes'],'object_hashes':len({x['sha256']for x in group})}
    speed={}
    for n in (41,45):
        for chunk in (4096,8192):
            for mode in 'QR':
                name=f'{mode}{n}x{chunk}'
                speed[name]=stat(name)
                assert speed[name]['trials']==3
                assert speed[name]['object_hashes']==1
            p=load(ben/f'proposal-{n}-983040.json')
            assert p['files']==(73 if n==41 else 79)
    imports={}
    for path in sorted(ben.glob('Imports-*.txt')):
        mods=path.read_text().splitlines()
        imports[path.stem[8:]]={'total':len(mods),'project':sum(m.startswith('TurmiteLean.') for m in mods)}
    scale={}
    for k in (0,1,2,4,8,16,32):
        for prefix in (['Import']if k<2 else ['Import','Join','Via']):
            name=f'{prefix}23x{k}'
            scale[name]=stat(name)
            assert scale[name]['trials']==3
    joined={}
    for prefix,style in [('Part','Join'),('Named','Via')]:
        leaves=[stat(f'{prefix}23x{i}')for i in range(32)]
        join=scale[style+'23x32']
        row=dict(leaf_bytes=sum(x['bytes']for x in leaves),leaf_cpu=fmt(sum(x['cpu_s']for x in leaves)),
                 leaf_wall=fmt(sum(x['wall_s']for x in leaves)),join_bytes=join['bytes'])
        row.update(total_cpu=fmt(row['leaf_cpu']+join['cpu_s']),total_bytes=row['leaf_bytes']+row['join_bytes'])
        joined[style]=row
    stages=[stat('Branch23x'+str(i))for i in range(4)]+[stat('Grouped23')]
    grouped=dict(max_rss=max(x['peak_rss']for x in stages),bytes=sum(x['bytes']for x in stages),
        total_wall_s=median(sum(add(trials[n][i],'wall')for n in ['Branch23x0','Branch23x1','Branch23x2','Branch23x3','Grouped23'])for i in range(3)))
    samples={k:stat(k)for k in sorted(trials) if k.startswith('Sample23x')}
    assert len(samples)==3
    segments={}
    for n,count in ((41,74),(45,80)):
        parts=[x for x in fresh if f'.Finite{n}.Part'in x['module']]
        assert len(parts)==count
        expected=next(x for x in low if x['n']==str(n))
        rights=sum(int(source(x['module']).read_text().split()[-1])for x in parts)
        assert rights==int(expected['completed_rights'])
        joined_proof=next(x for x in fresh if x['module'].endswith('.Checked'+str(n)))
        costs={k:fmt(sum(float(x[k])for x in parts))for k in ('build_cpu','replay_cpu','build_wall','replay_wall')}
        costs.update(rights=rights,count=count,retained=sum(int(x['bytes'])for x in parts),
            max_rss=max(int(x[k])for x in parts for k in ('build_rss','replay_rss')),
            join_bytes=int(joined_proof['bytes']),join_cpu=fmt(float(joined_proof['build_cpu'])+float(joined_proof['replay_cpu'])))
        segments[n]=costs
    queue_rights=sum(int(x['completed_rights'])for x in todo)
    avg=sum(x['build_cpu']+x['replay_cpu']for x in segments.values())/sum(x['rights']for x in segments.values())
    sample_avg=statistics.mean(x['cpu_s']for x in samples.values())/983040
    scenario={k:dict(cpu_seconds_per_million=fmt(rate*1e6),core_hours=fmt(rate*queue_rights/3600),
                ideal_days_five_lanes=fmt(rate*queue_rights/5/86400))
              for k,rate in [('observed_41_45',avg),('three_23_samples',sample_avg)]}
    return {'imports':imports,'probes':speed,'fanin':scale,'cost_of_32':joined,'tree':grouped,
            'regular_samples_23':samples,'proofs':segments,'remaining_rights':queue_rights,'scenarios':scenario}
if __name__=='__main__':
    print(json.dumps(report(),indent=2,sort_keys=True))
