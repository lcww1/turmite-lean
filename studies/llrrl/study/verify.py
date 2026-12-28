"""Check stored numerical results offline. Pass --tim DIR to compare raw pinned inputs."""
from pathlib import Path
import argparse
import csv
import struct

def rows(file):
    with file.open(newline="") as fp:
        return [{k: int(v) if v.lstrip("-").isdigit() else v for k,v in r.items()}
                for r in csv.DictReader(fp)]

def validate(root, tim=None):
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    data = lambda name: rows(root/(name+".csv"))
    records = {r['m']: r for r in data("records")}
    layers = {(r['m'],r['d']):r for r in data("layers")}
    assert len(records)==30 and len(layers)==465
    assert all(max(abs(r['x']),abs(r['y']))==m for m,r in records.items())
    for (m,d),r in layers.items():
        assert r['t']==records[m]['t']
        assert r['V']==(layers[m,d+1]['U'] if d<m else 0)
        assert 5*r['C']<=2*r['I']<=2*r['U']
        assert 20*r['V']<=49*r['C']+140
        assert r['slack']==49*r['U']-50*r['V']>=0
    cpu=data("prefix")
    assert len(cpu)==708
    if tim:
        old=[r for r in rows(tim/"prefixes.csv") if r["rule"]=="RRLLR"]
        assert old==[r for r in cpu if r["budget"]==2**30] and len(old)==50
        times=[r for r in rows(tim/"records.csv") if r["rule"]=="RRLLR"]
        for row in times:
            m,k=row['m'],row['k']
            assert all(row[v]==records[m][v] for v in ['x','y','t'])
            assert row["home_tail"]==(layers[m,k]["V"] if k else row['t'])
        print("Tim's 50 maxima and",len(times),"first-hit rows (time, face, home tail) matched")
    archive=root/'holdout'
    allrings=rows(archive/'rings.csv')
    tails=rows(archive/'tails.csv')
    assert data('rings')==[r for r in allrings if r['T']<=2**35]
    assert data('gpu-tails')==[r for r in tails if r['budget']<=2**35]
    matches={(r['budget'],r['d']):r for r in tails}
    for r in cpu:
        gpu=matches[r['budget'],r['d']]
        assert (r['excess'],r['t'])==(gpu[r['kind']],gpu['tI' if r['kind']=='incident' else 'tU'])
        assert 5*r['crossings']-2*r['reads']==r['excess']
    print("CPU and GPU agree on",len(cpu),"exterior maxima and times through 2^35")
    assert all(r["incident"]<=0 and r["expanded"]<=0 for r in tails)
    for t in range(18,37):
        ring=[r for r in allrings if r['T']==2**t]
        assert sum(r['reads'] for r in ring)==2**t
        for r in ring:
            assert r['Z']==5*r['crossings']-2*r['reads']
            assert r['Z']<=2*(8*r['ring']-4)
            if not r['crossings']:continue
            assert r['Z']<=r['maxZ']
            assert 99*r['crossings']-40*r['reads']<=r['maxRelaxed']
            assert (99*r['cAtRelaxed']-r['maxRelaxed'])%40==0
    at35={r["ring"]:r for r in allrings if r["T"]==2**35}
    serial=data("cpu-rings")
    assert {r['ring'] for r in serial}=={j for j,r in at35.items() if r['crossings']}
    for r in serial:
        assert all(r[k]==at35[r['ring']][k] for k in at35[r['ring']].keys() & r.keys())
        assert (r['matureAt']>0)==(r['reads']>=99*(8*r['ring']-4))
    print("All serial ring counts, both maxima, first peak times and relaxed crossing counts matched")
    cp={r[0]:r[1:] for r in [list(map(int,line.split(','))) for line in (root/'checkpoints.csv').read_text().splitlines()]}
    for r in data("stops"):
        assert cp[r['t']]==[-r['x'],-r['y'],(-r['dir'])%4]
    assert list(struct.unpack('=iii', (root/'end.bin').read_bytes()[:12]))==cp[2**35]
    pose=struct.unpack('=iii', (archive/'end.bin').read_bytes()[:12])
    assert tuple(map(int,(archive/'block-clocks.csv').read_text().splitlines()[-1].split(',')[1:]))==pose
    for t in [35,36]:
        final=[r for r in allrings if r['T']==2**t]
        mature=[r['ring'] for r in final if r['reads']>=99*(8*r['ring']-4)]
        fail=[r['ring'] for r in final if r['crossings'] and r['maxRelaxed']>0]
        passed=[r['ring'] for r in final if r['ring'] not in fail and r['ring'] in mature]
        print("2^%d"%t, "ring failures",fail,"passed and permanently over threshold",passed)
        strongest=max((r for r in final if r['ring']>=5 and r['crossings']), key=lambda r:r['maxRelaxed'])
        print("Largest relaxed excess after a crossing for r>=5:",strongest)
        panel=[r for r in tails if r['budget']==2**t]
        print("Largest crossed radius", max(r['d'] for r in panel), "max after crossings",
              max(r["incident"] for r in panel),max(r["expanded"] for r in panel))
        for r in final:
            if r['ring'] in (24,25):
                print("Ring",r["ring"],"read count",r["reads"],"threshold",99*(8*r["ring"]-4))
        assert fail==[1,2,3,4]

    # Fully independent board-only calculation. A CSV reader must preserve leading zeros.
    with (root/"boards.csv").open(newline="") as f:
        pixels = {(int(r["R"]),int(r["y"])):r["colours"] for r in csv.DictReader(f)}
    assert len(pixels) == 1088
    recs=data('site-records')
    assert len(recs)==515
    last=cuts=passed=young=0
    violations=[]
    for R in range(1,33):
        panel=[r for r in recs if r["R"]==R]
        T,x,y=(panel[0][k] for k in ("T","x","y"))
        assert last<T<=2**36 and max(abs(x),abs(y))==R
        assert all((r['T'],r['x'],r['y'])==(T,x,y) for r in panel)
        last=T
        assert sum(r["i"] for r in panel)==T
        bins=[[0]*5 for _ in range(R+2)]
        for yy in range(-R-1,R+1):
            s=pixels.get((R,yy),"0"*(2*R+1))
            assert len(s)==2*R+1 and set(s)<=set("01234")
            for xx,k in enumerate("0"+s,-R-1):
                if max(abs(xx),abs(yy))>=R: assert k=="0"
                bins[max(abs(xx),abs(xx+1),abs(yy),abs(yy+1))][int(k)]+=1
        scores=[2*v[4]-v[3]-4*v[2]-2*v[1] for v in bins]
        for r in panel:
            j,i,c=r['ring'],r['i'],r['c']
            assert bins[j]==[r['n'+str(k)] for k in range(5)]
            assert scores[j]==r['Z']==5*c-2*i
            assert r['relaxed']==99*c-40*i<=0
            if i<99*(8*j-4):
                assert r['Z']<=0
                young+=1
            if r['Z']>0: violations.append((R,j,r['Z']))
        assert sum(scores)==sum(r['Z'] for r in panel)
        for d in range((R+1)//2):
            cuts+=1
            score=sum(scores[d+1:])
            assert score==sum(r["Z"] for r in panel if r["ring"]>d)
            assert 99*score<=R
            passed+=int(score<0)
    assert violations==[(12,1,1),(14,1,3),(19,1,3),(32,1,5)]
    assert passed==cuts==272 and young==201 and last==48764618011
    print("32 first-record boards, 515 read rings, 201 below threshold, 272 strictly negative inner-half exterior scores")
    print("Positive individual ring scores at records (radius, ring, score):", violations)
    final={r['ring']:r for r in allrings if r['T']==2**36}
    events=data('events')
    assert len(events)==len(final)==32
    for e in events:
        j=e['ring']
        assert all(e[k]==final[j][k] for k in ['reads','crossings'])
        assert (e['firstPositive']>0)==(j<=15)
        assert (e['firstRelaxedPositive']>0)==(j<=4)
        assert (e['matureAt']>0)==(e['reads']>=99*(8*j-4))==(j<=24)
    for s in serial:
        e=events[s['ring']-1]
        for k in ['matureAt','firstPositive','firstRelaxedPositive']:
            assert s[k]==(e[k] if e[k]<=2**35 else 0)
    assert events[23]['matureAt']==36874563648
    print("All event times through 2^35 match the serial CPU. Ring 24 reaches its threshold at 36,874,563,648.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("root",type=Path,nargs="?",default=Path(__file__).resolve().parents[1]/'results')
    p.add_argument("--tim",type=Path)
    a=p.parse_args()
    validate(a.root,a.tim)
