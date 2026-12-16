"""Measure Lean 4.34.1 compilation and independent kernel replay from populated states."""
import os,time,csv,json,subprocess as sp,hashlib,sys
from pathlib import Path
root=Path(os.environ['L'])
assert '4.34.1' in sp.check_output(['lean','--version'],text=True)
os.environ['LEAN_PATH']=str(Path.cwd())+':'+str(root/'.lake/build/lib/lean')
src='TurmiteLean.Highways.SingleRight'
ledger={int(x['n']):x for x in csv.DictReader((root/'docs/single_right_blank_data/entrances.csv').open())}
params={41:(624,1312),45:(670,1442),23:(1368,3236)}
def generate(n,behind,sub):
    p=Path(sub)
    p.mkdir(parents=True,exist_ok=True)
    r=ledger[n]
    count=int(r['completed_rights'])
    cmd=['../propose',sub,str(n),*map(str,params[n]),str(count),str(count-behind)]
    terminal=sp.check_output(cmd,text=True).strip()
    assert terminal.split()[:4]==[r[k]for k in ['step','x','y','heading']]
    artifact=p/'1.txt'
    (p/'input.json').write_text(json.dumps(dict(cmd=cmd,terminal=terminal,rights=count-behind,
        sha256=hashlib.sha256(artifact.read_bytes()).hexdigest(),header=artifact.read_text().splitlines()[0]),indent=2)+'\n')
def timeit(cmd,log):
    if sys.platform=='darwin':
        while int(sp.check_output(['/usr/sbin/sysctl','-n','kern.memorystatus_vm_pressure_level'],text=True))>=2:
            time.sleep(8)
    with open(log,'w') as out:
        t=time.monotonic()
        proc=sp.Popen(cmd,stdout=out,stderr=out)
        _,s,r=os.wait4(proc.pid,0)
        dt=time.monotonic()-t
        proc.returncode=os.waitstatus_to_exitcode(s)
    if proc.returncode:raise ValueError((cmd,log,proc.returncode))
    return dict(wall=round(dt,4),cpu=round(r.ru_utime+r.ru_stime,4),rss=r.ru_maxrss)
def build(name,source,j=0,**rec):
    code=Path(name+'.lean')
    code.write_text(source)
    obj=code.with_suffix('.olean')
    log=f'{name}.{j}'
    b=timeit(['lean','-j1','-o',str(obj),str(code)],log+'.build.log')
    c=timeit(['leanchecker','--verbose',name],log+'.check.log')
    assert name in Path(log+'.check.log').read_text(),name
    item=dict(name=name,trial=j,build=b,replay=c,bytes=obj.stat().st_size,
            sha256=hashlib.sha256(obj.read_bytes()).hexdigest(),**rec)
    print(item,flush=True)
    Path(log+'.json').write_text(json.dumps(item,indent=2)+'\n')
    return item
options='set_option maxHeartbeats 0\nset_option maxRecDepth 200000\n'
def prep(n):
    generate(n,65537,f'{n}/pre')
    generate(n,65536,str(n))
    build(f'Seed{n}',f'import {src}.Fused.Delta\n{options}#delta_part seed{n} {n-2} {params[n][0]} "{n}/pre/1.txt" 1 1\n',n=n,mode="seed")
def bench(n,mode,chunk,j=0):
    if mode=='Q':
        cmd=f'import {src}.QuickChunks\n{options}#quick_part quick{n}x{chunk} {n-2} {params[n][0]} "{n}/1.txt" {chunk} 65536\n'
    else:
        cmd=f'import Seed{n}\n{options}#chain_next roll{n}x{chunk} seed{n} {chunk} 65536\n'
    return build(f'{mode}{n}x{chunk}',cmd,j,n=n,chunk=chunk,mode=mode,rights=65536)
if __name__=='__main__':
    m=sys.argv[1]
    if m=='prep':
        for n in (41,45):prep(n)
    elif m=='both':
        j=int(sys.argv[2])
        for c in ([4096,8192] if j%2==0 else [8192,4096]):
            for n in (41,45):
                for k in ('QR'if (n==41)==(j%2==0) else 'RQ'):bench(n,k,c,j)
