from pathlib import Path
A=680635606915;B=712660710175;step=2**24
out=Path('evidence/pair');out.mkdir(exist_ok=True)
for name,start,file,idx in [('start',A//step*step,'middle',(A-2**38)//step),('stop',10**12-(10**12-B)//step*step,'reverse',(10**12-B)//step)]:
    with open('work/seed/'+file+'.seeds','rb') as f:
        f.seek(9232*idx)
        b=f.read(9232);assert len(b)==9232
    (out/(name+'.bin')).write_bytes(b)
    print(name,start,file,idx)
