from pathlib import Path
base=list(map(int,open("First.dat").readline().split()))
# The initial packet includes 512 turn records and 1024 pairs.
cases=[(0,1),(1,4),(2,1),(3,1),(3,1<<26),(3,1<<28),(3,1<<34),(3,1<<58),
       (515,1),(515,256),(515,1<<32),(515,1<<63)]
with open("Negative.dat","w") as o:
    for j,mask in cases:
        values=base.copy()
        values[j]^=mask
        print(*values,file=o)
Path("Negative.lean").write_text(Path("First.lean").read_text().replace("First","Negative").replace(" ok"," reject"))
