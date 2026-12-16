"""Prepare positive heavy windows and the three byte-field anchors from the joint audit."""
import csv
import gzip
from hashlib import sha256
from pathlib import Path
import sys

from summarize_records import require


inputs = {
    "output/start.bin.gz":"1cd22f47df2ca3607bf025ec10ce5b045b8301086e106b9158d7af0ee935f87a",
    "output/anchor.bin.gz":"a26efd3ac3a1f7583c3ec119afe723f513c70ed08e7fab312e0b3185899545e0",
    "later/output/anchor.bin.gz":"92dcdf917f19a4d292e7c0c9fbcfd6d5c312bedd43506cbc28c63ccf38f4ccec",
    "output/new.csv":"c40a6f90c9b569ceea70caa6b2e16e509a3e759e21cf18cafe8b45bcb00b9cfc",
    "plans/later.csv.gz":"2878b0ad4ea4a245a8bfb99ce63fab568b6082d5c301e99e3d4c8249b2d4aa27",
}


def prepare(joint, out):
    out.mkdir(parents=True,exist_ok=True)
    for name, digest in inputs.items():
        require(sha256((joint/name).read_bytes()).hexdigest()==digest,name)
    for name,stem in zip(list(inputs)[:3],("start","first","second")):
        with gzip.open(joint/name,"rb") as f:
            (out/(stem+".bin")).write_bytes(f.read())
    def rows(name):
        opener = gzip.open if name.endswith(".gz") else open
        with opener(joint/name,"rt") as f:
            for r in csv.DictReader(f):
                if int(r["H"]):
                    yield " ".join(r[k] for k in ("area","opening","closing","H","sites32","B","S"))+"\n"
    for name,stem,n in (("plans/later.csv.gz","earlier",1199),("output/new.csv","later",5280)):
        lines=list(rows(name))
        require(len(lines)==n,"positive heavy rows")
        (out/(stem+".txt")).write_text("".join(lines))
        if stem=="later":
            for key,short in (("7472366","first"),("8063730","second")):
                line, = [s for s in lines if s.split()[0]==key]
                (out/(short+".txt")).write_text(line)


if __name__=="__main__":
    prepare(Path(sys.argv[1]),Path(sys.argv[2]))
