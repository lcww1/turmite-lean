"""Reconcile event, raw, changing-width and shared-cut measurements."""
import csv
import gzip
import hashlib
import sys
from fractions import Fraction
from itertools import groupby
from pathlib import Path

from summarize_records import read, require, save
from summarize_radial import compressed

BASE = 10877627
PICKS = [85144,357342,1434966,7472366,8063730,10831196]


def rows(file):
    with (gzip.open(file, "rt") if file.suffix == ".gz" else file.open()) as f:
        for row in csv.DictReader(f):
            yield {k:int(v) for k,v in row.items()}


def check_lines(folder, data, selected):
    count = 0
    for area, group in groupby(rows(folder/"lines.csv"),lambda x:x["area"]):
        v = list(group)
        r = data[area]
        keys = {(x["axis"],x["index"]):x for x in v}
        require(len(keys)==len(v)==r["lines"], "line count")
        require(sum(x["H"] for x in v)==r["U"], "height")
        require(sum(x["H"]**2 for x in v)==r["diag"], "diagonal")
        require(sum(x["live"] for x in v)==r["last_live"], "closing live")
        require(sum(x["H"] for x in v if x["from"]==0)==r["initial"], "opening rise")
        require(max(x["end"] for x in v)<=r["closing"]-r["opening"], "witness clock")
        edges = charge = 0
        for x in v:
            b = x["sites"]//8
            require(0<=x["from"]<x["end"] and 0<=x["live"]<=x["H"] and x["H"]>0, "window")
            require(x["H"]+b*(1+bool(x["from"]))==x["gain"], "window allowance")
            y = keys.get((x["axis"],x["index"]+1))
            if y:
                edges += 1
                charge += 2*x["H"]*y["H"]
        require((edges,charge)==(r["edges"],r["adjacent"]), "adjacency")
        if area in PICKS or r["U"]>=3000 or r["U"]**2>=10*r["sites"]:
            selected.extend(v)
        count += 1
    require(count==len(data), "missing lines")


def check_samples(root, selected, data, out):
    table = {(r["area"],r["axis"],r["index"]):r for r in selected if r["area"] in PICKS}
    expected = {k for k in table if (k[0],k[1],k[2]+1) in table and not (k[1]==0 and k[2]==0)}
    pairs = []
    for label in "aghl":
        for r in rows(root/f"pairs/{label}.csv"):
            k = r["area"],r["axis"],r["index"]
            expected.remove(k)
            x,y = table[k],table[k[0],k[1],k[2]+1]
            require((x["H"],y["H"],x["end"],y["end"]) ==
                    (r["H_left"],r["H_right"],r["t_left"],r["t_right"]), "peak clock")
            switch = r["sign"]*(r["C_left"]-r["C_right"])
            require(switch==r["switch"] and
                    2*(x["H"]+y["H"])==r["outer"]+switch+r["ends"]+r["tail"]-2*r["price"],
                    "cut cancellation")
            require(abs(r["ends"])<=2 and 4*abs(switch)<=r["pieces"]*(r["strip"]+3), "exposure")
            require((r["C_left"]-r["C_right"])*(x["end"]-y["end"])>=0, "order")
            pairs.append(r)
    require(not expected, "missing shared cuts")
    save(out/"height_pairs.csv",pairs)
    print("Audited neighbours, positive shift, unchanged support, same piece",len(pairs),
          sum(x["switch"]>0 for x in pairs),sum(x["seen_left"]==x["seen_right"] for x in pairs),
          sum(x["pieces"]==1 for x in pairs))
    tape = list(rows(root/"tight/tape.csv"))
    r = data[1434966]
    u = 0
    for x in tape:
        u += x["delta"]
        require(u==x["U"], "online total")
    high = max(tape,key=lambda x:Fraction(x["U"]**2,x["sites"]))
    require((high["U"],high["sites"],high["tick"])==
            (r["online_U"],r["online_sites"],r["online_time"]), "tight prefix")
    require(u==r["U"] and sum(max(0,x["delta"]) for x in tape)==r["gross"], "gains")
    for i in (1,2):
        require(sum(x["delta"]==-i for x in tape)==r[f"released{i}"], "discount")
    compressed(out/"height_tight.csv.gz",tape)


def summarize(tag, data):
    active = [x for x in data if x["U"]]
    print(tag,"positive prefixes, final positive",len(data),len(active))
    for fields in ("U gross released1 released2 lines records edges", "diag adjacent adj_faded held faded",
                   "raw_live raw_back raw_drop"):
        print(fields, *(sum(r[k] for r in data) for k in fields.split()))
    print("largest height, area",max((r["U"],r["area"]) for r in data))
    print("largest increase on unchanged support, area",max((r["flat_gain"],r["area"]) for r in data))
    print("largest adjacent, area",max((r["adjacent"]/r["sites"],r["area"]) for r in data))
    print("partial and full prefix failures",sum(r["shortage"]>0 for r in data),
          sum(r["online_shortage"]>0 for r in data))
    for i,(key,den,power) in enumerate(TESTS):
        r = max(active if den=="last_sites" else data, key=lambda x:x[key]**power/x[den])
        print(i,key,den,r[key],r[den],r["area"])


TESTS = [("U","sites",2), ("peak_U","peak_sites",2), ("online_U","online_sites",2),
         ("raw_live","sites",1), ("raw_drop","sites",1), ("raw_live","last_sites",1),
         ("raw_drop","last_sites",1)]


def main(root,ev,out):
    data,selected,parts = {},[],[]
    total = time = 0
    for n in "abcdefghijklmn":
        folder = root/f"height-{n}"
        logs = [(root/f"{label}-{n}/run.log").read_text().splitlines()
                for label in ("height","raw","online")]
        require(all(x[0]==f"begin {total} {time}" for x in logs), "start")
        end = logs[0][-1].split()
        require(end[0]=="end" and all(x[-1].split()[:-1]==end[:-1] for x in logs), "end")
        time = int(end[2])
        total += int(end[-3])
        require(int(end[1])==total+int(n=="n"), "closed count")
        v,w,o = [read(root/f"{label}-{n}/data.csv") for label in ("height","raw","online")]
        require([len(v),len(w),len(o)]==[int(x[-1].split()[-1]) for x in logs], "counts")
        require(len(v)==len(w), "raw-positive gaps")
        by = {r["area"]:r for r in v}
        require(len(by)==len(v) and v, "duplicate or empty")
        for r,z in zip(v,w):
            require(all(r[k]==z[k] for k in r.keys() & z.keys()), "independent alignment")
            r.update(z)
            require(r["held"]+r["faded"]==r["U"]**2, "energy")
            require(r["adj_faded"]<=min(r["adjacent"],r["faded"]) and
                    r["diag"]+r["adjacent"]<=r["U"]**2, "neighbour energy")
            require(r["max_live"]<=min(r["U"],r["full"]) and
                    r["held"]<=r["raw_live"] and r["faded"]<=r["raw_back"]<=r["raw_drop"],
                    "raw dominations")
            require((r["peak_U"]**2>30*r["peak_sites"])==bool(r["shortage"]), "fixed prefix")
        check_lines(folder,by,selected)
        keys = list(v[0])
        for r in o:
            m = r["area"]
            require(m not in data and m<=total, "area")
            require(r["gross"]==r["U"]+r["released1"]+2*r["released2"], "online balance")
            require((r["peak_U"]**2>30*r["peak_sites"])==bool(r["shortage"]), "online peak")
            for k in ("peak_U","peak_sites","peak_time","shortage"):
                r["online_"+k.removeprefix("peak_")] = r.pop(k)
            if r["U"]:
                x = by.pop(m)
                require(all(x[k]==r[k] for k in x.keys() & r.keys()), "online final")
                require(x["peak_U"]**2*r["online_sites"]<=r["online_U"]**2*x["peak_sites"],
                        "monotone width")
                r.update(x)
            else:
                for key in keys:
                    r.setdefault(key,0)
                r["peak_sites"] = r["sites"]
                r["peak_time"] = r["closing"]-r["opening"]
                r["full"] = -1  # no unrestricted-room report when the final U is zero
            data[m] = r
        require(not by, "online coverage")
        parts.append(dict(area=int(end[1]),time=time,closed=int(end[-3]),positive=len(v),
                          online=len(o),returns=int(end[6])))
    require(total==11909107 and time==350000000000, "terminal")
    with (root/"splits/end.bin").open("rb") as f:
        header=f.readline().decode().split()
        require(header[1:7]==end[2:3]+end[1:2]+end[3:7], "board header")
    print("Final state",*header,hashlib.sha256((root/"splits/end.bin").read_bytes()).hexdigest())
    old={m for m in data if m<=BASE and data[m]["U"]}
    for x in rows(ev/"central_gaps.csv.gz"):
        if x["H"]:
            old.remove(x["area"])
            y=data[x["area"]]
            require(x["H"]==y["U"] and all(x[k]==y[k] for k in
                    ("opening","closing","sites","returns","lines")), "central join")
    require(not old, "prior coverage")
    check_samples(root,selected,data,out)
    v = list(data.values())
    require(all(x["area"]<y["area"] and x["closing"]<y["opening"] for x,y in zip(v,v[1:])),
            "monotone clocks")
    print("Closed gaps, extension",total,total-BASE)
    summarize("total",v)
    summarize("extension",[x for x in v if x["area"]>BASE])
    limits=[]
    for group,items in groupby(v,lambda x:x["area"]//100000):
        batch=list(items)
        for i,(key,den,power) in enumerate(TESTS):
            used = [x for x in batch if x[den]>0]
            r = max(used,key=lambda x:Fraction(x[key]**power,x[den]))
            limits.append(dict(kind=i,block=group,cases=len(used),value=r[key],sites=r[den],area=r["area"]))
    print("Extrema",len(limits))
    save(out/"height_limits.csv",limits)
    save(out/"height_parts.csv",parts)
    compressed(out/"height_lines.csv.gz",selected)
    compressed(out/"height_gaps.csv.gz",v)


if __name__=="__main__":
    main(*(Path(p) for p in sys.argv[1:]))
