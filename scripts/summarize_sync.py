"""Join the phase census, direction audit and short-window certificate."""
import sys
from collections import defaultdict
from pathlib import Path
from shutil import copyfile

from summarize_records import read, require, save
from sync_certificate import M, windows, plan


def main(scan, audit, window, ev, out):
    out.mkdir(exist_ok=False, parents=True)
    gaps = read(scan/"sync.csv")
    axes = read(scan/"axis.csv")
    prior = read(ev/"ring_turns.csv")
    require(len(gaps) == len(axes) == len(prior) == 725, "coverage")
    for r, old, extra in zip(gaps, prior, axes):
        require(extra["area"] == r["area"],"axis order")
        r.update(extra)
        require(r["miss"] == r["axis_miss"] + r["unused"] + r["off_miss"], "miss split")
        require(r["axis_miss"] <= r["mirror"] and r["off_miss"] <= r["locked_off"]
                and r["full_two"] <= r["both"] and
                r["full"]+r["mirror"]+r["locked_off"] <= r["used"], "coverage")
        require(max(r["direct"],r["grid_sites"]) <= r["combined"] <= r["short_sites"]
                and r["grid_sites"] <= r["middle"], "grid sites")
        for k in ("area","opening","closing","H","U","B","outer"):
            require(r[k] == old[k], f"old {k}")
        require(r["visits"] == r["used"]+r["same"]+r["single"]+r["flip"], "retry split")
        require(r["legs"] == r["busy"]+r["repeat"]+r["reverse"], "leg split")
        require(r["two"] == r["both"]+r["one"]+r["miss"] == r["straight"], "geometry")
        require(r["duplex"] <= r["both"] and r["forced"] <= r["legs"] <= r["upper"]
                and max(r["direct"],r["middle"]) <= r["short_sites"] <= r["outer"]
                and r["short_sites"] <= r["direct"]+r["middle"], "support")
    index = {r["area"]: r for r in gaps}
    independent = read(audit/"cases.csv")
    require(len(independent) == 9, "nine cases")
    independent += read(audit/"test.csv")
    require(len(independent)==11, "two further examples")
    save(out/"sync_cases.csv",independent)
    folds = read(audit/"folds.csv")
    for m, n, side in [(657754,9,3),(1398688,17,1)]:
        trials = [r for r in folds if r["area"] == m]
        ref = index[m]
        require(len(trials)==ref["off_max"]==n, "fold count")
        require(all(all(r[k]==ref[k] for k in ("x","y","d")) and
                    r["leg"]==0 and r["px"]//2 == r["py"]//2 and
                    r["x_left"]==r["y_left"]==1 and r["x_right"]==r["y_right"]==side
                    for r in trials), "side geometry")
        if m==657754:
            require([r["px"]//2 for r in trials]==[i%2 for i in range(n)], "double flips")
    for r in independent:
        require(all(v == index[r["area"]][k] for k,v in r.items()), "direction audit")
    require((audit/"edges.csv").read_bytes() == (scan/"edges.csv").read_bytes(), "edge records")
    edges = read(audit/"edges.csv")
    require(len(edges) == 5004, "detailed coverage")
    groups = defaultdict(list)
    for r in edges:
        k = r["area"],r["x"],r["y"],r["d"]
        groups[k].append(r)
        if r["leg"]:
            require(r["px"]//2 != r["py"]//2, "folded leg")
    detail = []
    for (area,x,y,d), visits in sorted(groups.items()):
        phases = {((r["px"]-r["vx"])%4, (r["py"]-r["vy"])%4) for r in visits}
        require(len(phases)==1, "initial phases")
        word = "".join(("LL","LR","RL","RR")[2*(r["px"]//2)+r["py"]//2]+" " for r in visits)
        stamps = [(r["start"],r["stop"],r["clock"]-1,r["vx"],r["vy"]) for r in visits
                  if r["start"] and r["stop"]]
        full = int(frozenset() not in windows(stamps))
        axis = int(y==0 and d==2)
        same = int(all(r["px"]//2 == r["py"]//2 for r in visits))
        require(not axis or (same and not full), "mirror theorem")
        detail.append(dict(area=area,x=x,y=y,d=d,count=len(visits),axis=axis,
                           equal=same,full=full,word=word.strip()))
    cert = plan(window,out/"sync_mates.csv")
    save(out/"sync_plan.csv",cert)
    save(out/"sync_words.csv",detail)
    for f, name in [(scan/"sync.csv","sync_scan.csv"),(scan/"axis.csv","sync_axis.csv"),
                    (audit/"folds.csv","sync_folds.csv"),
                    (audit/"edges.csv","sync_edges.csv"),(window/"sync_turns.bin","sync_turns.bin"),
                    (window/"sync_pose.csv","sync_pose.csv")]:
        copyfile(f,out/name)
    subset = [r for r in gaps if r["U"] < r["H"]**2]
    require(len(subset) == 719, "residual count")
    with (out/"sync_summary.txt").open("w") as outstream:
        def log(*words):
            print(*words,file=outstream)
        log("gaps",len(subset),"controls outside residual",len(gaps)-len(subset))
        for k in ("used","visits","same","flip","single","open","two","straight","both","one",
                  "miss","duplex","dual_visits","dual_legs","busy","legs","complete","repeat",
                  "reverse","forced","upper","balanced","direct","middle","short_sites","pair_sites",
                  "forced_sites","mirror","mirror_uses","locked_off","full","unused","axis_miss",
                  "off_miss","full_two","grid_sites","combined"):
            log(k,sum(r[k] for r in subset))
        for k in ("locked_off","off_miss","axis_miss","unused"):
            log("gaps with",k,sum(r[k]>0 for r in subset))
        for k in ("off_max","off_run","max_miss","max_one","peak"):
            high = max(r[k] for r in subset)
            log("peak",k,high,"first area",next(r["area"] for r in subset if r[k]==high))
        failures = [(r["area"],r["H"]**2-r["B"]-r["combined"]) for r in subset
                    if r["B"]+r["combined"]<r["H"]**2]
        require(failures==[(M,2)], "uncovered by grids")
        log("shortfall with direct sites and grids",failures)
        for m in (1166318,2398142,M):
            v = [r for r in detail if r["area"]==m]
            require(sum(r["count"] for r in v)==index[m]["visits"],"missing crossings")
            require([len(v),sum(r["full"] for r in v),sum(r["axis"] for r in v),
                     sum(r["axis"]*r["count"] for r in v),
                     sum(r["equal"] and not r["axis"] for r in v)] ==
                    [index[m][k] for k in ("used","full","mirror","mirror_uses","locked_off")],
                    "edge summaries")
            log("area",m,"used",len(v),"complete masks",sum(r["full"] for r in v),
                "mirror edges",sum(r["axis"] for r in v),
                "mirror crossings",sum(r["axis"]*r["count"] for r in v),
                "always equal off mirror",sum(r["equal"] and not r["axis"] for r in v))
        for kind in range(3):
            rows = [r for r in cert if r["kind"]==kind]
            log("certificate class",kind,"sites",len(rows),"groups",len({r["group"] for r in rows}))
        log("additional reflected sites",len(read(out/"sync_mates.csv")))


if __name__ == "__main__":
    main(*map(Path,sys.argv[1:]))
