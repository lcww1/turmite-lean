#!/usr/bin/env python3
"""Durable copy of this round's scratch material (M2: last visit to the top-right cell and exclusion of two support
arcs; the commission pasted on 2026-12-12 with no typed words, record stamp 2026-12-12T23:47:24.305Z).

usage: python3 -I archive_lvs.py check                              (counts only; writes nothing)
       python3 -I archive_lvs.py write <commit> <last record copy>  (refuses if the destination exists)
<last record copy> is the file name, in review_lvs/, of the last copy of the subagent's record; every other copy
named agent_transcript_*.jsonl there is left out, and `write` refuses unless each of them is a byte prefix of the
last one.
Copies the session's and the subagent's scratch folders of this round, file by file, with a SHA256SUMS list.
Left out besides: the disposable checkout (a clone of the worktree with a copy of its build directory; the
fourteen verifier outputs it received are in the evidence folder), what the nanoda scripts rebuild from the
repository (the snapshot, the compiled objects, the export) and the mutated exports (their digests are in the
copied manifests).
"""
import hashlib, os, re, shutil, sys

SP = "/private/tmp/claude-501/s/287161708042/scratchpad"
DST = ("/Users/liamwelsh/.claude/projects/-Users-liamwelsh-Claude-Turmites/scratch-archive/"
       "m2-last-visit-two-support-arcs-2026-12-12")
FILES = ["lvs_orchestrator_clock.txt", "lvs_orch_evidence_nanoda_SHA256SUMS"] + sorted(
    e for e in os.listdir(SP) if re.match(r"^tmp_lvs_[A-Za-z0-9_]+\.txt$", e))  # the clock; listings kept at the top level
PRUNE = ("lvs_checkout",)  # not copied at all; `write` records the folder's name in the README
# One line per scratch folder of this round; `write` refuses a folder that has no line here.
KNOWN = {
    'baseline_lvs': "the baseline lists of the isolated worktree made before the work (tracked files, archive files) and the script that made them",
    'review_lvs': "the orchestrating session's working folder: its tools, check outputs, brief generators, versions of its texts, the last copy of the subagent's record and the bodies of its hand-backs; its files with PRIVATE in their names hold names of untracked files of the original checkout",
    'lvs': "the subagent's scratch folder: its logs, scripts, outputs, the report's versions, its controls, its staging trees",
    'lvs_builds': "the session's logs of its baseline builds in the fresh worktree (2026-12-12)",
    'lvs_inputs_open': 'read-only inputs of Phase 1: the first brief, the commission copy, the fixed targets and their output, the list of Lean files outside the closed modules',
    'lvs_nanoda': "the session's exporter and nanoda work folder of its development run, on the bytes of the subagent's first hand-back (the compiled objects, the snapshot, the exports and the mutated exports are not archived)",
    'lvs_nanoda_record': "the session's exporter and nanoda work folder of its run of record, on the frozen modules (the same four kinds of file are not archived)",
    'lvs_orch_evidence': "the session's staged nanoda evidence, as placed under nanoda/",
    'lvs_orch_stage_inputs': "the files generated just before the placement: joined audits, messages, the last checks' outputs, the listings of the session's own record",
    'lvs_record': 'the scratch destinations of the eight focused runs of record (the seven inherited focused drivers and the new one)',
    'lvs_inputs_commit': 'read-only inputs of the last commit brief (the commit was made with them)',
    'lvs_orch_evidence_first_placement': "the session's staged nanoda evidence of the first placement, replaced after the stopped first commit attempt",
    'lvs_orch_evidence_second_placement': "the session's staged nanoda evidence of the second placement, replaced after the stopped second commit attempt",
    'lvs_orch_evidence_third_placement': "the session's staged nanoda evidence of the third placement, replaced after the stopped third commit attempt",
    'lvs_subagent_files_after_handback_7': "the subagent's four logs and four files of the second commit attempt as they stood after its seventh hand-back (the session's copies, taken from the tree of the third placement; staged from here for the fourth)",
    'lvs_orch_evidence_fourth_placement': "the session's staged nanoda evidence of the fourth placement, replaced after the stopped fourth commit attempt",
    'lvs_subagent_files_after_handback_8': "the subagent's four logs and four files of the third commit attempt as they stood after its eighth hand-back (the session's copies, taken from the tree of the fourth placement; staged from here for the fifth)",
    'lvs_orch_evidence_fifth_placement': "the session's staged nanoda evidence of the fifth placement, replaced after the stopped fifth commit attempt",
    'lvs_subagent_files_after_handback_9': "the subagent's four logs and four files of the fourth commit attempt as they stood after its ninth hand-back (the session's copies, taken from the tree of the fifth placement; staged from here for the sixth)",
    'lvs_orch_evidence_sixth_placement': "the session's staged nanoda evidence of the sixth placement, replaced after the stopped sixth commit attempt",
    'lvs_subagent_files_after_handback_10': "the subagent's four logs and four files of the fifth commit attempt as they stood after its tenth hand-back (the session's copies, taken from the tree of the sixth placement; staged from here for the seventh)",
    'lvs_orch_evidence_seventh_placement': "the session's staged nanoda evidence of the seventh placement, replaced after the stopped seventh commit attempt",
    'lvs_subagent_files_after_handback_11': "the subagent's four logs and four files of the sixth commit attempt as they stood after its eleventh hand-back (the session's copies, taken from the tree of the seventh placement; staged from here for the eighth)",
    'lvs_subagent_files_after_handback_6': "the subagent's four logs and four files of the first commit attempt as they stood after its sixth hand-back (the session's copies, taken from the tree of the second placement; staged from here for the third)",
}
PATTERNS = [(r'^lvs_inputs_phase[0-9a-z]+$', 'read-only inputs of the phase named in the folder (the brief as issued and what went with it)'),
            (r'^lvs_orch_stage_inputs_run_[0-9]+$', 'an earlier set of the generated inputs of a placement: run_1 was set aside before the first placement when a text was corrected, run_2 is the set of the first placement, replaced after the stopped first commit attempt, run_3 was set aside before the second placement when the README was extended, run_4 is the set of the second placement, replaced after the stopped second commit attempt, run_5 is the set of the third placement, replaced after the stopped third commit attempt, run_6 is the set of the fourth placement, replaced after the stopped fourth commit attempt, run_7 is the set of the fifth placement, replaced after the stopped fifth commit attempt, run_8 was set aside before the sixth placement when the session added an item to its failures list, run_9 is the set of the sixth placement, replaced after the stopped sixth commit attempt, run_10 is the set of the seventh placement, replaced after the stopped seventh commit attempt'),
            (r'^lvs_inputs_commit_attempt_[0-9]+$', 'read-only inputs of a commit brief on which the subagent stopped before staging (the brief as issued and what went with it)'),
            (r'^lvs_stage_[0-9]+$', "a staging tree of the session: place/, its map and the list of staged paths (lvs_stage_1 was not placed; lvs_stage_2 is the first placement, lvs_stage_3 the second, lvs_stage_4 the third, lvs_stage_5 the fourth, lvs_stage_6 the fifth, lvs_stage_7 the sixth, lvs_stage_8 the seventh; the highest number is the one placed last and committed)"),
            (r'^lvs_orch_evidence_trial_[0-9]+$', "a trial staging of the nanoda evidence by the session's script; not the one placed")]


class _Descr(dict):
    def __contains__(self, d):
        return d in KNOWN or any(re.match(p, d) for p, _ in PATTERNS)

    def __getitem__(self, d):
        return KNOWN[d] if d in KNOWN else next(t for p, t in PATTERNS if re.match(p, d))


DESCR = _Descr()
SKIP_NANODA = re.compile(r"^lvs_nanoda(_final|_record)?/((olean|snapshot|exports)/|controls/mutated-[^/]*\.ndjson$)")
COPY = re.compile(r"^review_lvs/agent_transcript_[A-Za-z0-9]+\.jsonl$")


def all_dirs():
    return sorted(d for d in os.listdir(SP) if os.path.isdir(SP + "/" + d)
                  and (d == "lvs" or d.startswith("lvs_") or d in ("review_lvs", "baseline_lvs")))


def dirs():
    return [d for d in all_dirs() if d not in PRUNE]


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def is_prefix(short, long_):
    n = os.path.getsize(short)
    if n > os.path.getsize(long_):
        return False
    with open(short, "rb") as a, open(long_, "rb") as b:
        while True:
            x = a.read(1 << 20)
            if not x:
                return True
            if b.read(len(x)) != x:
                return False


def sources(last):
    out, skipped, copies = [], 0, []
    for d in dirs():
        root = SP + "/" + d
        for cur, subdirs, files in os.walk(root, followlinks=False):
            subdirs[:] = sorted(s for s in subdirs if s != "__pycache__")
            for name in sorted(files):
                p = cur + "/" + name
                rel = os.path.relpath(p, SP)
                if os.path.islink(p) or not os.path.isfile(p):
                    continue
                if SKIP_NANODA.match(rel):
                    skipped += 1
                    continue
                if COPY.match(rel) and rel != "review_lvs/" + str(last):
                    copies.append(rel)
                    continue
                out.append(rel)
    for f in FILES:
        if os.path.isfile(SP + "/" + f) and not os.path.islink(SP + "/" + f):
            out.append(f)
    return out, skipped, copies


def main():
    mode = sys.argv[1]
    assert mode in ("check", "write")
    last = sys.argv[3] if mode == "write" else None
    todo, skipped, copies = sources(last)
    size = sum(os.path.getsize(SP + "/" + r) for r in todo)
    by = {}
    for r in todo:
        top = r.split("/")[0]
        by[top] = by.get(top, 0) + 1
    print("folders taken: %s" % dirs())
    print("folders of this round not copied at all: %s" % [d for d in all_dirs() if d in PRUNE])
    print("scratch entries with this round's prefix (compare): %s" % sorted(d for d in os.listdir(SP) if "lvs" in d))
    print("nanoda files left out by the rule: %d | record copies left out: %d %s" % (skipped, len(copies),
          [c.split("/")[1] for c in copies]))
    print("files to copy: %d | bytes: %d | destination exists: %s" % (len(todo), size, os.path.exists(DST)))
    for k in sorted(by):
        print("   %5d  %s" % (by[k], k))
    nodescr = [d for d in dirs() if d not in DESCR]
    print("folders without a description line: %s" % nodescr)
    if mode == "check":
        return
    commit = sys.argv[2]
    assert len(commit) == 40
    lastp = SP + "/review_lvs/" + last
    assert os.path.isfile(lastp), "the last record copy is missing"
    notprefix = [c for c in copies if not is_prefix(SP + "/" + c, lastp)]
    assert not notprefix, "not a byte prefix of the last copy: %s" % notprefix
    print("each of the %d record copies left out is a byte prefix of %s" % (len(copies), last))
    assert not os.path.exists(DST), "the destination exists already"
    assert not nodescr, "no description for: %s" % nodescr
    stray = sorted(e for e in os.listdir(SP) if "lvs" in e and e not in all_dirs() and e not in FILES)
    assert not stray, "scratch entries of this round that are neither a folder taken nor a listed file: %s" % stray
    os.makedirs(DST)
    rows = []
    for rel in todo:
        out = DST + "/" + rel
        os.makedirs(os.path.dirname(out), exist_ok=True)
        shutil.copyfile(SP + "/" + rel, out)
        os.chmod(out, 0o644)
        h = sha(out)
        assert h == sha(SP + "/" + rel), rel
        rows.append((h, rel))
    with open(DST + "/SHA256SUMS", "w", encoding="utf-8") as f:
        for h, rel in sorted(rows, key=lambda t: t[1]):
            f.write("%s  %s\n" % (h, rel))
    with open(DST + "/README.md", "w", encoding="utf-8") as f:
        f.write(
            "# Scratch archive - M2: last visit to the top-right cell and exclusion of two support arcs\n"
            "(the commission pasted on 2026-12-12 with no typed words)\n\n"
            "The milestone's one local commit is %s on\n"
            "`lean/m2-last-visit-two-support-arcs-2026-12-12` (parent\n"
            "a3d09ee7552b9c49e2bb9e47fb9b5db48547c471), in an isolated linked worktree of the repository, made by the\n"
            "subagent on the orchestrating session's commit brief. This copy was made by the orchestrating session\n"
            "after the commit and its verification.\n\n"
            "Contents, at the scratch folder's relative paths (the LAST copy of the subagent's record is\n"
            "`review_lvs/%s`, copied as a file and read only by scripts; the earlier copies were byte prefixes of it\n"
            "and are not copied):\n\n" % (commit, last))
        for d in dirs():
            f.write("- `%s/`: %s\n" % (d, DESCR[d]))
        f.write(
            "- `lvs_orchestrator_clock.txt`: the session's clock log.\n\n"
            "Not copied: `lvs_checkout/`, the disposable checkout in which the accepted verifier ran (a local clone of\n"
            "the worktree with a copy of its build directory).\n\n"
            "Files with `PRIVATE` in their names hold names of untracked files of the original checkout: they stay out\n"
            "of every text and out of the repository. `SHA256SUMS` lists every file copied.\n")
    print("written: %d files (+ SHA256SUMS, README.md) in %s" % (len(rows), DST))


if __name__ == "__main__":
    main()
