#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): read-only check of the subagent's staging tree.
usage: python3 -I check_subagent_stage_lvs.py <stage dir (holds place/ and MANIFEST.txt)> <stage map .tsv: destination TAB source> [<destination folder>=<folder under place/>]
The optional third argument (added for the second staging tree) names ONE folder of the evidence folder whose files lie
under another folder name in place/ (the subagent may not create a scratch folder of the destination's name); with it,
every map destination that fails the identity test is listed, and for each such file the script says whether the staged
copy without its last line is a prefix of its source (the logs, which are closed by one line and appended to later).
Checks: every map line's destination exists under place/ as a regular file, mode 644, no link, and is byte-identical to
its source (sha256); place/ holds no other file; MANIFEST.txt lists exactly these with their digests and sizes; names
use [A-Za-z0-9_.-] only; no forbidden suffix (.lean .olean .ilean .ndjson .DS_Store); every destination lies under the
evidence folder and under one of the agreed folders; counts by folder; empty files; the two display-filter words are
COUNTED per tree (no line is printed). Prints counts and names only; displays no content."""
import hashlib, os, re, stat, sys
stage, mp = sys.argv[1].rstrip('/'), sys.argv[2]
REN = sys.argv[3].split('=') if len(sys.argv) > 3 else None
EV = 'docs/m2_last_visit_support_arcs_evidence/'
FOURTEEN = ['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt'] + [
    p + s for p in ('highways_', 'plateau_', 'plateau_separation_', 'plateau_first_contact_', 'plateau_terminal_sliding_')
    for s in ('kernel_axiom_audit.txt', 'theorem_statements.txt')] + ['plateau_terminal_sliding_kernel_identities.txt']
AGREED = tuple(FOURTEEN) + ('verify_parity_output.txt', 'focused_f2_f3/', 'focused_f2_f3_run/', 'focused_top_right_cell/',
          'focused_top_right_cell_run/', 'focused_lower_row_separation/', 'focused_lower_row_separation_run/',
          'focused_south_support_side/', 'focused_south_support_side_run/',
          'focused_first_contact_visit_count/', 'focused_first_contact_visit_count_run/',
          'focused_all_gap_sharing/', 'focused_all_gap_sharing_run/',
          'focused_north_edge_history/', 'focused_north_edge_history_run/',
          'focused/', 'focused_run/', 'parity_run/', 'repository_build_run/', 'subagent/')
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
def onplace(dest):
    """the path under place/ of a destination (the renamed folder applied)"""
    if REN and dest.startswith(EV + REN[0] + '/'):
        return EV + REN[1] + '/' + dest[len(EV + REN[0]) + 1:]
    return dest
rows = [l.rstrip('\n').split('\t') for l in open(mp, encoding='utf-8') if l.strip()]
bad, outside, names, suffix, modes, links, empty = [], [], [], [], [], [], []
folders = {}
for dest, src in rows:
    q = stage + '/place/' + onplace(dest)
    if not (os.path.isfile(q) and os.path.isfile(src) and sha(q) == sha(src)):
        bad.append(dest); continue
    if os.path.islink(q): links.append(dest)
    if stat.S_IMODE(os.lstat(q).st_mode) != 0o644: modes.append(dest)
    rel = dest[len(EV):] if dest.startswith(EV) else None
    if rel is None or not (rel in FOURTEEN or rel == 'verify_parity_output.txt' or ('/' in rel and rel.startswith(AGREED))): outside.append(dest)
    if re.search(r'[^A-Za-z0-9_./-]', dest): names.append(dest)
    if dest.endswith(('.lean', '.olean', '.ilean', '.ndjson', '.DS_Store')): suffix.append(dest)
    if os.path.getsize(q) == 0: empty.append(rel)
    d = os.path.dirname(rel) if rel else '?'
    folders[d] = folders.get(d, 0) + 1
on_disk = []
for dp, dn, fn in os.walk(stage + '/place'):
    for f in fn:
        on_disk.append(os.path.relpath(os.path.join(dp, f), stage + '/place'))
dests = [r[0] for r in rows]
if REN:
    print('destination folder %s lies under place/ as %s: %d map destinations' % (REN[0], REN[1], sum(1 for d in dests if onplace(d) != d)))
print('map lines: %d | distinct destinations: %d | destination present, regular and identical to its source: %d %s' % (
    len(rows), len(set(dests)), len(rows) - len(bad), bad[:5]))
print('files under place/: %d | exactly the map\'s destinations: %s | bytes: %d' % (
    len(on_disk), sorted(on_disk) == sorted(onplace(d) for d in dests), sum(os.path.getsize(stage + '/place/' + f) for f in on_disk)))
print('links: %d | not mode 644: %d | outside the agreed folders: %d %s | names with other characters: %d %s | forbidden suffix: %d %s' % (
    len(links), len(modes), len(outside), outside[:5], len(names), names[:5], len(suffix), suffix[:5]))
print('empty files: %s' % empty)
for d in sorted(folders):
    print('   %-34s %d' % (d or '(root)', folders[d]))
print('of the fourteen verifier output names at the top level of the evidence folder: %d | exact paths the session cites: %s' % (
    sum(1 for n in FOURTEEN if EV + n in dests),
    [(p, EV + p in dests) for p in ('subagent/phase1/inventory_out_2.txt', 'subagent/phase2/inventory_out_3.txt')]))
man = [l.rstrip('\n') for l in open(stage + '/MANIFEST.txt', encoding='utf-8') if l.strip()]
okm = 0; seen = set()
for l in man:
    f = re.split(r'\s{2,}|\t', l)
    if len(f) < 3: continue
    p = f[2].strip(); q = stage + '/place/' + onplace(p)
    seen.add(p)
    if os.path.isfile(q) and sha(q) == f[0] and int(f[1]) == os.path.getsize(q): okm += 1
print('MANIFEST.txt: %d lines | matching their file: %d | names exactly the destinations: %s | sha256 %s' % (
    len(man), okm, seen == set(dests), sha(stage + '/MANIFEST.txt')))
import codecs
w = [codecs.decode(x, 'rot13') for x in ('onpxhcf', 'cbfgeryrnfr')]
hits = {}
for f in on_disk:
    data = open(stage + '/place/' + f, 'rb').read()
    n = sum(data.count(x.encode()) for x in w)
    if n: hits[f] = n
print('files of place/ holding one of the two display-filter words: %d (occurrences %d)' % (len(hits), sum(hits.values())))
for f in sorted(hits)[:12]:
    print('   %s: %d' % (f, hits[f]))
if True:   # 2026-12-11: always (the first form of this round ran the test only with a renamed folder)
    print('map destinations that fail the identity test: %d' % len(bad))
    src = dict(rows)
    for d in bad:
        q = stage + '/place/' + onplace(d)
        if not os.path.isfile(q) or not os.path.isfile(src[d]):
            print('   %s: staged file or source MISSING' % d[len(EV):]); continue
        a = open(q, 'rb').read(); b = open(src[d], 'rb').read()
        body = a[:a.rstrip(b'\n').rfind(b'\n') + 1]
        print('   %s: staged %d bytes, source now %d bytes | the staged copy without its last line is a prefix of the source: %s | mode 644: %s | link: %s' % (
            d[len(EV):], len(a), len(b), b.startswith(body) and len(body) > 0, stat.S_IMODE(os.lstat(q).st_mode) == 0o644, os.path.islink(q)))
srcs = sorted(set(os.path.dirname(r[1]) for r in rows))
print('source folders: %s' % [s.replace('/private/tmp/claude-501/s/287161708042/scratchpad/', 'SP/') for s in srcs])
