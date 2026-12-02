#!/usr/bin/env python3
"""Orchestrator (nested archive symlinks; corrections to the K and anchor E paper): place the two staged trees and the report into the
repository, or (with --manifest) write the evidence folder's MANIFEST.sha256, or (with --paths) write the commit's
path list into scratch.
usage: python3 -I place_nsc.py --place <subagent stage dir> <session stage dir>
           copies <subagent stage dir>/place/** and <session stage dir>/place/** to the same repository-relative
           paths, and the report from the source named on the report line of <subagent stage dir>/last_map.tsv;
           every destination is created exclusively (an existing file stops the script before anything is written:
           all destinations are checked first); files mode 644, new directories mode 755.
       python3 -I place_nsc.py --manifest
           writes <evidence>/MANIFEST.sha256 (exclusive): one line per other file, "sha256  size  relative path",
           sorted by path.
       python3 -I place_nsc.py --paths <output file in scratch>
           writes the list of the paths the commit is to hold (the evidence files, the report, the record, the script).
Writes under the repository only in the first two forms, and there only under docs/ at this milestone's own paths."""
import hashlib, os, re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EV = 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence'
REP = 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_report.md'
REC = 'docs/m2_nested_archive_symlinks_k_anchor_e_corrections_instruction_verbatim.md'
SCRIPT = 'scripts/plateau_slide_failure/verify_plateau_slide_failure.sh'
OK = re.compile(r'^docs/m2_nested_archive_symlinks_k_anchor_e_corrections_evidence/[A-Za-z0-9_./-]+$')
BAD = ('.lean', '.olean', '.ilean', '.ndjson', '.dmg', '.sh', '.DS_Store')
def sha(b): return hashlib.sha256(b).hexdigest()
def walk(base):
    out = {}
    for dp, dn, fn in os.walk(base):
        for f in fn:
            p = os.path.join(dp, f)
            assert os.path.isfile(p) and not os.path.islink(p), p
            out[os.path.relpath(p, base)] = p
    return out
mode = sys.argv[1]
if mode == '--place':
    sub, mine = sys.argv[2].rstrip('/'), sys.argv[3].rstrip('/')
    a, b = walk(sub + '/place'), walk(mine + '/place')
    assert not (set(a) & set(b)), sorted(set(a) & set(b))[:5]
    rep_src = [l.split('\t')[1] for l in open(sub + '/last_map.tsv', encoding='utf-8').read().splitlines() if l.split('\t')[0] == REP]
    assert len(rep_src) == 1 and os.path.isfile(rep_src[0]), rep_src
    todo = dict(a); todo.update(b); todo[REP] = rep_src[0]
    for d in todo:
        assert (OK.match(d) or d == REP) and '..' not in d and ' ' not in d and not d.endswith(BAD), d
        assert not os.path.lexists(REPO + '/' + d), 'exists: ' + d
    assert not os.path.lexists(REPO + '/' + EV), 'the evidence folder exists already'
    n = 0; nbytes = 0
    for d in sorted(todo):
        data = open(todo[d], 'rb').read()
        p = REPO + '/' + d
        os.makedirs(os.path.dirname(p), mode=0o755, exist_ok=True)
        with open(p, 'xb') as f: f.write(data)
        os.chmod(p, 0o644); n += 1; nbytes += len(data)
    for dp, dn, fn in os.walk(REPO + '/' + EV): os.chmod(dp, 0o755)
    print('placed: %d files, %d bytes (subagent tree %d, session tree %d, the report 1)' % (n, nbytes, len(a), len(b)))
elif mode == '--manifest':
    files = walk(REPO + '/' + EV)
    assert 'MANIFEST.sha256' not in files
    rows = []
    for rel in sorted(files):
        data = open(files[rel], 'rb').read()
        assert ' ' not in rel
        rows.append('%s  %d  %s\n' % (sha(data), len(data), rel))
    text = ''.join(rows)
    with open(REPO + '/' + EV + '/MANIFEST.sha256', 'x', encoding='utf-8') as f: f.write(text)
    os.chmod(REPO + '/' + EV + '/MANIFEST.sha256', 0o644)
    print('manifest: %d lines, %d bytes, sha256 %s' % (len(rows), len(text.encode()), sha(text.encode())))
elif mode == '--paths':
    out = sys.argv[2]
    assert not out.startswith(REPO) and not os.path.exists(out)
    files = sorted(EV + '/' + r for r in walk(REPO + '/' + EV))
    paths = sorted(files + [REP, REC, SCRIPT])
    for p in paths: assert os.path.isfile(REPO + '/' + p), p
    open(out, 'x', encoding='utf-8').write('\n'.join(paths) + '\n')
    print('paths: %d (evidence %d, the report, the record, the script)' % (len(paths), len(files)))
else:
    raise SystemExit('unknown mode')
