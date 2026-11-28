"""cite_check.py -- Phase 3: verify every tagged quotation of a pass against its source, and count its words.

Usage: python3 -I cite_check.py --repo REPO --open OPEN_DIR PASS_MD
A tagged quotation is a text in backticks immediately followed by [M2:<repository-relative path>:<n>] or
[M2:<path>:<n>-<m>] (lines n..m, each stripped of its indentation, joined by single spaces), or by [C:<n>] /
[C:<n>-<m>] (lines of OPEN/commission_vrc.txt). The quotation must be a contiguous part of the (joined, stripped)
source text. Only files this phase may read are opened: the Lean files of OPEN/lean_files_no_replay.txt, the two
reports, AGENTS.md and the commission's record. Prints every failure, the count of tagged quotations and of
failures, and the word count of the pass (whitespace-separated tokens, code spans and citations included).
Exit 0 iff there is no failure.
"""
import argparse, os, re, sys

ap = argparse.ArgumentParser()
ap.add_argument('--repo', required=True)
ap.add_argument('--open', required=True)
ap.add_argument('pass_md')
a = ap.parse_args()
allowed = {l.strip() for l in open(os.path.join(a.open, 'lean_files_no_replay.txt')) if l.strip()}
allowed |= {'docs/m2_plateau_first_contact_report.md', 'docs/m2_plateau_terminal_sliding_report.md', 'AGENTS.md',
            'docs/m2_verifier_repair_terminal_contact_instruction_verbatim.md'}
text = open(a.pass_md, encoding='utf-8').read()
cache = {}


def lines_of(kind, path):
    key = (kind, path)
    if key not in cache:
        if kind == 'C':
            p = os.path.join(a.open, 'commission_vrc.txt')
        else:
            if path not in allowed:
                raise ValueError(f'not a file this phase may read: {path}')
            p = os.path.join(a.repo, path)
        cache[key] = open(p, encoding='utf-8').read().split('\n')
    return cache[key]


pat = re.compile(r'`([^`]+)`\[(M2|C):([^\]]+)\]')
n, failures = 0, []
for m in pat.finditer(text):
    n += 1
    quote, kind, ref = m.group(1), m.group(2), m.group(3)
    try:
        if kind == 'C':
            path, rng = 'commission', ref
        else:
            path, rng = ref.rsplit(':', 1)
        lo, hi = (rng.split('-', 1) if '-' in rng else (rng, rng))
        lo, hi = int(lo), int(hi)
        src = lines_of(kind, path)
        assert 1 <= lo <= hi <= len(src), f'line range {lo}-{hi} outside 1-{len(src)}'
        joined = ' '.join(l.strip() for l in src[lo - 1:hi])
        if quote not in joined:
            failures.append((m.group(0), f'not found in {path}:{lo}-{hi}: {joined[:300]!r}'))
    except Exception as e:
        failures.append((m.group(0), f'error: {e}'))
for tag, why in failures:
    print(f'FAIL {tag[:160]}\n     {why}')
words = len(text.split())
print(f'tagged quotations: {n}; failures: {len(failures)}; words in {os.path.basename(a.pass_md)}: {words}')
sys.exit(0 if not failures else 1)
