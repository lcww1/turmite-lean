# check_tags.py — the subagent's checker (python3 -I). Reads only; writes only the output file it is given.
# Usage:
#   python3 -I check_tags.py tags  <out> <commission_gka.txt> <repo> <file> [<file> ...]
#   python3 -I check_tags.py words <out> <file>
# tags: every backticked string followed by [M2:<path>:<line>] or [C:<line>] must occur verbatim on that line
# (repository files read in the working tree, which equals b6363a65 for every cited path: checked separately by
# git diff); backticked strings without a tag are listed; the six closed modules are refused; docs/ lines must lie
# in the permitted ranges. words: whitespace-separated words in all and per "## " part.
import os, re, sys

CLOSED = {'TurmiteLean/Parity/' + n for n in ['BlankReplayCandidates.lean', 'BlankReplayCorrespondence.lean',
          'BlankReplayCoverage.lean', 'BlankReplayObservation.lean', 'BlankReplayState.lean', 'ReplayTraversal.lean']}
DOCS = {'docs/m2_verifier_repair_terminal_contact_report.md': (76, 156),
        'docs/m2_audit_names_guard_identity_anchor_e_report.md': (86, 103)}
TAG = re.compile(r'`([^`\n]*)`(\[(M2|C):([^\]]+)\])?')


def getline(repo, path, n):
    with open(os.path.join(repo, path), encoding='utf-8') as fh:
        for i, ln in enumerate(fh, 1):
            if i == n:
                return ln.rstrip('\n')
    return None


def tags(out, comm, repo, files):
    cl = open(comm, encoding='utf-8').read().split('\n')
    lines, total_bad, cited = [], 0, set()
    for f in files:
        t = open(f, encoding='utf-8').read()
        cnt = {'lean': 0, 'docs': 0, 'C': 0}
        bad, untagged = [], []
        for m in TAG.finditer(t):
            q, tag, kind, ref = m.groups()
            if tag is None:
                untagged.append(q[:50])
                continue
            if kind == 'C':
                cnt['C'] += 1
                n = int(ref)
                if not (1 <= n <= len(cl) and q in cl[n - 1]):
                    bad.append(('C', ref, q[:60]))
                continue
            path, _, ln = ref.rpartition(':')
            if path in CLOSED:
                raise SystemExit('closed module cited: ' + path)
            n = int(ln)
            if path.startswith('docs/'):
                lo, hi = DOCS[path]
                if not lo <= n <= hi:
                    raise SystemExit('docs line outside the permitted range: ' + ref)
                cnt['docs'] += 1
            elif path.startswith('TurmiteLean/'):
                cnt['lean'] += 1
            else:
                raise SystemExit('unexpected path: ' + path)
            cited.add(path)
            got = getline(repo, path, n)
            if got is None or q not in got:
                bad.append((path, ln, q[:60]))
        total_bad += len(bad)
        lines.append('%s: tags %d %s; failed %d; untagged backtick spans %d'
                     % (os.path.basename(f), sum(cnt.values()), cnt, len(bad), len(untagged)))
        for b in bad:
            lines.append('  FAIL %s' % (b,))
        for u in untagged:
            lines.append('  UNTAGGED %s' % u)
    lines.append('distinct cited repository files: %d' % len(cited))
    lines.append('cited: ' + ' '.join(sorted(cited)))
    lines.append('RESULT: ' + ('PASS' if total_bad == 0 else 'FAIL'))
    open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
    print('\n'.join(l for l in lines if not l.startswith('cited: ')))


def words(out, f):
    t = open(f, encoding='utf-8').read()
    parts, cur = [], ['(before the first part)', []]
    for ln in t.split('\n'):
        if ln.startswith('## '):
            parts.append(cur)
            cur = [ln[3:].strip(), []]
        cur[1].append(ln)
    parts.append(cur)
    lines = ['words in all: %d' % len(t.split())]
    for name, body in parts:
        lines.append('%6d  %s' % (len(' '.join(body).split()), name))
    open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'tags':
        tags(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:])
    elif mode == 'words':
        words(sys.argv[2], sys.argv[3])
    else:
        raise SystemExit('mode?')
