"""Elaboration diagnostics of the 44 placed theorems of the m6-stage13-residual-components milestone (correction round
A2 of the orchestrating session). Two modes; each prints the files it opened.

  gen <diag dir>     Reads the three placed modules ONLY (BlankStage1213, Stage13ResidualTarget, Stage13Lookahead, in
                     this order). Every theorem is cut out VERBATIM: from its `theorem` line through the last non-blank
                     line before the next line that starts in column 0 (the next docstring, declaration or `end`);
                     the script asserts that each cut is a contiguous slice of its module's text, that there are 44,
                     and labels them [S1]..[S44] in module order. For each it writes <diag dir>/diag_S<n>.lean holding
                     exactly: `import TurmiteLean.Parity.All`, the two diagnostics options, `namespace S13Diag`,
                     `open TurmiteLean TurmiteLean.Parity Classical`, the theorem text, `end S13Diag`. Nothing else is
                     written; the directory must be new. No new term is formed: every line after the five header
                     lines but the last is a line of a placed module.
  table <diag dir> <out file>
                     Reads <diag dir>/diag_S<n>.lean and diag_S<n>_output.txt (the `lake env lean` output kept beside
                     each source) and writes a table: per theorem the error/warning line count and the COMPLETE lists
                     of names under "[reduction] unfolded declarations" and under "[kernel] unfolded declarations"
                     (the reducible and instance sections are not tabulated); then, for each of sixteen watched names,
                     the theorems whose reduction list or kernel list holds it. Names are matched after removing a
                     leading `TurmiteLean.Parity.` or `TurmiteLean.`. Reads nothing else; computes nothing about cells,
                     curves, laps, walks or configurations.
Usage: python3 -I elab_diag.py gen <new diag dir> | table <diag dir> <out file>"""
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODS = ['BlankStage1213', 'Stage13ResidualTarget', 'Stage13Lookahead']
WATCH = ['Exchanged', 'AttachedAt', 'OnCompanion', 'CompanionCell', 'GammaCell', 'OnGamma', 'StageAnchorFree',
         'lapSymbols', 'lapVisited', 'increment', 'visitCount', 'rotorOf', 'itinerary', 'tiling', 'lapIter',
         'visitedIter']
HEADER = ['import TurmiteLean.Parity.All', 'set_option diagnostics true', 'set_option diagnostics.threshold 0',
          'namespace S13Diag', 'open TurmiteLean TurmiteLean.Parity Classical']
opened = []


def rd(p):
    opened.append(p)
    return open(p, encoding='utf-8').read()


def cut_theorems():
    out = []
    for m in MODS:
        text = rd(os.path.join(REPO, 'TurmiteLean/Parity', m + '.lean'))
        lines = text.split('\n')
        i = 0
        while i < len(lines):
            mm = re.match(r'^theorem (\S+)', lines[i])
            if not mm:
                i += 1
                continue
            j = i + 1
            while j < len(lines) and (lines[j] == '' or lines[j][0] in ' \t'):
                j += 1
            k = j
            while k > i + 1 and lines[k - 1].strip() == '':
                k -= 1
            body = '\n'.join(lines[i:k])
            assert text.count(body) == 1, (m, mm.group(1))
            out.append((m, mm.group(1), i + 1, k, body))
            i = j
    assert len(out) == 44, len(out)
    return out


def gen(d):
    assert not os.path.lexists(d), d
    os.makedirs(d)
    for n, (m, name, a, b, body) in enumerate(cut_theorems(), 1):
        p = os.path.join(d, 'diag_S%d.lean' % n)
        open(p, 'w', encoding='utf-8').write('\n'.join(HEADER) + '\n' + body + '\nend S13Diag\n')
        print('[S%d] %s  %s.lean lines %d-%d -> %s' % (n, name, m, a, b, os.path.basename(p)))


def short(name):
    for pre in ('TurmiteLean.Parity.', 'TurmiteLean.'):
        if name.startswith(pre):
            return name[len(pre):]
    return name


def table(d, outp):
    rows = []
    for n in range(1, 45):
        src = rd(os.path.join(d, 'diag_S%d.lean' % n))
        name = re.search(r'^theorem (\S+)', src, re.M).group(1)
        out = rd(os.path.join(d, 'diag_S%d_output.txt' % n))
        errs = [l for l in out.split('\n') if re.search(r':\d+:\d+: (error|warning)', l)]
        msgs = []
        heads = []
        cur = None
        for line in out.split('\n'):
            if line.strip().endswith('[diag] Diagnostics'):
                msgs.append({})
                cur = None
                continue
            h = re.match(r'^\s*\[(\w+)\]\s+(.*?)\s*\(max: \d+, num: (\d+)\):?\s*$', line)
            if h:
                assert msgs, (n, line)
                cur = h.group(1) + ' ' + h.group(2).strip()
                assert cur not in msgs[-1], (n, cur)
                msgs[-1][cur] = []
                heads.append((len(msgs), cur, int(h.group(3))))
                continue
            e = re.match(r'^\s*\[(\w+)\]\s+(\S+)\s*↦\s*(\d+)\s*$', line)
            if e and cur is not None:
                msgs[-1][cur].append((e.group(2), int(e.group(3))))
        # completeness: every section holds exactly as many entries as its header's `num`
        for m, c, num in heads:
            assert len(msgs[m - 1][c]) == num, (n, m, c, num, len(msgs[m - 1][c]))
        red = [(m, msgs[m - 1].get('reduction unfolded declarations', [])) for m in range(1, len(msgs) + 1)]
        ker = [(m, msgs[m - 1].get('kernel unfolded declarations', [])) for m in range(1, len(msgs) + 1)]
        rows.append((n, name, len(errs), red, ker, len(msgs)))
    L = ['Elaboration diagnostics of the 44 placed theorems (elab_diag.py table, python3 -I). Each theorem was compiled',
         'ALONE by `lake env lean` from the repository, verbatim in A/diag/diag_S<n>.lean under `set_option diagnostics',
         'true` and `set_option diagnostics.threshold 0`; output A/diag/diag_S<n>_output.txt. Each output holds the',
         '"[diag] Diagnostics" messages numbered here in output order (message 1, message 2). Per theorem: the number of',
         'error/warning lines and of diagnostics messages, then, per message, the COMPLETE list under "[reduction]',
         'unfolded declarations" and under "[kernel] unfolded declarations" as printed (name ↦ count); the script',
         'asserts that every section holds exactly as many entries as its header\'s `num`. The reducible and instance',
         'sections are not tabulated.', '']
    for n, name, ne, red, ker, nm in rows:
        L.append('[S%d] %s  (error/warning lines: %d; diagnostics messages: %d)' % (n, name, ne, nm))
        for label, parts in (('reduction', red), ('kernel', ker)):
            for m, ents in parts:
                if ents:
                    L.append('    %s, message %d (%d): %s' % (label, m, len(ents),
                                                            ', '.join('%s ↦ %d' % x for x in ents)))
            if not any(ents for _, ents in parts):
                L.append('    %s: none listed' % label)
    L += ['', 'Listed for (watched names, in any message; matched after removing a leading TurmiteLean.Parity. or',
          'TurmiteLean.):']
    for w in WATCH:
        r = ['[S%d]' % n for n, _, _, red, _, _ in rows if any(short(x) == w for _, ents in red for x, _ in ents)]
        k = ['[S%d]' % n for n, _, _, _, ker, _ in rows if any(short(x) == w for _, ents in ker for x, _ in ents)]
        L.append('  %-16s reduction: %s; kernel: %s' % (w, ' '.join(r) or 'none', ' '.join(k) or 'none'))
    L += ['', 'theorems with an error or warning line: %s' % ([n for n, _, ne, _, _, _ in rows if ne] or 'none')]
    txt = '\n'.join(L) + '\n'
    open(outp, 'w', encoding='utf-8').write(txt)
    print(txt)


if __name__ == '__main__':
    if sys.argv[1] == 'gen':
        gen(sys.argv[2])
    else:
        table(sys.argv[2], sys.argv[3])
    print('files opened (%d):' % len(opened))
    for p in opened:
        print('  ' + p)
