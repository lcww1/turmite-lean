"""Elaboration diagnostics (brief step 5(b)) of the 38 new declarations of the m6-stage13-reachability-exclusion
milestone: the 5 theorems of ReturnChronology.lean, the 25 of Stage13ReturnWindow.lean and the 8 of
Stage13ReachabilityExclusion.lean. Adapted from the previous Lean milestone's elab_diag.py (a read-only model). Three
modes; each prints the files it opened (and wrote / the commands it ran).

  gen <diag dir> <statements>  Reads the three placed modules and the statements file ONLY. Every declaration is cut out
                   VERBATIM: from its `theorem` line through the last non-blank line before the next line that starts in
                   column 0; the script asserts that each cut is a contiguous slice of its module's text and that there
                   are 5 + 25 + 8. Labels: the fixed labels S1 … S23 for the fixed theorems; H1.nn / H2.nn for the
                   helpers of modules 1 / 2 (module order). For each it writes <diag dir>/diag_<label>.lean holding
                   exactly: the import of the declaration's own module (which provides every declaration that precedes
                   it), `namespace TurmiteLean.Parity.RXDiag`, `open Classical`, `set_option diagnostics true in`,
                   `set_option diagnostics.threshold 0 in`, the declaration text, `end TurmiteLean.Parity.RXDiag`. The
                   copy is declared in the nested namespace, so it does not clash with the original and resolves names
                   as the original does (innermost namespace first, then TurmiteLean.Parity). The directory must be new.
  run <diag dir>   Runs, for each diag_<label>.lean in label order, `lake env lean <absolute path>` with the repository as
                   the working directory (subprocess cwd), output to diag_<label>_output.txt beside it; prints each
                   command, its exit status and seconds.
  table <diag dir> <statements> <out file>
                   Reads diag_<label>.lean and diag_<label>_output.txt and writes the table: per declaration the
                   error/warning line count, the number of "[diag] Diagnostics" messages and the COMPLETE entries of
                   every section of every message (name ↦ count); the script asserts that each section holds exactly as
                   many entries as its header's `num`. Then, for each WATCHED name of the brief's step 5(b), the
                   declarations whose output lists it, with the section. A name matches a watched word w when, after
                   removing a leading `TurmiteLean.Parity.` or `TurmiteLean.`, it is w or begins with `w.` (so that
                   auxiliaries `w._sunfold`, `w.match_1`, `w.eq_1` are caught); `blankStage` matches every name that
                   begins with it.
Usage: python3 -I elab_diag.py gen <new diag dir> <statements_s13rx.md> | run <diag dir> |
       table <diag dir> <statements_s13rx.md> <out file>"""
import os
import re
import subprocess
import sys
import time

REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODS = ['ReturnChronology', 'Stage13ReturnWindow', 'Stage13ReachabilityExclusion']
COUNTS = {'ReturnChronology': 5, 'Stage13ReturnWindow': 25, 'Stage13ReachabilityExclusion': 8}
WATCHED = ['lapIter', 'visitedIter', 'lapVisited', 'lapSymbols', 'itinerary', 'visitCount', 'W', 'step', 'returnTime',
           'countersIter', 'historyParity', 'stageRecord', 'blank', 'stage13Alternative', 'stage13Change',
           'changedField', 'blankStage13', 'blankStage12', 'blankCore', 'blankRing', 'blankLap10Trace',
           'blankReturnChange', 'BlankReturnDataEq', 'AdmissibleChange', 'GammaCell', 'GammaCells', 'AttachedCells',
           'UntouchedDuring', 'alternatingSum', 'columnChangeParity']
STRICT = ['lapIter', 'visitedIter', 'lapVisited', 'lapSymbols', 'itinerary', 'visitCount', 'W', 'step', 'returnTime',
          'countersIter', 'historyParity', 'blankStage', 'blankCore', 'blankRing', 'blankLap10Trace']
opened, wrote = [], []


def rd(p):
    opened.append(p)
    return open(p, encoding='utf-8').read()


def cut_declarations():
    out = []
    for m in MODS:
        text = rd(os.path.join(REPO, 'TurmiteLean/Parity', m + '.lean'))
        lines = text.split('\n')
        i = 0
        while i < len(lines):
            mm = re.match(r'^theorem (\S+)', lines[i])
            if not mm:
                assert not re.match(r'^(noncomputable |def |abbrev |lemma )', lines[i]), lines[i]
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
    for m in MODS:
        assert sum(1 for d in out if d[0] == m) == COUNTS[m], (m, sum(1 for d in out if d[0] == m))
    return out


def labels_for(decls, stmts_path):
    st = rd(stmts_path)
    fixed = dict((n, l) for l, n in re.findall(r'\*\*\[(S\d+)\] ([A-Za-z0-9_]+)\*\*', st))
    assert len(fixed) == 23
    labs, hc = [], {'ReturnChronology': 0, 'Stage13ReturnWindow': 0}
    for m, name, a, b, body in decls:
        if name in fixed:
            labs.append(fixed[name])
        else:
            assert m in hc, (m, name)
            hc[m] += 1
            labs.append('H%d.%02d' % (MODS.index(m) + 1, hc[m]))
    assert sorted(l for l in labs if l.startswith('S')) == sorted(fixed.values())
    return labs


def gen(d, stmts_path):
    assert not os.path.lexists(d), d
    os.makedirs(d)
    decls = cut_declarations()
    labs = labels_for(decls, stmts_path)
    for lab, (m, name, a, b, body) in zip(labs, decls):
        p = os.path.join(d, 'diag_%s.lean' % lab)
        hdr = ['import TurmiteLean.Parity.' + m, '', 'namespace TurmiteLean.Parity.RXDiag', 'open Classical', '',
               'set_option diagnostics true in', 'set_option diagnostics.threshold 0 in']
        open(p, 'w', encoding='utf-8').write('\n'.join(hdr) + '\n' + body + '\n\nend TurmiteLean.Parity.RXDiag\n')
        wrote.append(p)
        print('[%s] %s  %s.lean lines %d-%d -> %s' % (lab, name, m, a, b, os.path.basename(p)))


def order_key(lab):
    if lab.startswith('S'):
        return (1, int(lab[1:]))
    return (0, lab)


def run(d):
    files = sorted((f for f in os.listdir(d) if re.match(r'^diag_[A-Z0-9.]+\.lean$', f)),
                   key=lambda f: order_key(f[5:-5]))
    print('diag files to compile: %d' % len(files))
    for f in files:
        p = os.path.join(d, f)
        outp = p[:-5] + '_output.txt'
        cmd = ['lake', 'env', 'lean', p]
        t0 = time.time()
        r = subprocess.run(cmd, cwd=REPO, capture_output=True)
        dt = time.time() - t0
        open(outp, 'wb').write(r.stdout + r.stderr)
        wrote.append(outp)
        print('cwd=%s; %s; exit %d; %.1f s' % (REPO, ' '.join(cmd), r.returncode, dt))


def short(name):
    for pre in ('TurmiteLean.Parity.', 'TurmiteLean.'):
        if name.startswith(pre):
            return name[len(pre):]
    return name


def hit(name, w):
    s = short(name)
    if w == 'blankStage':
        return s.startswith('blankStage')
    return s == w or s.startswith(w + '.')


def table(d, stmts_path, outp):
    decls = cut_declarations()
    labs = labels_for(decls, stmts_path)
    rows = []
    for lab, (m, name, a, b, body) in zip(labs, decls):
        src = rd(os.path.join(d, 'diag_%s.lean' % lab))
        assert body in src, lab
        out = rd(os.path.join(d, 'diag_%s_output.txt' % lab))
        errs = [l for l in out.split('\n') if re.search(r':\d+:\d+: (error|warning)', l)]
        msgs, heads, cur = [], [], None
        for line in out.split('\n'):
            if line.strip().endswith('[diag] Diagnostics'):
                msgs.append({})
                cur = None
                continue
            h = re.match(r'^\s*\[(\w+)\]\s+(.*?)\s*\(max: \d+, num: (\d+)\):?\s*$', line)
            if h:
                assert msgs, (lab, line)
                cur = h.group(1) + ' ' + h.group(2).strip()
                assert cur not in msgs[-1], (lab, cur)
                msgs[-1][cur] = []
                heads.append((len(msgs), cur, int(h.group(3))))
                continue
            e = re.match(r'^\s*\[(\w+)\]\s+(\S+)\s*↦\s*(\d+)\s*$', line)
            if e and cur is not None:
                msgs[-1][cur].append((e.group(2), int(e.group(3))))
        for mi, c, num in heads:
            assert len(msgs[mi - 1][c]) == num, (lab, mi, c, num, len(msgs[mi - 1][c]))
        rows.append((lab, m, name, len(errs), msgs))
    L = ['Elaboration diagnostics of the 38 new declarations (elab_diag.py table, python3 -I). Each declaration was',
         'compiled ALONE by `lake env lean` from the repository, verbatim in A/diag/diag_<label>.lean (its own module',
         'imported; the copy declared in namespace TurmiteLean.Parity.RXDiag) under `set_option diagnostics true in` and',
         '`set_option diagnostics.threshold 0 in`; output A/diag/diag_<label>_output.txt. Per declaration: the number of',
         'error/warning lines and of "[diag] Diagnostics" messages, then per message EVERY section with its COMPLETE list',
         'as printed (name ↦ count); the script asserts that every section holds exactly as many entries as its header',
         'says (`num`). Labels: S1-S23 the fixed labels; H1.nn / H2.nn the helpers of modules 1 / 2 in module order.', '']
    for lab, m, name, ne, msgs in rows:
        L.append('[%s] %s  (%s; error/warning lines: %d; diagnostics messages: %d)' % (lab, name, m, ne, len(msgs)))
        if not msgs:
            L.append('    no diagnostics message')
        for mi, sec in enumerate(msgs, 1):
            for c, ents in sec.items():
                L.append('    message %d, [%s] (%d): %s' % (mi, c, len(ents), ', '.join('%s ↦ %d' % x for x in ents)))
    L += ['', 'WATCHED names (brief step 5(b)) — per name, the declarations whose output lists it, with the section(s):']
    for w in WATCHED + ['blankStage']:
        found = []
        for lab, m, name, ne, msgs in rows:
            secs = sorted({'%s: %s' % (c, ', '.join(sorted({x for x, _ in ents if hit(x, w)})))
                           for sec in msgs for c, ents in sec.items() if any(hit(x, w) for x, _ in ents)})
            if secs:
                found.append('[%s] (%s)' % (lab, '; '.join(secs)))
        L.append('  %-20s %s' % (w, ' '.join(found) or 'none'))
    strict = []
    for lab, m, name, ne, msgs in rows:
        ns = sorted({short(x) for sec in msgs for c, ents in sec.items() for x, _ in ents
                     if any(hit(x, w) for w in STRICT)})
        if ns:
            strict.append(('[%s] ' % lab) + ', '.join(ns))
    L += ['', 'declarations whose output lists, in ANY section, one of %s: %s' % (STRICT, strict or 'none')]
    L += ['declarations with an error or warning line: %s' % ([lab for lab, m, name, ne, msgs in rows if ne] or 'none')]
    txt = '\n'.join(L) + '\n'
    open(outp, 'w', encoding='utf-8').write(txt)
    wrote.append(outp)
    print(txt)


if __name__ == '__main__':
    if sys.argv[1] == 'gen':
        gen(sys.argv[2], sys.argv[3])
    elif sys.argv[1] == 'run':
        run(sys.argv[2])
    else:
        table(sys.argv[2], sys.argv[3], sys.argv[4])
    print('files opened (%d):' % len(opened))
    for p in opened:
        print('  ' + p)
    print('files written (%d):' % len(wrote))
    for p in wrote:
        print('  ' + p)
