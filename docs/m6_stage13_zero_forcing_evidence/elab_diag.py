"""Elaboration diagnostics (brief step 5(c)) of the 67 new declarations of the m6-stage13-zero-forcing milestone: the 24
theorems of PairChangeConstraints.lean and the 6 definitions and 37 theorems of Stage13ZeroForcing.lean. Adapted by this
milestone's agent from the previous milestone agent's elab_diag.py (a read-only model). Two modes; each prints the files
it opened (and gen the files it wrote).

  gen <diag dir>   Reads the two placed modules ONLY. Every declaration is cut out VERBATIM: from its `theorem` /
                   `def` / `noncomputable def` line through the last non-blank line before the next line that starts in
                   column 0; the script asserts that each cut is a contiguous slice of its module's text and that there
                   are 24 + 43. Labels: M1.01 … M1.24 for module 1 (module order), the fixed labels D1 … D6 / S1 … S37
                   for module 2 (taken from the statements file, in its order). For each it writes <diag dir>/diag_<label>
                   .lean holding exactly: the import of the declaration's own module (which provides every declaration
                   that precedes it), `namespace TurmiteLean.Parity.ZFDiag`, `open Classical`, `set_option diagnostics
                   true in`, `set_option diagnostics.threshold 0 in`, the declaration text, `end TurmiteLean.Parity.ZFDiag`.
                   The copy is declared in the nested namespace, so it does not clash with the original and resolves
                   names exactly as the original does (innermost namespace first, then TurmiteLean.Parity). The directory
                   must be new.
  table <diag dir> <statements file> <out file>
                   Reads <diag dir>/diag_<label>.lean and diag_<label>_output.txt (the `lake env lean` output kept beside
                   each source) and writes a table: per declaration the error/warning line count, the number of "[diag]
                   Diagnostics" messages, and the COMPLETE entries of every section of every message (name ↦ count);
                   the script asserts that each section holds exactly as many entries as its header's `num`. Then, for
                   each watched name of GROUP 1 (history-dependent, brief §0 (E1)) and GROUP 2 (symbolic definitions),
                   the declarations whose output lists it, and in which section. A name matches a watched word w when,
                   after removing a leading `TurmiteLean.Parity.` or `TurmiteLean.`, it is w or begins with `w.` (so that
                   auxiliaries such as `w._sunfold`, `w.match_1`, `w.eq_1` are caught). Reads nothing else.
Usage: python3 -I elab_diag.py gen <new diag dir> <statements_s13zf.md> | table <diag dir> <statements_s13zf.md> <out file>
(gen also reads the statements file, for the fixed labels of module 2.)"""
import os
import re
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
MODS = ['PairChangeConstraints', 'Stage13ZeroForcing']
GROUP1 = ['lapIter', 'visitedIter', 'lapSymbols', 'lapVisited', 'visitCount', 'increment', 'itinerary', 'Exchanged',
          'AttachedAt', 'OnGamma', 'OnCompanion', 'GammaCell', 'CompanionCell', 'stageRecord', 'stageCertificate',
          'historyParity', 'countersIter', 'returnTime', 'blank', 'emptyVisited', 'stage13Candidate', 'originIter']
GROUP2 = ['stage13Change', 'stage13Alternative', 'C13', 'Z13', 'HC13', 'Cor13', 'pairChange', 'changedField', 'memInd',
          'changeMask', 'bothArcs', 'toggleOn', 'AllOddCornerFreeResidual', 'StageAnchorFree', 'AdmissibleChange',
          'columnChangeParity', 'rowChangeParity', 'columnChangeCount', 'rowChangeCount', 'positionCount']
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
            mm = re.match(r'^(?:noncomputable )?(?:theorem|def) (\S+)', lines[i])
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
    assert sum(1 for d in out if d[0] == MODS[0]) == 24 and sum(1 for d in out if d[0] == MODS[1]) == 43, len(out)
    return out


def labels_for(decls, stmts_path):
    st = rd(stmts_path)
    fixed = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*', st)
    m2 = [d for d in decls if d[0] == MODS[1]]
    assert [n for _, n in fixed] == [d[1] for d in m2], 'module 2 names differ from the fixed names'
    labs = ['M1.%02d' % k for k in range(1, 25)] + [l for l, _ in fixed]
    return labs


def gen(d, stmts_path):
    assert not os.path.lexists(d), d
    os.makedirs(d)
    decls = cut_declarations()
    labs = labels_for(decls, stmts_path)
    for lab, (m, name, a, b, body) in zip(labs, decls):
        p = os.path.join(d, 'diag_%s.lean' % lab)
        hdr = ['import TurmiteLean.Parity.' + m, '', 'namespace TurmiteLean.Parity.ZFDiag', 'open Classical', '',
               'set_option diagnostics true in', 'set_option diagnostics.threshold 0 in']
        open(p, 'w', encoding='utf-8').write('\n'.join(hdr) + '\n' + body + '\n\nend TurmiteLean.Parity.ZFDiag\n')
        wrote.append(p)
        print('[%s] %s  %s.lean lines %d-%d -> %s' % (lab, name, m, a, b, os.path.basename(p)))


def short(name):
    for pre in ('TurmiteLean.Parity.', 'TurmiteLean.'):
        if name.startswith(pre):
            return name[len(pre):]
    return name


def hit(name, w):
    s = short(name)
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
    L = ['Elaboration diagnostics of the 67 new declarations (elab_diag.py table, python3 -I). Each declaration was',
         'compiled ALONE by `lake env lean` from the repository, verbatim in A/diag/diag_<label>.lean (its own module',
         'imported; the copy declared in namespace TurmiteLean.Parity.ZFDiag) under `set_option diagnostics true in` and',
         '`set_option diagnostics.threshold 0 in`; output A/diag/diag_<label>_output.txt. Per declaration: the number of',
         'error/warning lines and of "[diag] Diagnostics" messages, then per message EVERY section with its COMPLETE list',
         'as printed (name ↦ count); the script asserts that every section holds exactly as many entries as its header',
         'says (`num`). Labels: M1.nn = the nn-th theorem of PairChangeConstraints.lean; D/S = the fixed labels.', '']
    for lab, m, name, ne, msgs in rows:
        L.append('[%s] %s  (%s; error/warning lines: %d; diagnostics messages: %d)' % (lab, name, m, ne, len(msgs)))
        if not msgs:
            L.append('    no diagnostics message')
        for mi, sec in enumerate(msgs, 1):
            for c, ents in sec.items():
                L.append('    message %d, [%s] (%d): %s' % (mi, c, len(ents), ', '.join('%s ↦ %d' % x for x in ents)))
    for title, group in (('GROUP 1 (history-dependent, brief §0 (E1))', GROUP1), ('GROUP 2 (symbolic definitions)', GROUP2)):
        L += ['', 'Listed for, %s — per watched name, the declarations whose output lists it, with the section:' % title]
        for w in group:
            found = []
            for lab, m, name, ne, msgs in rows:
                secs = sorted({c for sec in msgs for c, ents in sec.items() for x, _ in ents if hit(x, w)})
                if secs:
                    found.append('[%s] (%s)' % (lab, '; '.join(secs)))
            L.append('  %-26s %s' % (w, ' '.join(found) or 'none'))
    g1 = [(lab, sorted({short(x) for sec in msgs for c, ents in sec.items() for x, _ in ents
                        if any(hit(x, w) for w in GROUP1)})) for lab, m, name, ne, msgs in rows]
    L += ['', 'declarations whose output lists a GROUP 1 name in any section: %s' %
          ([('[%s] ' % lab) + ', '.join(ns) for lab, ns in g1 if ns] or 'none')]
    L += ['declarations with an error or warning line: %s' % ([lab for lab, m, name, ne, msgs in rows if ne] or 'none')]
    txt = '\n'.join(L) + '\n'
    open(outp, 'w', encoding='utf-8').write(txt)
    wrote.append(outp)
    print(txt)


if __name__ == '__main__':
    if sys.argv[1] == 'gen':
        gen(sys.argv[2], sys.argv[3])
    else:
        table(sys.argv[2], sys.argv[3], sys.argv[4])
    print('files opened (%d):' % len(opened))
    for p in opened:
        print('  ' + p)
    print('files written (%d):' % len(wrote))
    for p in wrote:
        print('  ' + p)
