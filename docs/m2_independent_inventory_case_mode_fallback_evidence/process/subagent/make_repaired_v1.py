"""make_repaired_v1.py -- builds the two repaired files of Phase 1 (M2 branch
lean/m2-independent-inventory-case-mode-fallback-2026-11-29) in scratch, by EXACT replacements on the parent
scripts/verify_parity.sh as committed at ccf81af0 (each replacement's old text must occur exactly once), and by a byte
copy of the driver text (written by the Phase 1 subagent, frozen) after checks. Nothing is written into the repository.

Usage: python3 -I make_repaired_v1.py [--out-dir D] [--tag T] [--driver-src F]
  defaults: D = this script's folder (A), T = v1, F = A/KernelReference_src.lean
  writes (opened 'x', never overwritten): D/verify_parity_repaired_T.sh, D/KernelReference_T.lean,
  D/verifier_diff_T.txt (diff -u, labels parent/... and repaired/...), D/driver_newfile_diff_T.txt (diff -u -N against
  /dev/null), D/make_repaired_T_output.txt (this script's checks)
Checks: each old text occurs once; the parent's sha256; sh -n; both Python here-documents compile and are ASCII; the
final block (the second here-document) byte-identical to the parent's; the guard here-document identical to the
parent's before the name-equivalence comment and from `    if same and unknown:` to its end; the driver text ASCII,
LF-only, without backslash or tab, passing both patterns of the terminal-sliding source scan; the producer
(KernelAudit.lean) unchanged: the parent's copy cmp-identical to the repository's working file.
This file is ASCII.
"""
import argparse, hashlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
OPEN = os.path.join(os.path.dirname(HERE), 'iif_inputs_open')
REPO = '/Users/liamwelsh/Claude/turmite-lean'
ap = argparse.ArgumentParser()
ap.add_argument('--out-dir', default=HERE)
ap.add_argument('--tag', default='v1')
ap.add_argument('--driver-src', default=os.path.join(HERE, 'KernelReference_src.lean'))
opts = ap.parse_args()
OUT = os.path.realpath(opts.out_dir)
assert not OUT.startswith(REPO + os.sep) and OUT != REPO
os.makedirs(OUT, exist_ok=True)
T = opts.tag
PARENT = os.path.join(OPEN, 'verify_parity_ccf81af0.sh')
PARENT_KA = os.path.join(OPEN, 'KernelAudit_ccf81af0.lean')
LOG = open(os.path.join(OUT, f'make_repaired_{T}_output.txt'), 'x', encoding='utf-8')
FAILS = []


def say(line):
    LOG.write(line + '\n')
    print(line)


def check(what, ok):
    say(('PASS ' if ok else 'FAIL ') + what)
    if not ok:
        FAILS.append(what)


parent = open(PARENT, 'rb').read()
check('parent verify_parity.sh sha256 is that of ccf81af0', hashlib.sha256(parent).hexdigest()
      == '11a31169c071babbbefc48ac6b5ac2e8b9ad7bfec20c3feb4f63759c566c658c')
text = parent.decode('utf-8')   # the parent is UTF-8 (an em dash in its usage comment); its here-documents are ASCII
lines = text.split('\n')


def block(a, b, first, last):
    """Lines a..b (1-based, inclusive) of the parent, checked by their first and last words."""
    s = '\n'.join(lines[a - 1:b]) + '\n'
    assert lines[a - 1].startswith(first) and lines[b - 1].endswith(last), (a, b, lines[a - 1][:60], lines[b - 1][-60:])
    return s


# ---------------------------------------------------------------------------------------------- the replacements
OLD_HEADER = block(70, 87, '# A path at or beneath docs/F', 'an unrelated fresh destination is accepted in every mode.')
NEW_HEADER = '''# A path at or beneath docs/F, F being the component of the resolved destination directly beneath docs/, is also
# refused when F differs in spelling from a reserved name docs/N but F and N would name the same entry of docs/ (name
# equivalence in the directory where the name is looked up). A lookup of an entry of docs/ (lstat, no final link
# followed) has three outcomes (F1): found, with its device and inode; absent, the error ENOENT and no other; failed,
# any other error (EIO, EACCES, ...), which is never read as an absent entry. The lookups of docs/F and docs/N decide
# (F3): both found, the same entry exactly when device and inode agree; one found and the other absent, different
# entries; either failed, the file system gave no answer for the pair, which is treated as an unknown case mode is
# treated (E3); both absent, the case mode of docs/ decides, established by read-only queries alone (no entry is
# created):
# (E1) on Darwin, pathconf of the resolved docs/ with _PC_CASE_SENSITIVE (the key os.pathconf_names['PC_CASE_SENSITIVE']
# where the host Python has it, else 11, the value in the SDK's sys/unistd.h): a result > 0 means case-sensitive,
# exactly 0 case-insensitive, and an error, a negative or any other result does not establish the mode (another
# platform makes no such query: 11 means something else there); (E2) otherwise, the documented read-only fallback
# (F2): the first entry of docs/ (sorted) whose name holds an ASCII letter, and no later one, is looked up itself,
# then with those letters in the other case, then itself again; the swapped spelling found as that same entry (the
# same device and inode) means case-insensitive, absent or found as another entry case-sensitive, while a docs/ that
# cannot be listed or holds no such entry, the entry not found at one of its two looks or changed between them, or a
# failed swapped lookup leaves the mode unknown; (E3) case-sensitive: F and N are different names; case-insensitive:
# they are equivalent exactly when they agree after Unicode case folding applied after canonical decomposition;
# unknown, or a failed lookup of the pair: that same comparison decides, so an ambiguous spelling of a reserved name is
# refused, and the refusal says that the case mode of docs/ could not be established. So on a case-insensitive volume
# an equivalent spelling of a reserved name, and every path beneath it, is refused even where the reserved directory
# is absent; on a case-sensitive volume a fresh case-distinct sibling is a different name, protected in its own right
# once a run has written into it (R3; R2 too if its name ends in _evidence in any case); an unrelated fresh destination
# is accepted in every mode, and a failed lookup refuses no spelling that does not agree with a reserved name after
# decomposition and case folding.
'''
OLD_USAGE = '# identities determine.\n# Nothing outside turmite-lean is read or written.\n'
NEW_USAGE = '''# identities determine.
# Before those checks, and before the signatures are written, an independent inventory compares both files with what
# the current environment requires (V7): scripts/plateau_terminal_sliding/KernelReference.lean, a separate Lean
# process that imports the same built modules but neither imports, reads nor runs the audit script (it has its own
# copy of the encoding helpers), enumerates the environment afresh by defining module (private and generated
# constants included; an unproved project declaration stops it), calls collectAxioms for each and derives, in memory,
# in the established order and format, the identity stream and the transcript that this environment requires, its
# count included; only then does it read the two delivered files, by the paths in TURMITE_LEAN_REFERENCE_STREAM and
# TURMITE_LEAN_REFERENCE_TRANSCRIPT, and compare each with its required bytes. A difference, a variable not set or a
# file that cannot be read ends the run with a diagnostic of the first discrepancy (V7); agreement prints one line
# with the live count. It writes nothing.
# Nothing outside turmite-lean is read or written.
'''
OLD_COMMENT = block(211, 226, '# Name equivalence in docs/', '# queries are made (pathconf, lstat, listdir); no probe entry is created.')
NEW_COMMENT = '''# Name equivalence in docs/, the directory where F, the component of the resolved destination directly beneath docs/,
# is looked up: a reserved name docs/N spelled differently from F reserves docs/F and every path beneath it when F and
# N would name the same entry of docs/. (F1) entry() looks docs/X up with lstat (no final link followed) and answers
# ('found', device, inode), ('absent',) for the error ENOENT and no other, or ('failed', errno) for any other error
# (EIO, EACCES, ...): a failed lookup is never read as an absent entry. (F3) For F and N: both found, the same entry
# exactly when device and inode agree; one found and the other absent, different entries; either failed, the file
# system gave no answer for the pair, which is treated as an unknown mode is treated (E3); both absent, the case mode
# of docs/ answers, established once and by read-only queries only: (E1) on Darwin, os.pathconf of the resolved
# docs/ with _PC_CASE_SENSITIVE (os.pathconf_names['PC_CASE_SENSITIVE'] where the host Python has the key, otherwise
# 11, its value in the SDK's sys/unistd.h): > 0 is case-sensitive, exactly 0 case-insensitive; an OSError, a negative
# or any other result establishes nothing (no such query on any other platform, where 11 means something else).
# (E2, F2) The documented read-only fallback: the first entry of docs/ (sorted) whose name holds an ASCII letter, and
# no later one, is looked up (i) itself, (ii) with the case of those letters swapped, (iii) itself again. Unknown when
# docs/ cannot be listed or holds no such entry, when (i) or (iii) is not found or the two differ in device or inode
# (the entry disappeared or changed during the comparison), or when (ii) failed; otherwise (ii) found with the
# entry's own device and inode is case-insensitive, and (ii) absent or found as another entry case-sensitive.
# (E3) Case-sensitive: F and N are different names. Case-insensitive: they are the same entry exactly when they agree
# after canonical decomposition (NFD) followed by Unicode case folding (casefold), a comparison that can only
# over-protect. Unknown, or a failed lookup of the pair: the same comparison protects -- F is refused exactly when it
# agrees with N after NFD and casefold, and the refusal says that the case mode of docs/ could not be established --
# while unrelated fresh destinations stay accepted. Only lookups and queries are made (pathconf, lstat, listdir); no
# probe entry is created.
'''
OLD_IMPORT = 'import unicodedata\n'
NEW_IMPORT = 'import errno, unicodedata\n'
OLD_ENTRY = '''    except OSError:
        return None
    return (st.st_dev, st.st_ino)
'''
NEW_ENTRY = '''    except OSError as error:
        return ('absent',) if error.errno == errno.ENOENT else ('failed', error.errno)
    return ('found', st.st_dev, st.st_ino)
'''
OLD_FALLBACK = '''        if probe != name and entry(name) is not None:
            return 'insensitive' if entry(probe) == entry(name) else 'sensitive'
'''
NEW_FALLBACK = '''        if probe != name:
            original, swapped, again = entry(name), entry(probe), entry(name)
            if original[0] != 'found' or again != original or swapped[0] == 'failed':
                return 'unknown'
            return 'insensitive' if swapped == original else 'sensitive'
'''
OLD_LOOP = '''    if here is not None or there is not None:
        same = here is not None and here == there
'''
NEW_LOOP = '''    if here[0] == 'failed' or there[0] == 'failed':
        unknown = True
        same = (unicodedata.normalize('NFD', first).casefold() == unicodedata.normalize('NFD', other).casefold())
    elif here[0] == 'found' or there[0] == 'found':
        same = here == there
'''
DRIVER_LINE = ('TURMITE_LEAN_REFERENCE_STREAM="$EVIDENCE/plateau_terminal_sliding_kernel_identities.txt" '
               'TURMITE_LEAN_REFERENCE_TRANSCRIPT="$EVIDENCE/plateau_terminal_sliding_kernel_axiom_audit.txt" '
               'lake env lean scripts/plateau_terminal_sliding/KernelReference.lean')
OLD_STAGE = 'KernelAudit.lean > "$EVIDENCE/plateau_terminal_sliding_kernel_axiom_audit.txt"\n'
NEW_STAGE = OLD_STAGE + DRIVER_LINE + '\n'
REPLACEMENTS = [('header comment (lines 70-87): F1-F3', OLD_HEADER, NEW_HEADER),
                ('usage comment (after line 118): V7', OLD_USAGE, NEW_USAGE),
                ('code comment (lines 211-226): F1-F3', OLD_COMMENT, NEW_COMMENT),
                ('import (line 227)', OLD_IMPORT, NEW_IMPORT),
                ('entry() (lines 232-234): F1', OLD_ENTRY, NEW_ENTRY),
                ('fallback (lines 251-252): F2', OLD_FALLBACK, NEW_FALLBACK),
                ('loop (lines 261-262): F3', OLD_LOOP, NEW_LOOP),
                ('terminal-sliding stage (after line 333): the driver line', OLD_STAGE, NEW_STAGE)]
new = text
for what, old, rep in REPLACEMENTS:
    check(f'replacement "{what}": the old text occurs exactly once in the parent', text.count(old) == 1 and new.count(old) == 1)
    new = new.replace(old, rep, 1)
check('every replacement text is ASCII', all(ord(c) < 128 for _, _, rep in REPLACEMENTS for c in rep))
check('the repaired file is UTF-8 with exactly the parent\'s non-ASCII characters',
      [c for c in new if ord(c) > 127] == [c for c in text if ord(c) > 127])
long_comments = [i + 1 for i, l in enumerate(new.split('\n')) if l.startswith('#') and len(l) > 120]
check(f'no comment line of the repaired file is longer than 120 characters ({long_comments})', not long_comments)
VERIFIER_OUT = os.path.join(OUT, f'verify_parity_repaired_{T}.sh')
with open(VERIFIER_OUT, 'xb') as f:
    f.write(new.encode('utf-8'))
say(f'wrote {VERIFIER_OUT}: {len(new.encode())} bytes, {new.count(chr(10))} lines, sha256 '
    f'{hashlib.sha256(new.encode()).hexdigest()}')

# ---------------------------------------------------------------------------------------------- the driver (copy)
drv = open(opts.driver_src, 'rb').read()
dtext = drv.decode('utf-8')
check('driver: ASCII only', all(b < 128 for b in drv))
check('driver: LF only, ends with exactly one LF', b'\r' not in drv and drv.endswith(b'\n') and not drv.endswith(b'\n\n'))
check('driver: no backslash and no tab', b'\\' not in drv and b'\t' not in drv)
check('driver: scan pattern 1 of lines 461-462 (forbidden words) finds nothing',
      not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', dtext))
check('driver: scan pattern 2 of line 465 (#eval, #reduce) finds nothing', not re.search(r'#eval|#reduce', dtext))
check('driver: imports exactly TurmiteLean.Highways.PlateauTerminalSliding.Terminal and Lean',
      [l for l in dtext.split('\n') if l.startswith('import ')]
      == ['import TurmiteLean.Highways.PlateauTerminalSliding.Terminal', 'import Lean'])
check('driver: does not name the producer file except in comments',
      all('KernelAudit' not in l or l.lstrip().startswith('--') for l in dtext.split('\n')))
DRIVER_OUT = os.path.join(OUT, f'KernelReference_{T}.lean')
with open(DRIVER_OUT, 'xb') as f:
    f.write(drv)
say(f'wrote {DRIVER_OUT}: a byte copy of {opts.driver_src}; {len(drv)} bytes, {dtext.count(chr(10))} lines, sha256 '
    f'{hashlib.sha256(drv).hexdigest()}')

# ---------------------------------------------------------------------------------------------- structural checks
def heredocs(s):
    ls = s.split('\n')
    out = []
    for start in (i for i, l in enumerate(ls) if l.endswith("<<'PY'")):
        end = ls.index('PY', start + 1)
        out.append((ls[start], '\n'.join(ls[start + 1:end]) + '\n'))
    return out


hp, hr = heredocs(text), heredocs(new)
check(f'both files hold two Python here-documents (parent {len(hp)}, repaired {len(hr)})', len(hp) == 2 and len(hr) == 2)
for (opener, body), label in zip(hr, ('guard', 'final block')):
    try:
        compile(body, label, 'exec')
        ok = True
    except SyntaxError as e:
        ok = False
        say(f'  SyntaxError in the {label}: {e}')
    check(f'the repaired {label} here-document compiles ({len(body.splitlines())} lines) and is ASCII',
          ok and all(ord(c) < 128 for c in body))
check('the repaired final block (second here-document, with its opening line) is byte-identical to the parent\'s',
      hp[1] == hr[1])
gp, gr = hp[0][1], hr[0][1]
cut = '# Name equivalence in docs/'
check('the guard is identical to the parent\'s up to the name-equivalence comment',
      gp.split(cut)[0] == gr.split(cut)[0] and gp.count(cut) == 1 and gr.count(cut) == 1)
tail = '    if same and unknown:'
check('the guard is identical to the parent\'s from `    if same and unknown:` to its end (both refusal texts, print)',
      gp[gp.index(tail):] == gr[gr.index(tail):])
r = subprocess.run(['sh', '-n', VERIFIER_OUT], capture_output=True, text=True)
check(f'sh -n on the repaired verifier: exit {r.returncode}, stderr {r.stderr!r}', r.returncode == 0 and r.stderr == '')
r = subprocess.run(['sh', '-n', PARENT], capture_output=True, text=True)
check(f'sh -n on the parent (for comparison): exit {r.returncode}', r.returncode == 0)
check('the repaired verifier carries the driver line exactly once, right after the producer line',
      new.split('\n').count(DRIVER_LINE) == 1
      and new.split('\n')[new.split('\n').index(DRIVER_LINE) - 1].endswith(OLD_STAGE.rstrip('\n')))
r = subprocess.run(['cmp', PARENT_KA, os.path.join(REPO, 'scripts', 'plateau_terminal_sliding', 'KernelAudit.lean')],
                   capture_output=True, text=True)
check(f'the producer is NOT changed: cmp of the parent copy and the repository\'s working file: exit {r.returncode}',
      r.returncode == 0)
check('the driver line names no file but the driver and the two delivered files',
      re.findall(r'[\w./$"]+\.(?:txt|lean)', DRIVER_LINE) == ['"$EVIDENCE/plateau_terminal_sliding_kernel_identities.txt',
                                                              '"$EVIDENCE/plateau_terminal_sliding_kernel_axiom_audit.txt',
                                                              'scripts/plateau_terminal_sliding/KernelReference.lean'])

# ---------------------------------------------------------------------------------------------- the diffs
DIFF = os.path.join(OUT, f'verifier_diff_{T}.txt')
r = subprocess.run(['diff', '-u', '--label', 'parent/scripts/verify_parity.sh', '--label',
                    'repaired/scripts/verify_parity.sh', PARENT, VERIFIER_OUT], capture_output=True)
with open(DIFF, 'xb') as f:
    f.write(r.stdout)
added = sum(1 for l in r.stdout.decode().split('\n') if l.startswith('+') and not l.startswith('+++'))
removed = sum(1 for l in r.stdout.decode().split('\n') if l.startswith('-') and not l.startswith('---'))
check(f'diff -u exit 1 (files differ); {DIFF}: {len(r.stdout)} bytes, {r.stdout.count(b"@@") // 2} hunks, +{added} -{removed}',
      r.returncode == 1)
DDIFF = os.path.join(OUT, f'driver_newfile_diff_{T}.txt')
r = subprocess.run(['diff', '-u', '-N', '--label', 'parent/scripts/plateau_terminal_sliding/KernelReference.lean',
                    '--label', 'repaired/scripts/plateau_terminal_sliding/KernelReference.lean', '/dev/null', DRIVER_OUT],
                   capture_output=True)
with open(DDIFF, 'xb') as f:
    f.write(r.stdout)
check(f'diff -u -N of the new driver against /dev/null: exit {r.returncode}; {DDIFF}: {len(r.stdout)} bytes', r.returncode == 1)
say(f'RESULT: {"ALL CHECKS PASS" if not FAILS else "CHECKS FAILED: " + "; ".join(FAILS)}')
LOG.close()
sys.exit(0 if not FAILS else 1)
