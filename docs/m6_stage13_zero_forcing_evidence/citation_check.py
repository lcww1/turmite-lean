"""Citation and layout check of the m6-stage13-zero-forcing report (reads files only, writes nothing, computes nothing
about cells, curves, laps, walks or configurations). Adapted by the m6-stage13-zero-forcing agent from
docs/m6_stage13_residual_components_evidence/citation_check.py (same logic, same guard: a citation of a module whose name
contains "Replay" is reported as a problem WITHOUT opening that file). Changed: the candidate files are listed by NAME
from `git ls-files --cached --others --exclude-standard -- TurmiteLean` (no directory walk, no file read for it; the two
new modules are untracked before the commit and are included this way); it PRINTS the list of files it opened.

(1) Every citation of the form  `name` (File.lean:N)  in the whitespace-normalised text (fenced code blocks removed,
    so a citation wrapped over two lines is checked too) must point at line N of the unique file named File.lean under
    TurmiteLean/ of the repository, and that line must be a declaration line declaring `name` (the last component of a
    dotted name is accepted when the declaration sits inside a namespace). Any other occurrence of
    "(Something.lean:N" outside fenced code — in particular one without a backticked name directly before it — is
    reported as malformed.
(2) The document's line count and its maximum line width in characters (all lines, fenced code included); a line wider
    than 110 characters (the limit of this milestone's brief for the report text) is a problem. With the optional
    second argument N (added in Phase B on the orchestrating session's decision after the agent's third stop), the
    limit applies to lines 1-N only (the agent's part of the report); the output then states N, the maximum width
    within lines 1-N and the maximum width of the whole document, which is reported and not limited. Without the
    argument the script behaves as before.
Prints one line per checked citation (the cited name, file and line, and the verdict), then the counts and the files
opened. Only a cited file is opened.
Usage: python3 -I citation_check.py <document> [N].  Exit status 0 iff there is no problem."""
import re
import subprocess
import sys
from pathlib import Path

REPO = Path('/Users/liamwelsh/Claude/turmite-lean')
WIDTH = 110
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([^\s:({\[]+)")


def main() -> int:
    opened = [sys.argv[1]]
    raw = Path(sys.argv[1]).read_text(encoding='utf-8')
    lines = raw.split('\n')
    if lines and lines[-1] == '':
        lines = lines[:-1]
    last = None
    if len(sys.argv) > 2:
        last = int(sys.argv[2])
        if not 1 <= last <= len(lines):
            print(f'PROBLEM the width-limit argument {last} is outside 1-{len(lines)}')
            return 1
    width = max(len(l) for l in lines)
    scope = lines if last is None else lines[:last]
    wide = [i + 1 for i, l in enumerate(scope) if len(l) > WIDTH]
    text = re.sub(r'```.*?```', '', raw, flags=re.S)
    flat = re.sub(r'\s+', ' ', text)
    names = subprocess.run(['git', '-C', '/Users/liamwelsh/Claude/turmite-lean', 'ls-files', '-z', '--cached', '--others',
                            '--exclude-standard', '--', 'TurmiteLean'], capture_output=True, check=True).stdout
    files = {}
    for rel in names.decode('utf-8').split('\0'):
        if rel.endswith('.lean'):
            p = REPO / rel
            files.setdefault(p.name, []).append(p)
    good = re.compile(r"`([^`]+)` \(([A-Za-z0-9_]+\.lean):(\d+)\)")
    anyc = re.compile(r"\(([A-Za-z0-9_]+\.lean):(\d+)")
    problems = []
    seen = set()
    ok = 0
    count = 0
    cache = {}
    for m in good.finditer(flat):
        count += 1
        name, fname, line = m.group(1), m.group(2), int(m.group(3))
        seen.add((fname, line, m.start(2)))
        if 'Replay' in fname:
            problems.append(f'{name} ({fname}:{line}): a do-not-open module is cited (not opened)')
            print(f'PROBLEM  {name} ({fname}:{line}) -- do-not-open module, not opened')
            continue
        cands = files.get(fname, [])
        if len(cands) != 1:
            problems.append(f'{name} ({fname}:{line}): file not unique or missing ({len(cands)} candidates)')
            print(f'PROBLEM  {name} ({fname}:{line})')
            continue
        if cands[0] not in cache:
            cache[cands[0]] = cands[0].read_text(encoding='utf-8').split('\n')
            opened.append(str(cands[0]))
        src = cache[cands[0]]
        if not (1 <= line <= len(src)):
            problems.append(f'{name} ({fname}:{line}): line out of range')
            print(f'PROBLEM  {name} ({fname}:{line})')
            continue
        d = DECL.match(src[line - 1])
        if not d:
            problems.append(f'{name} ({fname}:{line}): line {line} is not a declaration line')
            print(f'PROBLEM  {name} ({fname}:{line})')
            continue
        declared = d.group(1)
        if declared == name or declared == name.split('.')[-1] or declared.split('.')[-1] == name.split('.')[-1]:
            ok += 1
            print(f'exact    {name} ({fname}:{line}) -> {cands[0].relative_to(REPO)} line {line} declares {declared}')
        else:
            problems.append(f'{name} ({fname}:{line}): line {line} declares {declared!r}')
            print(f'PROBLEM  {name} ({fname}:{line}) -> declares {declared!r}')
    for m in anyc.finditer(flat):
        if (m.group(1), int(m.group(2)), m.start(1)) not in seen:
            problems.append(f'malformed citation of {m.group(1)}:{m.group(2)}')
    for p in problems:
        print('PROBLEM', p)
    for n in wide:
        print(f'PROBLEM line {n} is wider than {WIDTH} characters ({len(lines[n - 1])})')
    print(f'citations of the form `name` (File.lean:N): {count}; exact: {ok}; problems: {len(problems)}')
    if last is None:
        print(f'document lines: {len(lines)}; maximum line width (characters): {width}; lines wider than {WIDTH}: {len(wide)}')
    else:
        print(f'width limit applied to lines 1-{last} only (explicit argument {last}); maximum line width within lines '
              f'1-{last} (limit {WIDTH}): {max(len(l) for l in scope)}; lines wider than {WIDTH} within them: {len(wide)}')
        print(f'document lines: {len(lines)}; maximum line width of the whole document (characters; reported, not '
              f'limited): {width}')
    print('files opened (%d):' % len(opened))
    for p in opened:
        print('  ' + p)
    bad = bool(problems) or bool(wide)
    print('CITATION AND LAYOUT CHECK', 'FAIL' if bad else 'PASS')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
