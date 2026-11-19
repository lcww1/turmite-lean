"""Mechanical listing of the names in the CODE of the agent's Phase-0 scratch Lean files (milestone
m6-stage13-residual-components): comments and docstrings are blanked, `import`/`open`/`namespace`/`end` lines dropped,
string literals blanked; then every identifier token is listed, split into (1) the file's own declarations
(`def`/`theorem` at line start), (2) Lean keywords and tactic words, (3) every other name, split into heads (a name not
preceded by a dot) and names after a dot. Reads only the files given as arguments and prints the list of files opened.
Writes nothing. Usage: python3 -I list_names.py <file.lean> ..."""
import re, sys

KEYWORDS = set("""def theorem example fun if then else let match with by at from in have show exact intro intros rw
refine rcases obtain cases induction decide funext constructor rfl true false Type Prop open namespace end import
set_option clear revert apply simp only omega fuel id""".split())
TACTIC_WORDS = set("""resolve_left elim mp mpr trans symm""".split())

def code_of(text):
    text = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), text, flags=re.S)
    text = re.sub(r'--[^\n]*', '', text)
    text = re.sub(r'"[^"\n]*"', '""', text)
    lines = [l for l in text.split('\n')
             if not re.match(r'\s*(import|open|namespace|end)\b', l)]
    return '\n'.join(lines)

for path in sys.argv[1:]:
    print('opened:', path)
    src = open(path, encoding='utf-8').read()
    code = code_of(src)
    own = re.findall(r'^(?:def|theorem)\s+([\w.\']+)', code, flags=re.M)
    heads, dotted = set(), set()
    for m in re.finditer(r"(\.)?([A-Za-z_α-ωΑ-Ω][\w'?]*(?:\.[A-Za-z_][\w'?]*)*)", code):
        name = m.group(2)
        if m.group(1):
            for part in name.split('.'):
                dotted.add(part)
            continue
        heads.add(name)
    own_set = set(own)
    others = sorted(h for h in heads if h not in own_set and h not in KEYWORDS and h not in TACTIC_WORDS
                    and h.split('.')[0] not in own_set)
    print('  own declarations (%d): %s' % (len(own), ', '.join(own)))
    print('  heads (%d): %s' % (len(others), ', '.join(others)))
    print('  after a dot (%d): %s' % (len(dotted), ', '.join(sorted(dotted))))
    print('  keywords/tactic words used: %s' % ', '.join(sorted(h for h in heads if h in KEYWORDS or h in TACTIC_WORDS)))
    print('  #eval: %d, example: %d, #print: %d, #check: %d' % (code.count('#eval'),
          len(re.findall(r'^example', code, flags=re.M)), code.count('#print'), code.count('#check')))
    nums = sorted(set(re.findall(r'\b(lapIter|visitedIter|BlankResidualOccurrence)\s+(\d+)', code)))
    print('  stage numerals after lapIter/visitedIter/BlankResidualOccurrence: %s' % (nums,))
