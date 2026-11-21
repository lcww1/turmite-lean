"""Archive inventory of the m6-stage13-reachability-exclusion milestone (brief step 7; read-only with respect to the
repository). Adapted from the previous Lean milestone's inventory.py (a read-only model). Derives from
`git ls-files docs` EVERY tracked directory directly under docs/, counts its tracked files, hashes every one of those
files (sha256), and compares the derived lists with the orchestrating session's baseline lists (archives_all.txt,
archives_tracked.sha256 — the counts are derived from it — and archives_protected_72.txt) and with the `historical`
list of the (edited) parity verifier. The seven Finder .DS_Store files inside seven of these directories are not tracked
and therefore not in the derived lists (no `find` is used). Opens: the tracked files under docs/ (to hash them; their
contents are not displayed), the three baseline lists and scripts/verify_parity.sh. Writes only into the scratch dir.
Usage: python3 -I inventory.py <scratch out dir> <orchestrator baseline dir> <tag>   (tag = before | after)"""
import hashlib, os, re, subprocess, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean'
out, bdir, tag = sys.argv[1], sys.argv[2], sys.argv[3]
files = subprocess.run(['git', '-C', '/Users/liamwelsh/Claude/turmite-lean', 'ls-files', '-z', 'docs'],
                       capture_output=True, check=True).stdout
files = [f for f in files.decode('utf-8').split('\0') if f]
dirs, top_files = {}, []
for f in files:
    parts = f.split('/')
    if len(parts) >= 3:
        dirs.setdefault('docs/' + parts[1], []).append(f)
    else:
        top_files.append(f)
names = sorted(dirs)
total = sum(len(v) for v in dirs.values())
lines = []
for d in names:
    for f in sorted(dirs[d]):
        h = hashlib.sha256(open(os.path.join(REPO, f), 'rb').read()).hexdigest()
        lines.append('%s  %s' % (h, f))
text = '\n'.join(lines) + '\n'
open(os.path.join(out, 'archives_%s.sha256' % tag), 'w', encoding='utf-8').write(text)
open(os.path.join(out, 'archive_counts_%s.txt' % tag), 'w', encoding='utf-8').write(
    ''.join('%s %d\n' % (d, len(dirs[d])) for d in names))
print('opened: the %d tracked files of the %d directories directly under docs/ (hashed only), %s/archives_all.txt, '
      '%s/archives_tracked.sha256, %s/archives_protected_72.txt, %s/scripts/verify_parity.sh'
      % (total, len(names), bdir, bdir, bdir, REPO))
print('tracked files under docs/ (git ls-files docs):', len(files), '; directly in docs/:', len(top_files))
print('tracked directories directly under docs/:', len(names), '; tracked files in them:', total)
print('  named *_evidence:', sum(1 for d in names if d.endswith('_evidence')),
      '; not named *_evidence:', [d for d in names if not d.endswith('_evidence')])
b95 = [l.strip() for l in open(os.path.join(bdir, 'archives_all.txt'), encoding='utf-8') if l.strip()]
bsha = [l.rstrip('\n') for l in open(os.path.join(bdir, 'archives_tracked.sha256'), encoding='utf-8') if l.strip()]
bcounts = {}
for l in bsha:
    p = l.split('  ', 1)[1]
    d = '/'.join(p.split('/')[:2])
    bcounts[d] = bcounts.get(d, 0) + 1
p72 = [l.strip() for l in open(os.path.join(bdir, 'archives_protected_72.txt'), encoding='utf-8') if l.strip()]
print("derived directory list equals the orchestrator's %d-name list:" % len(b95), sorted(b95) == names)
print("derived counts equal the counts of the orchestrator's tracked hash list:",
      bcounts == dict((d, len(dirs[d])) for d in names))
print("derived hash lines equal the orchestrator's tracked archive hash list (as sets):", sorted(bsha) == sorted(lines),
      '(%d vs %d lines)' % (len(lines), len(bsha)))
bsha_bytes = open(os.path.join(bdir, 'archives_tracked.sha256'), 'rb').read()
print("derived list byte-identical to the orchestrator's archives_tracked.sha256:", bsha_bytes == text.encode('utf-8'))
script = open(os.path.join(REPO, 'scripts/verify_parity.sh'), encoding='utf-8').read()
hist = re.findall(r"'([^']+)'", re.search(r"historical = \[(.*?)\]", script, re.S).group(1))
print("verifier historical list: %d entries; equal to the orchestrator's 72-list (same order): %s"
      % (len(hist), hist == p72))
scr = 'docs/m6_collision_paper_scratch_archive'
zf = 'docs/m6_stage13_zero_forcing_evidence'
par = [d for d in p72 if d != scr]
print('protected subset: %d directories, %d files; the %d parity evidence directories (incl. the newly listed %s): '
      '%d files; scratch-proof archive %s: %d files; %s: %d files; all inside the derived set: %s'
      % (len(p72), sum(len(dirs.get(d, [])) for d in p72), len(par), zf, sum(len(dirs.get(d, [])) for d in par),
         scr, len(dirs.get(scr, [])), zf, len(dirs.get(zf, [])), all(d in dirs for d in p72)))
rest = [d for d in names if d not in p72]
print('tracked directories never listed by the parity verifier: %d (named *_evidence: %d), %d files'
      % (len(rest), sum(1 for d in rest if d.endswith('_evidence')), sum(len(dirs[d]) for d in rest)))
print('sha256 of the derived hash list (%s, %d lines): %s'
      % ('archives_%s.sha256' % tag, len(lines), hashlib.sha256(text.encode('utf-8')).hexdigest()))
print('PER-DIRECTORY TABLE (V = protected by the edited verifier\'s `historical` list; - = by this hash inventory only):')
for d in names:
    print('  %s %s %d' % ('V' if d in hist else '-', d, len(dirs[d])))
