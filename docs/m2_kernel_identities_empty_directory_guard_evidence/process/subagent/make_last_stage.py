"""make_last_stage.py -- Phase 5 step 4 (kie): builds the subagent's staging tree A/last_stage from the final map
A/last_map_final.tsv: every row's source (a path relative to SP, always a file in A) is copied byte for byte to
A/last_stage/place/<repository-relative destination>, each file with mode 644 and each directory under place/ with
mode 755; the manifest A/last_stage/MANIFEST.txt lists `<sha256>  <size>  <path>  <-  SP/<source>`, one line per file,
in the map's order. A/last_stage must not exist; nothing outside it is written; no source is changed.
Usage: python3 -I make_last_stage.py      ASCII."""
import hashlib, os, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/kie'
OUT = A + '/last_stage'
assert not os.path.exists(OUT), 'exists: ' + OUT
rows = [l.rstrip('\n').split('\t') for l in open(A + '/last_map_final.tsv', encoding='utf-8') if l.strip()]
assert len({d for d, _ in rows}) == len(rows), 'a destination twice'
lines = []
for dest, src in rows:
    s = os.path.join(SP, src)
    assert os.path.isfile(s) and not os.path.islink(s) and os.path.realpath(s).startswith(A + os.sep), src
    data = open(s, 'rb').read()
    p = os.path.join(OUT, 'place', dest)
    os.makedirs(os.path.dirname(p), mode=0o755, exist_ok=True)
    with open(p, 'xb') as f:
        f.write(data)
    os.chmod(p, 0o644)
    lines.append(f'{hashlib.sha256(data).hexdigest()}  {len(data)}  {dest}  <-  SP/{src}\n')
for dp, dn, fn in os.walk(os.path.join(OUT, 'place')):
    os.chmod(dp, 0o755)
text = ''.join(lines)
with open(os.path.join(OUT, 'MANIFEST.txt'), 'x', encoding='utf-8') as f:
    f.write(text)
print(f'staged: {len(lines)} files, {sum(int(l.split("  ")[1]) for l in lines)} bytes; manifest sha256 '
      f'{hashlib.sha256(text.encode()).hexdigest()}')
