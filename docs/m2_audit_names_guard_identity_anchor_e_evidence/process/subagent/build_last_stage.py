# build_last_stage.py -- Phase 5 second part, step 4: builds the subagent's staging tree A/last_stage/place/ from the
# final map A/last_map_final.tsv (every file copied byte for byte from its source; files 644, directories 755; nothing
# else in A changed) and its manifest A/last_stage/MANIFEST.txt, one line per file:
# <sha256>  <size>  <repository-relative path>  <-  SP/<source>. Refuses to run if A/last_stage exists (os.makedirs;
# files opened with mode 'x'). Usage: python3 -I build_last_stage.py SP
import hashlib, os, sys

SP = sys.argv[1]
A = SP + '/nfa'
top = A + '/last_stage'
place = top + '/place'
os.makedirs(place)
ent = [l.split('\t') for l in open(A + '/last_map_final.tsv', encoding='utf-8').read().splitlines() if l.strip()]
man = []
for p, s in ent:
    dst = os.path.join(place, p)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    data = open(os.path.join(SP, s), 'rb').read()
    with open(dst, 'xb') as f:
        f.write(data)
    os.chmod(dst, 0o644)
    man.append(f'{hashlib.sha256(data).hexdigest()}  {len(data)}  {p}  <-  SP/{s}')
for d in [top, place] + [os.path.join(r, n) for r, ds, _ in os.walk(place) for n in ds]:
    os.chmod(d, 0o755)
with open(top + '/MANIFEST.txt', 'x', encoding='utf-8') as f:
    f.write('\n'.join(man) + '\n')
print(f'{place}: {len(man)} files copied; {top}/MANIFEST.txt written ({len(man)} lines)')
