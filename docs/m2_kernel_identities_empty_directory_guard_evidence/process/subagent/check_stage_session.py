"""check_stage_session.py -- Phase 5 step 2 (kie): the session's staging tree SP/kie_stage_1 against its manifest,
read only. Checks: every file under place/ has the sha256 and the size of its manifest line, and the manifest lists
exactly those files; every path begins with the evidence folder's path; no forbidden suffix (.lean .olean .ilean
.ndjson); no link anywhere under the tree; every file has mode 644 and every directory under place/ (place/ itself
included) mode 755; no destination exists in the repository yet; no destination equals a path of the subagent's final
map as planned (A/last_map_p4.tsv, the destinations of A/last_map_pending_p4.txt and this phase's additions, as in
readme_names_final.py), lies beneath one or is a folder of one; the staged README.md and process/commit_message.txt
equal IN5/texts/evidence_README.md and IN5/texts/commit_message.txt byte for byte. Writes OUT (mode 'x'), prints it,
exits 1 on any problem.
Usage: python3 -I check_stage_session.py OUT.txt      ASCII."""
import hashlib, os, stat, sys

SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/kie'
ST = SP + '/kie_stage_1'
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVR = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
P5 = [EVR + '/process/' + s for s in ('check_of_session_texts_final.txt', 'readme_names_final.py',
                                       'readme_names_final_output.txt', 'check_my_names_in_readme.py',
                                       'check_my_names_in_readme_output.txt')]
P5 += [EVR + '/process/subagent/' + s for s in ('phase5_preflight_step0.txt', 'check_stage_session.py',
                                                 'check_stage_session_output.txt', 'phase5_session_placement_check.py',
                                                 'phase5_session_placement_check.txt', 'last_map_final.tsv',
                                                 'make_last_map_final.py', 'check_last_map_final.py',
                                                 'check_last_map_final_output.txt', 'make_last_stage.py')]
OUT = open(sys.argv[1], 'x', encoding='utf-8')
problems = []


def say(s=''):
    OUT.write(s + '\n')
    print(s)


manifest = {}
for n, line in enumerate(open(ST + '/MANIFEST.txt', encoding='utf-8').read().split('\n'), 1):
    if not line:
        continue
    parts = line.split('  ')
    if len(parts) != 5 or parts[3] != '<-':
        problems.append(f'manifest line {n} not of the form sha256  size  path  <-  source: {line[:120]!r}')
        continue
    sha, size, path = parts[0], int(parts[1]), parts[2]
    if path in manifest:
        problems.append(f'manifest lists {path} twice')
    manifest[path] = (sha, size)
place = ST + '/place'
on_disk = {}
links, bad_dir_modes, bad_file_modes = [], [], []
for dp, dn, fn in os.walk(place, followlinks=False):
    st = os.lstat(dp)
    if stat.S_ISLNK(st.st_mode):
        links.append(dp)
    if stat.S_IMODE(st.st_mode) != 0o755:
        bad_dir_modes.append((os.path.relpath(dp, place), oct(stat.S_IMODE(st.st_mode))))
    for d in dn:
        if os.path.islink(os.path.join(dp, d)):
            links.append(os.path.join(dp, d))
    for f in fn:
        p = os.path.join(dp, f)
        st = os.lstat(p)
        if stat.S_ISLNK(st.st_mode):
            links.append(p)
            continue
        if stat.S_IMODE(st.st_mode) != 0o644:
            bad_file_modes.append((os.path.relpath(p, place), oct(stat.S_IMODE(st.st_mode))))
        data = open(p, 'rb').read()
        on_disk[os.path.relpath(p, place)] = (hashlib.sha256(data).hexdigest(), len(data))
for p in sorted(set(manifest) | set(on_disk)):
    if p not in on_disk:
        problems.append(f'in the manifest, not under place/: {p}')
    elif p not in manifest:
        problems.append(f'under place/, not in the manifest: {p}')
    elif manifest[p] != on_disk[p]:
        problems.append(f'sha256 or size differs from the manifest: {p}')
for p in manifest:
    if not p.startswith(EVR + '/'):
        problems.append(f'outside the evidence folder: {p}')
    if p.endswith(FORBIDDEN):
        problems.append(f'forbidden suffix: {p}')
    if os.path.lexists(os.path.join(REPO, p)):
        problems.append(f'exists already in the repository: {p}')
problems += [f'link: {l}' for l in links]
problems += [f'directory mode {m}: {d}' for d, m in bad_dir_modes]
problems += [f'file mode {m}: {f}' for f, m in bad_file_modes]
mine = [l.split('\t')[0] for l in open(A + '/last_map_p4.tsv', encoding='utf-8') if l.strip()]
mine += [l.split('\t')[0] for l in open(A + '/last_map_pending_p4.txt', encoding='utf-8') if l.strip()]
mine += P5
collisions = [f'{p} <-> {q}' for p in manifest for q in set(mine)
              if p == q or p.startswith(q + '/') or q.startswith(p + '/')]
problems += [f'collision with the subagent\'s map: {c}' for c in collisions]
for staged, given in ((EVR + '/README.md', SP + '/kie_inputs_phase5/texts/evidence_README.md'),
                      (EVR + '/process/commit_message.txt', SP + '/kie_inputs_phase5/texts/commit_message.txt')):
    same = open(os.path.join(place, staged), 'rb').read() == open(given, 'rb').read()
    say(f'  {staged} equals {given}: {same}')
    if not same:
        problems.append(f'not byte-identical: {staged} vs {given}')
say(f'manifest: {len(manifest)} lines; files under place/: {len(on_disk)}, {sum(s for _, s in on_disk.values())} bytes; '
    f'links {len(links)}; directories of a mode other than 755: {len(bad_dir_modes)}; files of a mode other than 644: '
    f'{len(bad_file_modes)}; collisions with the subagent\'s map as planned ({len(set(mine))} paths): {len(collisions)}')
say(f'problems: {len(problems)}')
for p in problems:
    say('  ' + p)
OUT.close()
sys.exit(1 if problems else 0)
