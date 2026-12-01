# partA_check_p6.py -- Phase 6, Part A: checks for the last reading of the session's README and commit message (second
# versions, as they lie in its staging tree SP/psf_stage_1). Reads only: the session's MANIFEST and staged files, the
# subagent's stage map 1 and logs, the evidence folder's existing files, existence of named repository paths. Prints
# to A/final_work/partA_p6_out.txt. Starts no process.
import fnmatch
import hashlib
import os
import re

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
SP = A.rsplit('/', 1)[0]
S1 = SP + '/psf_stage_1'
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
EVR = 'docs/m2_plateau_mask_arcs_slide_failure_evidence/'
OUT = A + '/final_work/partA_p6_out.txt'
EXT = ('.txt', '.md', '.lean', '.py', '.sh', '.sha256', '.json', '.tsv', '.toml', '.csv', '.diff')
out = []
emit = out.append

# --- the session's MANIFEST and its place/ tree ---
man = []
for line in open(S1 + '/MANIFEST.txt', encoding='utf-8').read().split('\n'):
    if not line.strip():
        continue
    left, src = line.split('  <-  ', 1)
    sha, size, path = left.split('  ', 2)
    man.append((sha, int(size), path, src.strip()))
emit('MANIFEST lines: %d' % len(man))
bad = []
for sha, size, path, src in man:
    data = open(S1 + '/place/' + path, 'rb').read()
    if hashlib.sha256(data).hexdigest() != sha or len(data) != size:
        bad.append(path)
placed = set()
for root, dirs, files in os.walk(S1 + '/place'):
    for f in files:
        placed.add(os.path.relpath(os.path.join(root, f), S1 + '/place'))
emit('place/ files: %d; MANIFEST entries whose file differs in sha256 or size: %d; files in place/ not in MANIFEST: %d; '
     'MANIFEST paths not in place/: %d' % (len(placed), len(bad), len(placed - {m[2] for m in man}),
                                         len({m[2] for m in man} - placed)))
mine = [m for m in man if m[3].startswith('SP/psf/') or m[3].startswith(A)]
emit('MANIFEST sources in the subagent\'s scratch folder (SP/psf/): %d %r' % (len(mine), [m[2] for m in mine]))
groups = {}
for sha, size, path, src in man:
    rel = path[len(EVR):] if path.startswith(EVR) else '(outside the evidence folder) ' + path
    g = rel.split('/')[0] + ('/' if '/' in rel else '')
    groups[g] = groups.get(g, 0) + 1
emit('MANIFEST by group: %r' % groups)
emit('MANIFEST paths outside the evidence folder: %r' % [m[2] for m in man if not m[2].startswith(EVR)])
emit('process/inventory.txt in MANIFEST: %s' % any(m[2] == EVR + 'process/inventory.txt' for m in man))
emit('')
emit('== MANIFEST paths the README names by pattern or folder')
for pat in ('orchestrator_checks/check_*', 'orchestrator_checks/my_diff_*', 'orchestrator_checks/main_text_check*',
            'orchestrator_checks/no_eval*', 'orchestrator_checks/session_commands*', 'nanoda/README.md',
            'process/briefs/*', 'process/session_text_versions/*', 'process/session_decisions*', 'process/commit_message*',
            'process/messages_to_subagent*', 'process/orchestrator_clock*', 'process/orchestrator_transcript_audits*',
            'process/my_failures*', 'process/extract_commission*', 'orchestrator_checks/my_checker_sample*'):
    hits = [m for m in man if fnmatch.fnmatch(m[2][len(EVR):], pat)]
    emit('%-48s %d' % (pat, len(hits)))
    for m in hits:
        emit('    %s  %s  <-  %s' % (m[2][len(EVR):], format(m[1], ','), m[3]))
emit('')

# --- the names the two texts use, against the MANIFEST, Part B and the evidence folder ---
stage1 = {}
for line in open(A + '/stage_map_1.tsv', encoding='utf-8').read().split('\n'):
    if line.strip():
        d, s = line.split('\t', 1)
        stage1[d] = s
replaced = {EVR + 'subagent/runs_of_record/p3_untracked_check.txt'} | {d for d in stage1 if d.endswith('_tracked_check.txt')}
partb_new = {EVR + 'subagent/runs_of_record/p3_untracked_check_summary.txt', EVR + 'subagent/logs/filter_untracked_names.py',
             EVR + 'subagent/logs/filtered_files.txt', EVR + 'process/inventory.txt',
             'docs/m2_plateau_mask_arcs_slide_failure_report.md'} | {
    EVR + 'subagent/text/' + n for n in ('main_text_v1.md', 'main_text_v2.md', 'changes_v1_to_v2.txt', 'claims_v1.txt',
                                         'claims_v2.txt', 'reading_of_session_texts_v1.txt',
                                         'reading_of_session_texts_v2.txt')}
ev_existing = set()
for root, dirs, files in os.walk(REPO + EVR):
    for f in files:
        ev_existing.add(os.path.relpath(os.path.join(root, f), REPO))
emit('evidence folder files existing now: %d' % len(ev_existing))
alld = {m[2]: 'MANIFEST' for m in man}
for d in stage1:
    if d not in replaced:
        alld[d] = 'stage map (kept in stage 2)'
for d in partb_new:
    alld[d] = 'Part B (new)'
for d in ev_existing:
    alld[d] = 'evidence folder (exists)'


def classify(name):
    if '<' in name:
        return 'PLACEHOLDER'
    repo_rooted = name.startswith(('docs/', 'scripts/', 'TurmiteLean/'))
    cands = [name] if repo_rooted else [EVR + name]
    if '*' in name:
        hits = [d for d in alld if any(fnmatch.fnmatch(d, c) for c in cands)]
        return ('PATTERN: %d match(es), e.g. %s [%s]' % (len(hits), hits[0], alld[hits[0]])) if hits else 'PATTERN: NO MATCH'
    for c in cands:
        if c in alld:
            return 'EXACT [%s]' % alld[c]
        if any(d.startswith(c.rstrip('/') + '/') for d in alld):
            n = sum(d.startswith(c.rstrip('/') + '/') for d in alld)
            return 'FOLDER holding %d destination(s)' % n
    if repo_rooted and os.path.exists(REPO + name.rstrip('/')):
        return 'EXISTING repository path'
    suf = [d for d in alld if d.endswith('/' + name)]
    if suf:
        return 'SUFFIX of %d: %s [%s]' % (len(suf), suf[0], alld[suf[0]])
    return 'NOT FOUND'


def joined(text):
    lines = text.split('\n')
    res, i = [], 0
    while i < len(lines):
        start, line = i + 1, lines[i]
        while line.count('`') % 2 == 1 and i + 1 < len(lines):
            i += 1
            line += ' ' + lines[i]
        res.append((start, line))
        i += 1
    return res


readme = open(S1 + '/place/' + EVR + 'README.md', encoding='utf-8').read()
commit = open(S1 + '/place/' + EVR + 'process/commit_message.txt', encoding='utf-8').read()
emit('== README names (backticked)')
nf = 0
for start, line in joined(readme):
    for span in re.findall(r'`([^`]+)`', line):
        for tok in span.split():
            tok = tok.strip('(),;:.') if not tok.endswith('/') else tok.strip('(),;:')
            if ('/' in tok or tok.endswith(EXT)) and not tok.startswith(('lean/',)):
                v = classify(tok)
                nf += v.startswith('NOT FOUND')
                emit('  line %3d  %-62s %s' % (start, tok, v))
emit('  README names not found: %d' % nf)
emit('== commit message path tokens')
nf = 0
for no, line in enumerate(commit.split('\n'), 1):
    for tok in line.split():
        tok = tok.strip('(),;:"')
        if tok.endswith('.') and not tok.endswith('/.'):
            tok = tok[:-1]
        if ('/' in tok or tok.endswith(EXT)) and not tok.startswith(('lean/',)):
            v = classify(tok)
            nf += v.startswith('NOT FOUND')
            emit('  line %3d  %-62s %s' % (no, tok, v))
emit('  commit names not found: %d' % nf)
emit('')

# --- "Who made what" (commit message lines 46-49): evidence-folder files outside both parties' named parts ---
after = set(alld) - {'docs/m2_plateau_mask_arcs_slide_failure_report.md'}
after = {d for d in after if d.startswith(EVR)}
named_sub = {d for d in after if d.startswith(EVR + 'subagent/')}
named_ses = {d for d in after if d.startswith((EVR + 'orchestrator_checks/', EVR + 'nanoda/', EVR + 'process/'))
             and d != EVR + 'process/inventory.txt'} | {EVR + 'README.md'}
rest = sorted(after - named_sub - named_ses)
emit('== evidence-folder files after Part B: %d; under subagent/: %d; the session\'s named parts (README, '
     'orchestrator_checks/, nanoda/, process/ less the inventory): %d; neither: %d'
     % (len(after), len(named_sub), len(named_ses), len(rest)))
for d in rest:
    emit('    ' + d[len(EVR):] + '  [' + alld[d] + ']')
emit('')

# --- contents the README relies on ---
emit('== EV/toolchain.txt')
emit(open(REPO + EVR + 'toolchain.txt', encoding='utf-8').read().rstrip('\n'))
for name in ('orchestrator_checks/no_eval_check_output.txt', 'orchestrator_checks/main_text_check_output.txt',
             'orchestrator_checks/check_after_phase5_output.txt',
             'orchestrator_checks/check_before_final_placement_output.txt'):
    p = S1 + '/place/' + EVR + name
    emit('== %s (%s)' % (name, 'present' if os.path.exists(p) else 'ABSENT'))
    if os.path.exists(p):
        body = open(p, encoding='utf-8', errors='replace').read().split('\n')
        keep = [l for l in body if re.search(r'(\b89\b|files|OK|unchanged|entries|sha256|main_text|words|FAIL|differ|'
                                             r'v1|v2|90fbe2ef|f9e67eb6|#eval|#reduce|total)', l)]
        for l in keep[:25]:
            emit('    ' + l[:150])
        emit('    (%d lines in all; %d shown)' % (len(body), min(len(keep), 25)))
emit('')
emit('== the subagent\'s conduct log: BREACH entries and compaction entries, with their phase section')
section = ''
for l in open(A + '/conduct.txt', encoding='utf-8').read().split('\n'):
    if l.startswith('====='):
        section = l.strip('= ').strip()
    if re.search(r'BREACH \d', l) or re.search(r'compact', l, re.I):
        emit('    [%s] %s' % (section[:40], l[:130]))
open(OUT, 'w', encoding='utf-8').write('\n'.join(out) + '\n')
print('written:', OUT, '(%d lines)' % len(out))
