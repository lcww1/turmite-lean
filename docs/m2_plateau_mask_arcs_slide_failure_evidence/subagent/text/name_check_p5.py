# name_check_p5.py -- Phase 5, Task B (and the second version of the subagent's text): every file or folder name in
# the session's evidence README, its commit message and A/final/main_text_v2.md, checked against the two maps: the
# session's staging listing (P5/session_staging_listing.txt: destination <- source) and the subagent's stage map
# (A/stage_map_1.tsv: destination TAB source). Names in backticks are taken from the two Markdown texts; path-like
# tokens are taken from the plain-text commit message. A repository path that neither map places is looked up in
# the working tree (os.path.exists on that one name: no listing, no walk). Reads only; writes its output file.
import fnmatch
import os
import re

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
SP = A.rsplit('/', 1)[0]
P5 = SP + '/psf_inputs_phase5'
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
EV = 'docs/m2_plateau_mask_arcs_slide_failure_evidence/'
OUT = A + '/final_work/name_check_p5_out.txt'
EXT = ('.txt', '.md', '.lean', '.py', '.sh', '.sha256', '.json', '.tsv', '.toml', '.csv')

lines_out = []


def emit(s=''):
    lines_out.append(s)


# --- the two maps ---
listing = {}
listing_notes = []
for raw in open(P5 + '/session_staging_listing.txt', encoding='utf-8').read().split('\n'):
    if '  <-  ' not in raw:
        if raw.strip():
            listing_notes.append(raw)
        continue
    dest, src = raw.split('  <-  ', 1)
    listing[dest.strip()] = src.strip()
stage = {}
for raw in open(A + '/stage_map_1.tsv', encoding='utf-8').read().split('\n'):
    if raw.strip():
        dest, src = raw.split('\t', 1)
        stage[dest.strip()] = src.strip()
dests = sorted(set(listing) | set(stage))
emit('session listing: %d destinations (%d marked "not written yet"); other lines: %r'
     % (len(listing), sum('not written yet' in v for v in listing.values()), listing_notes))
emit('subagent stage map: %d destinations; in both maps: %d' % (len(stage), len(set(listing) & set(stage))))
for d in sorted(set(listing) & set(stage)):
    emit('  IN BOTH MAPS: ' + d)
emit()


def owner(d):
    tags = []
    if d in listing:
        tags.append('listing' + (' (not written yet)' if 'not written yet' in listing[d] else ''))
    if d in stage:
        tags.append('stage map')
    return ' + '.join(tags)


def classify(name):
    """Return a one-line verdict for a file or folder name."""
    if '<' in name or '>' in name:
        return 'PLACEHOLDER'
    if '*' in name:
        rel = [d for d in dests if d.startswith(EV) and fnmatch.fnmatch(d[len(EV):], name)]
        rel += [d for d in dests if fnmatch.fnmatch(d.rsplit('/', 1)[-1], name)]
        rel = sorted(set(rel))
        if rel:
            return 'PATTERN matches %d destination(s), e.g. %s' % (len(rel), rel[0])
        return 'PATTERN, no destination matches'
    is_dir = name.endswith('/')
    repo_rooted = name.startswith(('docs/', 'scripts/', 'TurmiteLean/', 'TurmiteLean.lean'))
    cands = [name] if repo_rooted else [EV + name, name]
    for c in cands:
        if c in dests:
            return 'EXACT ' + c + ' [' + owner(c) + ']'
        if is_dir and any(d.startswith(c) for d in dests):
            n = sum(d.startswith(c) for d in dests)
            return 'FOLDER %s holds %d destination(s)' % (c, n)
        if not is_dir and any(d.startswith(c + '/') for d in dests):
            n = sum(d.startswith(c + '/') for d in dests)
            return 'FOLDER %s/ holds %d destination(s)' % (c, n)
    if repo_rooted:
        exists = os.path.exists(REPO + name.rstrip('/'))
        return ('EXISTING repository path (in no map)' if exists else 'NOT FOUND: repository path in no map and absent')
    base = name.rstrip('/').rsplit('/', 1)[-1]
    suffix = [d for d in dests if d.endswith('/' + name)]
    if suffix:
        return 'SUFFIX of %d destination(s): %s' % (len(suffix), '; '.join(suffix[:3]))
    renamed = [d for d in dests if d.rsplit('/', 1)[-1].startswith(base + '.')]
    if renamed:
        return 'RENAMED in the maps: %s' % '; '.join(renamed[:3])
    return 'NOT FOUND in either map'


def names_backticked(text):
    found = []
    for no, line in enumerate(text.split('\n'), 1):
        for span in re.findall(r'`([^`]+)`', line):
            for tok in span.split():
                tok = tok.split('=', 1)[1] if tok.startswith('EVIDENCE=') else tok
                tok = tok.strip('(),;:.')  if not tok.endswith('/') else tok.strip('(),;:')
                if ('/' in tok or tok.endswith(EXT)) and not tok.startswith(('lean/', 'http')) and tok not in ('.lean',):
                    found.append((no, tok))
    return found


def names_plain(text):
    found = []
    for no, line in enumerate(text.split('\n'), 1):
        for tok in line.split():
            tok = tok.strip('(),;:"')
            if tok.endswith('.') and not tok.endswith('/.'):
                tok = tok[:-1]
            if ('/' in tok or tok.endswith(EXT)) and not tok.startswith(('lean/', 'http')):
                found.append((no, tok))
    return found


# Markdown code spans may break across a line; join such spans before extraction (README line 46-47).
def join_broken_spans(text):
    out, buf = [], None
    for line in text.split('\n'):
        if buf is not None:
            buf += ' ' + line
            if buf.count('`') % 2 == 0:
                out.append(buf)
                buf = None
            continue
        if line.count('`') % 2 == 1:
            buf = line
        else:
            out.append(line)
    if buf is not None:
        out.append(buf)
    return '\n'.join(out)


texts = [
    ('README (P5/evidence_README_v1.md)', open(P5 + '/evidence_README_v1.md', encoding='utf-8').read(), 'md'),
    ('commit message (P5/commit_message_v1.txt)', open(P5 + '/commit_message_v1.txt', encoding='utf-8').read(), 'plain'),
    ('subagent text (A/final/main_text_v2.md)', open(A + '/final/main_text_v2.md', encoding='utf-8').read(), 'md'),
]
for title, text, kind in texts:
    emit('== ' + title)
    if kind == 'md':
        # line numbers refer to the original file; a joined span is reported at its first line
        orig = text.split('\n')
        found = []
        no = 0
        buf_start = None
        joined_lines = []
        i = 0
        while i < len(orig):
            line = orig[i]
            start = i + 1
            while line.count('`') % 2 == 1 and i + 1 < len(orig):
                i += 1
                line = line + ' ' + orig[i]
            joined_lines.append((start, line))
            i += 1
        for start, line in joined_lines:
            for _, tok in names_backticked(line):
                found.append((start, tok))
    else:
        found = names_plain(text)
    seen = set()
    for no, tok in found:
        key = (no, tok)
        if key in seen:
            continue
        seen.add(key)
        emit('  line %3d  %-70s %s' % (no, tok, classify(tok)))
    emit()

# --- listings the reading needs ---
emit('== listing destinations naming a state check (check_*)')
for d in sorted(listing):
    if '/check_' in d:
        emit('  ' + d + '  <-  ' + listing[d])
emit('== listing destinations under process/ and nanoda/manifests/, and outside the evidence folder')
for d in sorted(listing):
    if d.startswith(EV + 'process/') or d.startswith(EV + 'nanoda/manifests/') or not d.startswith(EV):
        emit('  ' + d + '  <-  ' + listing[d])
emit('== stage-map destinations that are Lean files, freshness checks, status or untracked-file outputs')
for d in sorted(stage):
    if d.endswith('.lean') or '.lean' in d or 'fresh' in d or 'status' in d or 'untracked' in d:
        emit('  ' + d + '  <-  ' + stage[d])
emit('== destinations whose basename contains "inventory" or "manifest" or "MANIFEST" (both maps)')
for d in dests:
    b = d.rsplit('/', 1)[-1].lower()
    if 'inventory' in b or 'manifest' in b:
        emit('  ' + d + ' [' + owner(d) + ']')

open(OUT, 'w', encoding='utf-8').write('\n'.join(lines_out) + '\n')
print('written:', OUT, '(%d lines)' % len(lines_out))
