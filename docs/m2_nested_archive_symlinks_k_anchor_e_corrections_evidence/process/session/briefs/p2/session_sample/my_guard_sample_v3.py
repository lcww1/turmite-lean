#!/usr/bin/env python3
"""Orchestrator's own sample of a candidate focused-driver guard, with cases the Phase 1 brief does not name.

usage: python3 -I my_guard_sample_v3.py CANDIDATE_SH OUT_DIR [--cs-image] [--v2] [--v3]
  (this is the previous milestone's my_guard_sample.py with the U cases for nested archive names, --v3, added;
   --v2 keeps the expectations and T cases of the previous milestone's accepted version)
  CANDIDATE_SH  the shell script under test (a copy is placed in each replica)
  OUT_DIR       a NEW directory of mine (must not exist); everything is written there
  --cs-image    additionally run the cases on a disposable 32 MB case-sensitive APFS image attached under OUT_DIR

Runs the ACTUAL entry point (`sh scripts/plateau_slide_failure/verify_plateau_slide_failure.sh`) with a disposable
replica as working directory and shims for lake and lean first on PATH. No Lean, no Lake, no real archive: the
replica's docs/ holds stand-ins made here. Processes started: sh (the entry point), the python3 the script calls,
and with --cs-image hdiutil (create, attach, detach). The repository is never the working directory.
ACCEPTED = exit 97 (the lake shim's `lake build`), REFUSED = exit 2. Each case states MY expectation.
"""
import hashlib, json, os, shutil, stat, subprocess, sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
OPEN = SP + '/nsc_inputs_open'
CAND = os.path.realpath(sys.argv[1])
OUT = os.path.abspath(sys.argv[2])
CS = '--cs-image' in sys.argv[3:]
V3 = '--v3' in sys.argv[3:]   # the U cases: archive names at any depth under docs (nested links, cycles, lookup faults, limit probes)
V2 = '--v2' in sys.argv[3:]   # expectations after the amendment G3b (archive identities on the whole chain), plus the T cases
assert not os.path.lexists(OUT), 'OUT_DIR exists'
assert os.path.realpath(OUT).startswith(os.path.realpath(SP) + os.sep), 'OUT_DIR must lie in my scratch folder'
os.makedirs(OUT)
REAL_PY = sys.executable  # the interpreter running this harness (3.10 or newer); /usr/bin/python3 on this machine is 3.9.6
RESERVED_ABSENT = 'm6_collision_paper_scratch_archive'

def write(p, text, mode=0o644):
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w') as f:
        f.write(text)
    os.chmod(p, mode)

def make_shims(base, log):
    sh = base + '/shims'
    write(sh + '/lake', '#!/bin/sh\nprintf \'lake %s\\n\' "$*" >> "' + log + '"\n'
          'if [ "$1" = env ] && [ "$2" = lean ] && [ "$3" = --version ]; then\n'
          '  echo "Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit SHIM, Release)"; exit 0; fi\n'
          'if [ "$1" = build ]; then exit 97; fi\nexit 96\n', 0o755)
    write(sh + '/lean', '#!/bin/sh\nprintf \'lean %s\\n\' "$*" >> "' + log + '"\nexit 96\n', 0o755)
    return sh

def make_replica(base):
    r = base + '/replica'
    if os.path.lexists(r):
        for d, ds, fs in os.walk(r):
            for n in ds:
                p = os.path.join(d, n)
                if not os.path.islink(p):
                    os.chmod(p, 0o755)
        shutil.rmtree(r)
    write(r + '/lakefile.toml', 'name = "replica"\n')
    write(r + '/lean-toolchain', 'leanprover/lean4:v4.34.1\n')
    os.makedirs(r + '/scripts/plateau_slide_failure', exist_ok=True)
    for n in os.listdir(OPEN + '/base_driver'):
        shutil.copyfile(OPEN + '/base_driver/' + n, r + '/scripts/plateau_slide_failure/' + n)
    shutil.copyfile(CAND, r + '/scripts/plateau_slide_failure/verify_plateau_slide_failure.sh')
    write(r + '/docs/m6_evidence/toolchain.txt', 'stand-in\n')
    write(r + '/docs/m6_evidence/sub/deep/file.txt', 'stand-in\n')
    write(r + '/docs/m2_plateau_mask_arcs_slide_failure_evidence/focused/toolchain.txt', 'stand-in\n')
    write(r + '/docs/nomarker_evidence/data.txt', 'stand-in\n')
    write(r + '/docs/some_report.md', 'stand-in\n')
    write(r + '/scratch/run/toolchain.txt', 'stand-in\n')
    os.makedirs(r + '/scratch/run/sub')
    os.makedirs(r + '/scratch/plain')
    os.makedirs(r + '/outside_plain')
    os.makedirs(r + '/outside_plain2')
    return r

def snapshot(root):
    out = {}
    for d, ds, fs in os.walk(root):
        for n in ds + fs:
            p = os.path.join(d, n)
            st = os.lstat(p)
            rel = os.path.relpath(p, root)
            if stat.S_ISLNK(st.st_mode):
                out[rel] = ('link', os.readlink(p))
            elif stat.S_ISDIR(st.st_mode):
                out[rel] = ('dir', stat.S_IMODE(st.st_mode))
            else:
                out[rel] = ('file', stat.S_IMODE(st.st_mode), st.st_size, hashlib.sha256(open(p, 'rb').read()).hexdigest())
    return out

def run_case(base, case, results):
    name, setup, evidence, expect, kwargs = case
    r = make_replica(base)
    log = base + '/shimlog.txt'
    open(log, 'w').close()
    shims = make_shims(base, log)
    env = {'PATH': shims + ':' + os.path.dirname(REAL_PY) + ':/usr/bin:/bin', 'HOME': base + '/home', 'LC_ALL': 'C'}
    cwd = r
    ctx = {'r': r, 'base': base, 'env': env, 'cwd': cwd, 'cs': bool(os.pathconf(base, 11))}
    if callable(expect):
        expect = expect(ctx)
    if setup:
        setup(ctx)
    env, cwd = ctx['env'], ctx['cwd']
    ev = evidence(ctx) if callable(evidence) else evidence
    if ev is not None:
        env['EVIDENCE'] = ev
    assert os.path.realpath(cwd) != REPO and not os.path.realpath(cwd).startswith(REPO + os.sep)
    odd_mode = stat.S_IMODE(os.lstat(base + '/replica/docs').st_mode) if not os.path.islink(base + '/replica/docs') else None
    if odd_mode is not None and odd_mode != 0o755:
        os.chmod(base + '/replica/docs', 0o755)
    before = snapshot(base + '/replica')
    if odd_mode is not None and odd_mode != 0o755:
        os.chmod(base + '/replica/docs', odd_mode)
    p = subprocess.run(['/bin/sh', 'scripts/plateau_slide_failure/verify_plateau_slide_failure.sh'], cwd=cwd, env=env,
                       capture_output=True, text=True, errors='replace', timeout=120)
    if odd_mode is not None and odd_mode != 0o755:
        os.chmod(base + '/replica/docs', 0o755)
    after = snapshot(base + '/replica')
    calls = open(log).read().splitlines()
    created = sorted(k for k in after if k not in before)
    changed = sorted(k for k in before if k in after and before[k] != after[k])
    removed = sorted(k for k in before if k not in after)
    if p.returncode == 2 and not calls and not created and not changed and not removed and p.stdout == '':
        outcome = 'REFUSED'
    elif p.returncode == 97 and calls == ['lake env lean --version',
            'lake build TurmiteLean.Highways.PlateauSlideFailure.MaskArcs TurmiteLean.Highways.PlateauSlideFailure.SlideFailure']:
        outcome = 'ACCEPTED'
    else:
        outcome = 'OTHER'
    want_created = kwargs.get('created')
    ok = outcome == expect[0] and (len(expect) == 1 or outcome != 'REFUSED' or ('(' + expect[1] + ')') in p.stderr)
    if outcome == 'ACCEPTED' and want_created is not None:
        ok = ok and created == sorted(want_created)
    results.append({'case': name, 'evidence': ev, 'expect': list(expect), 'outcome': outcome, 'status': p.returncode,
                    'stderr': p.stderr, 'stdout': p.stdout, 'calls': calls, 'created': created, 'changed': changed,
                    'removed': removed, 'met': ok, 'note': kwargs.get('note', '')})
    first = p.stderr.strip().splitlines()[0][:170] if p.stderr.strip() else ''
    print(('MET     ' if ok else 'NOT MET ') + name + ' | expect ' + '/'.join(expect) + ' | got ' + outcome + ' status '
          + str(p.returncode) + ' | created ' + repr(created) + ' | ' + first)

def L(src, dst):
    def f(ctx):
        os.symlink(src, os.path.join(ctx['r'], dst))
    return f

def seq(*fs):
    def f(ctx):
        for g in fs:
            g(ctx)
    return f

def docs_as_link(ctx):
    os.rename(ctx['r'] + '/docs', ctx['r'] + '/realdocs')
    os.symlink('realdocs', ctx['r'] + '/docs')

def cwd_through_link(ctx):
    if os.path.islink(ctx['base'] + '/replica_alias'):
        os.unlink(ctx['base'] + '/replica_alias')
    os.symlink('replica', ctx['base'] + '/replica_alias')
    ctx['cwd'] = ctx['base'] + '/replica_alias'

def py_shim(body):
    def f(ctx):
        d = ctx['base'] + '/pyshim'
        if os.path.lexists(d):
            shutil.rmtree(d)
        write(d + '/python3', '#!/bin/sh\n' + body + '\n', 0o755)
        ctx['env']['PATH'] = d + ':' + ctx['env']['PATH']
    return f

def cases():
    c = []
    A, R2 = ('ACCEPTED',), ('REFUSED',)
    def add(name, setup, ev, expect, **kw):
        c.append((name, setup, ev, expect, kw))
    # S1 the marker reached through an alias two levels up, outside docs
    add('S1a alias into a subdirectory of a completed run', L('run/sub', 'scratch/alias'), 'scratch/alias/new', ('REFUSED', 'marker'))
    add('S1b alias to an ordinary directory', L('plain', 'scratch/alias'), 'scratch/alias/new', A, created=['scratch/plain/new', 'scratch/plain/new/toolchain.txt'])
    # S2 docs itself a link; the destination named through the target
    add('S2a docs is a link; child of an archive named through the target', docs_as_link, 'realdocs/m6_evidence/new', R2)
    add('S2b docs is a link; an absent reserved name through the target', docs_as_link, 'realdocs/' + RESERVED_ABSENT, ('REFUSED', 'reserved'))
    add('S2c docs is a link; a deeper child of a suffix-named folder through the target', docs_as_link, 'realdocs/nomarker_evidence/new', ('REFUSED', 'archive'))
    add('S2d docs is a link; a fresh plain name through the target', docs_as_link, 'realdocs/fresh_plain', A, created=['realdocs/fresh_plain', 'realdocs/fresh_plain/toolchain.txt'])
    # S3 the working directory reached through a link
    add('S3a cwd through a link; child of an archive', cwd_through_link, 'docs/m6_evidence/sub/new', R2)
    add('S3b cwd through a link; fresh scratch', cwd_through_link, 'scratch/o', A, created=['scratch/o', 'scratch/o/toolchain.txt'])
    # S4 leaf names the shell could mangle
    for i, leaf in enumerate(['with space', '~tilde', 'star*', "it's", '$HOME', 'back\\slash', 'semi;colon', '-rf', '>redirect', 'café']):
        add('S4.%d odd leaf %r' % (i, leaf), None, 'scratch/' + leaf, A, created=['scratch/' + leaf, 'scratch/' + leaf + '/toolchain.txt'])
    add('S4.x odd leaf beneath an archive', None, 'docs/m6_evidence/sub/with space', R2)
    # S5 slashes and dots
    add('S5a trailing /. on a fresh name', None, 'scratch/o/.', R2)
    add('S5b doubled trailing slash', None, 'scratch/o1//', A, created=['scratch/o1', 'scratch/o1/toolchain.txt'])
    add('S5c doubled inner slash', None, 'scratch//o2', A, created=['scratch/o2', 'scratch/o2/toolchain.txt'])
    add('S5d dot-dot out of the replica and back', None, lambda ctx: '../replica/scratch/o3', A, created=['scratch/o3', 'scratch/o3/toolchain.txt'])
    add('S5e dot-dot through an archive to a marker folder', None, 'docs/m6_evidence/../../scratch/run/sub/new', ('REFUSED', 'marker'))
    add('S5f tab in the name', None, 'scratch/a\tb', ('REFUSED', 'leaf'))
    add('S5g carriage return in the name', None, 'scratch/a\rb', ('REFUSED', 'leaf'))
    # S6 the guard's own failure
    add('S6a python3 prints nothing, exit 0', py_shim('exit 0'), 'scratch/p1', R2)
    add('S6b python3 prints a relative path, exit 0', py_shim('echo scratch/p2; exit 0'), 'scratch/p2', R2)
    add('S6c python3 prints a path and exits 3', py_shim('echo /tmp/never_created_gka; exit 3'), 'scratch/p3', R2)
    add('S6d python3 prints two lines', py_shim('printf "%s\\n%s\\n" "$PWD/scratch/p4" "$PWD/scratch/p5"; exit 0'), 'scratch/p4', R2,
        note='two lines: no single absolute destination')
    # S7 markers of odd kinds
    add('S7a marker is a FIFO-less odd entry: a link to itself', L('toolchain.txt', 'scratch/plain/toolchain.txt'), 'scratch/plain/new', ('REFUSED', 'marker'))
    add('S7b marker name in another case (TOOLCHAIN.TXT) in an ordinary folder', lambda ctx: write(ctx['r'] + '/scratch/plain/TOOLCHAIN.TXT', 'x\n'), 'scratch/plain/new', ('REFUSED', 'marker'),
        note='on a case-insensitive volume the lookup of toolchain.txt finds it: REFUSED; on a case-sensitive volume it is another name: ACCEPTED')
    # S8, S9 limit probes: an archive NAME that is a link to a directory outside docs (my spec does not cover it)
    add('S8 PROBE reserved name is a link to an outside folder; child', lambda ctx: os.symlink('../outside_plain', ctx['r'] + '/docs/' + RESERVED_ABSENT),
        'docs/' + RESERVED_ABSENT + '/new', R2, note='limit probe: the reference refuses (not under docs after resolution)')
    add('S9 PROBE suffix-named link to an outside folder; child', lambda ctx: os.symlink('../outside_plain2', ctx['r'] + '/docs/alias_evidence'),
        'docs/alias_evidence/new', R2, note='limit probe: the reference refuses (not under docs after resolution)')
    # S10 a file where a directory is expected, and a destination at docs itself
    add('S10a a report file as parent', None, 'docs/some_report.md/new', ('REFUSED', 'parent'))
    add('S10b the destination is docs itself', None, 'docs', ('REFUSED', 'exists'))
    add('S10c the destination is the working directory', None, '.', ('REFUSED', 'leaf'))
    add('S10d a fresh child directly in docs whose name ends in _evidence', None, 'docs/brand_new_evidence', A,
        created=['docs/brand_new_evidence', 'docs/brand_new_evidence/toolchain.txt'], note='as the reference: the suffix rule concerns existing directories above the destination')
    add('S10e a case variant of an existing archive as the leaf', None, 'docs/M6_EVIDENCE', R2,
        note='case-insensitive volume: the entry exists (REFUSED exists or reserved); case-sensitive: a fresh sibling, ACCEPTED')
    if V2:
        for i, case in enumerate(c):
            if case[0].startswith('S8 ') or case[0].startswith('S9 '):
                c[i] = (case[0], case[1], case[2], ('REFUSED', 'archive'), case[4])
        RES = 'docs/' + RESERVED_ABSENT
        res_out = lambda ctx: os.symlink('../outside_plain', ctx['r'] + '/' + RES)
        add('T1 reserved name is a link out; the child spelled in the TARGET, relative', res_out, 'outside_plain/new', ('REFUSED', 'archive'))
        add('T2 the same, absolute', res_out, lambda ctx: ctx['r'] + '/outside_plain/new', ('REFUSED', 'archive'))
        add('T3 upper-case suffix link out; a deeper child spelled in the target',
            lambda ctx: (os.symlink('../outside_plain2', ctx['r'] + '/docs/alias_EVIDENCE'), os.makedirs(ctx['r'] + '/outside_plain2/deep')),
            'outside_plain2/deep/new', ('REFUSED', 'archive'))
        add('T4 reserved name is a link to a link; child spelled in the final target',
            lambda ctx: (os.symlink('outside_plain', ctx['r'] + '/hop'), os.symlink('../hop', ctx['r'] + '/' + RES)),
            'outside_plain/new', ('REFUSED', 'archive'))
        dang = lambda ctx: os.symlink('../nowhere', ctx['r'] + '/' + RES)
        add('T5a dangling reserved link; scratch destination', dang, 'scratch/o', A, created=['scratch/o', 'scratch/o/toolchain.txt'])
        add('T5b dangling reserved link; fresh name in docs', dang, 'docs/fresh_plain', A, created=['docs/fresh_plain', 'docs/fresh_plain/toolchain.txt'])
        add('T5c dangling reserved link; the destination AT it', dang, RES, ('REFUSED', 'exists'))
        add('T5d dangling reserved link; a child beneath it', dang, RES + '/new', ('REFUSED', 'parent'))
        add('T6 reserved name is a link to the replica root; scratch destination', lambda ctx: os.symlink('..', ctx['r'] + '/' + RES), 'scratch/o', ('REFUSED', 'archive'),
            note='every destination in the replica is beneath that archive by identity')
        add('T7 a FILE in docs whose name ends in _evidence; scratch destination', lambda ctx: write(ctx['r'] + '/docs/note_evidence', 'x\n'), 'scratch/o', A,
            created=['scratch/o', 'scratch/o/toolchain.txt'])
        add('T8 ACTUAL fault: reserved name is a self-loop link (stat gives ELOOP); scratch destination',
            lambda ctx: os.symlink(RESERVED_ABSENT, ctx['r'] + '/' + RES), 'scratch/o', ('REFUSED', 'lookup'))
        add('T9 ACTUAL fault: docs cannot be listed (mode 311); scratch destination', lambda ctx: os.chmod(ctx['r'] + '/docs', 0o311), 'scratch/o', ('REFUSED', 'lookup'))
        add('T10 ACTUAL fault: docs cannot be searched (mode 600); scratch destination', lambda ctx: os.chmod(ctx['r'] + '/docs', 0o600), 'scratch/o', ('REFUSED', 'lookup'))
        add('T11 an ordinary sibling of a link target; child', res_out, 'outside_plain2/new', A, created=['outside_plain2/new', 'outside_plain2/new/toolchain.txt'])
        add('T12 suffix link out; child of the target reached through a second link',
            lambda ctx: (os.symlink('../outside_plain2', ctx['r'] + '/docs/alias_evidence'), os.symlink('../outside_plain2', ctx['r'] + '/scratch/second')),
            'scratch/second/new', ('REFUSED', 'archive'))
    if V3:
        mk = lambda *ds: (lambda ctx: [os.makedirs(ctx['r'] + '/' + d, exist_ok=True) for d in ds])
        nest = seq(mk('docs/ordinary'), L('../../outside_plain', 'docs/ordinary/deep_link_evidence'))
        add('U1 nested archive link; child through the name', nest, 'docs/ordinary/deep_link_evidence/new', ('REFUSED', 'archive'))
        add('U2 nested archive link; child directly in the target, absolute', nest, lambda ctx: ctx['r'] + '/outside_plain/new', ('REFUSED', 'archive'))
        add('U3 nested archive link; child through a second alias with a plain name inside docs',
            seq(nest, L('../outside_plain', 'docs/plain_alias')), 'docs/plain_alias/new', ('REFUSED', 'archive'))
        add('U4 real archive directory three levels down, mixed-case suffix; fresh leaf below an existing deeper parent',
            mk('docs/a/b/real_Evidence/x'), 'docs/a/b/real_Evidence/x/new', ('REFUSED', 'archive'))
        add('U5 archive name INSIDE an archive, a link out; child directly in its target',
            L('../../../outside_plain2', 'docs/m6_evidence/sub/inner_evidence'), 'outside_plain2/new', ('REFUSED', 'archive'))
        plain = seq(L('../outside_plain', 'docs/plain_link'), mk('outside_plain/x_evidence'))
        add('U6 PROBE archive name reachable only through a plain link out of docs; child through that spelling', plain,
            'docs/plain_link/x_evidence/new', A, note='limit H5 of my specification: not discovered, no marker')
        add('U7 PROBE the same directory; child spelled directly', plain, 'outside_plain/x_evidence/new', A, note='limit H5 of my specification')
        add('U8 unrelated sibling of the nested link target, absolute', nest, lambda ctx: ctx['r'] + '/outside_plain2/new', A,
            created=['outside_plain2/new', 'outside_plain2/new/toolchain.txt'])
        loops = seq(nest, L('.', 'docs/ordinary/loop'), L('../..', 'docs/ordinary/back'), L('lb', 'docs/ordinary/la'), L('la', 'docs/ordinary/lb'))
        add('U9a link cycles with plain names; scratch destination', loops, 'scratch/o', A, created=['scratch/o', 'scratch/o/toolchain.txt'])
        add('U9b link cycles with plain names; the nested archive is still refused', loops, 'docs/ordinary/deep_link_evidence/new', ('REFUSED', 'archive'))
        add('U9c link cycles; a fresh leaf spelled twice through the loop', loops, 'docs/ordinary/loop/loop/fresh', A,
            created=['docs/ordinary/fresh', 'docs/ordinary/fresh/toolchain.txt'])
        up = seq(mk('docs/ordinary'), L('..', 'docs/ordinary/up_evidence'))
        add('U10a nested archive name that is a link to docs itself; fresh plain name in docs', up, 'docs/fresh_plain', ('REFUSED', 'archive'))
        add('U10b the same; scratch destination', up, 'scratch/o', A, created=['scratch/o', 'scratch/o/toolchain.txt'])
        add('U11 ACTUAL fault: a nested directory of docs cannot be listed (mode 000); scratch destination',
            seq(mk('docs/ordinary/locked'), lambda ctx: os.chmod(ctx['r'] + '/docs/ordinary/locked', 0)), 'scratch/o', ('REFUSED', 'lookup'))
        add('U12 ACTUAL fault: a nested self-loop link named ring_evidence; scratch destination',
            seq(mk('docs/ordinary'), L('ring_evidence', 'docs/ordinary/ring_evidence')), 'scratch/o', ('REFUSED', 'lookup'))
        odd = seq(mk('docs/ordinary'), lambda ctx: write(ctx['r'] + '/docs/ordinary/file_evidence', 'x\n'),
                  L('nowhere', 'docs/ordinary/dangling_evidence'), L('../some_report.md', 'docs/ordinary/tofile_evidence'))
        add('U13a nested file, dangling link and link to a file, all named *_evidence; scratch destination', odd, 'scratch/o', A,
            created=['scratch/o', 'scratch/o/toolchain.txt'])
        add('U13b the same; a fresh plain leaf beside them', odd, 'docs/ordinary/fresh', A,
            created=['docs/ordinary/fresh', 'docs/ordinary/fresh/toolchain.txt'])
        deep = 'docs/' + '/'.join('d%d' % i for i in range(40)) + '/deep_evidence'
        add('U14 forty directories deep, an archive at the bottom; child', mk(deep), deep + '/new', ('REFUSED', 'archive'))
        add('U15 archive-named link to a plain directory INSIDE docs; child of that directory spelled directly',
            seq(mk('docs/ordinary', 'docs/plainreal'), L('../plainreal', 'docs/ordinary/in_evidence')), 'docs/plainreal/new', ('REFUSED', 'archive'))
        twin = mk('docs/ordinary/Twin_evidence', 'docs/ordinary/twin_evidence')
        add('U16 twin spellings; a third spelling as the fresh leaf', twin, 'docs/ordinary/TWIN_EVIDENCE',
            lambda ctx: (('ACCEPTED',) if ctx['cs'] else ('REFUSED', 'exists')),
            note='case-sensitive volume: a fresh sibling, ACCEPTED; case-insensitive volume: the entry exists')
        add('U17 twin spellings; child of the lower-case one', twin, 'docs/ordinary/twin_evidence/new', ('REFUSED', 'archive'))
    return c

def volume_mode(path):
    try:
        v = os.pathconf(path, 11)
    except OSError as e:
        return 'pathconf failed: %r' % (e,)
    return 'case-sensitive' if v else 'case-insensitive'

def run_all(base, label):
    os.makedirs(base)
    os.makedirs(base + '/home')
    print('== ' + label + ': ' + base + ' | pathconf(_PC_CASE_SENSITIVE) says ' + volume_mode(base) + ' ==')
    results = []
    for case in cases():
        run_case(base, case, results)
    json.dump(results, open(OUT + '/results_' + label + '.json', 'w'), indent=1, ensure_ascii=False)
    met = sum(1 for x in results if x['met'])
    print('== ' + label + ': cases %d, met %d, not met %d ==' % (len(results), met, len(results) - met))
    return results

status_before = subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'status', '--porcelain'], capture_output=True, text=True).stdout
print('candidate: ' + CAND + ' sha256 ' + hashlib.sha256(open(CAND, 'rb').read()).hexdigest())
run_all(OUT + '/vol', 'scratch_volume')
if CS:
    img, mnt = OUT + '/cs.dmg', OUT + '/mnt'
    os.makedirs(mnt)
    subprocess.run(['hdiutil', 'create', '-size', '32m', '-fs', 'Case-sensitive APFS', '-volname', 'nscsample', img], check=True, capture_output=True)
    subprocess.run(['hdiutil', 'attach', '-nobrowse', '-mountpoint', mnt, img], check=True, capture_output=True)
    try:
        run_all(mnt + '/work', 'case_sensitive_image')
    finally:
        subprocess.run(['hdiutil', 'detach', mnt], capture_output=True)
status_after = subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'status', '--porcelain'], capture_output=True, text=True).stdout
print('repository status unchanged by the sample: ' + str(status_before == status_after) + ' (%d entries)' % len(status_after.splitlines()))
