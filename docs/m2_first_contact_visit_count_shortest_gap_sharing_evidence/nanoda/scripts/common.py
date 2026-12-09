"""Shared paths and helpers of the focused nanoda audit (first-contact visit counts and sharing at v = u + rho + 3; adapted from the south-support-side driver). Orchestrating session's own
driver, written after reading the reviewed audit's scripts (run.py, scope.py, build.py, export.py, select_roots.py,
configs.py, final-configs.py, index_export.py, Compare.lean, Inventory.lean, controls.sh) as text. It never writes
outside W and never runs a script of the reviewed audit directory. Heavy steps run one at a time under nice -n 19."""
import datetime, hashlib, json, os, pathlib, subprocess, sys, time

REPO = pathlib.Path('/Users/liamwelsh/Claude/turmite-lean')
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
W = SP / 'fcv_nanoda_final'                # the audit's own fresh workspace (the run on the final bytes)
AUD = pathlib.Path('/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03')
TOOLCHAIN = pathlib.Path('/Users/liamwelsh/.elan/toolchains/leanprover--lean4---v4.34.1')
LEAN = TOOLCHAIN / 'bin/lean'
EXPORTER = AUD / 'tools/lean4export/.lake/build/bin/lean4export'
EXPORT_LIB = AUD / 'tools/lean4export/.lake/build/lib/lean'
NANODA = AUD / 'tools/cargo-target/release/nanoda_bin'
BUNDLE = REPO / 'docs/m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03'   # committed at 97a25569


def committed_pins():
    """path (as the reviewed audit's manifests write it) -> sha256, from the COMMITTED copies of its manifests."""
    pins = {}
    for name in ('manifests/audit-material.sha256', 'manifests/binaries.sha256'):
        for line in (BUNDLE / name).read_text().splitlines():
            digest, path = line.split('  ', 1)
            pins[path] = digest
    return pins


_PINS = committed_pins()
PINNED = {  # the three executables, pinned by the committed manifests/binaries.sha256
    str(EXPORTER): _PINS['tools/lean4export/.lake/build/bin/lean4export'],
    str(NANODA): _PINS['tools/cargo-target/release/nanoda_bin'],
    str(LEAN): _PINS[str(LEAN)],
}
MODEL_SCRIPTS = ['scripts/run.py', 'scripts/scope.py', 'scripts/build.py', 'scripts/export.py', 'scripts/select_roots.py',
                 'scripts/configs.py', 'scripts/final-configs.py', 'scripts/index_export.py', 'scripts/Inventory.lean',
                 'scripts/Compare.lean', 'scripts/controls.sh']
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
NEW_PREFIX = 'TurmiteLean.Highways.PlateauFirstContactVisitCount'
SOUTHSIDE = {'TurmiteLean.Highways.' + 'Plateau' + 'SouthSupport' + 'Side.' + x for x in ('SouthSide', 'SharedBaseCurve')}
LOWERROW = {'TurmiteLean.Highways.' + 'Plateau' + 'LowerRowSeparation.TopRightCell'}
TOPRIGHT = {'TurmiteLean.Highways.PlateauTopRightCell.FirstContact'}
TERMINAL = {'TurmiteLean.Highways.PlateauTerminalSliding.' + x for x in ('ShiftedData', 'Slide', 'Terminal', 'Witnesses')}
CONTACT = {'TurmiteLean.Highways.PlateauFirstContact.' + x for x in ('LocalLaws', 'Contact', 'StoppedShadow', 'Bounds')}
SEPARATION = {'TurmiteLean.Highways.PlateauSeparation.' + x for x in ('Shadow', 'EndStrip', 'Infinitude')}
PLATEAU = {'TurmiteLean.Highways.Plateau.' + x for x in ('Geometry', 'Exponential', 'Polynomial')}
GROWTH = {'TurmiteLean.Highways.' + x for x in ('WordWalker', 'FourLeftFourRight', 'GrowthClock', 'AreaClock', 'ZeroTours',
                                                 'TourStarts', 'Clock', 'EdgeClock', 'VisitedBridge')}
PRINCIPAL = ['TurmiteLean.Highways.PlateauFirstContactVisitCount.' + x for x in (
    'firstContact_later_visits_pos', 'firstContact_later_visits_mod_four',
    'firstContact_four_le_later_visits_of_not_exchanged', 'firstContact_exchanged_of_gap_three',
    'firstContact_later_counts_of_gap_four_of_not_exchanged', 'topRight_cell_shares_iff_onGamma_succ',
    'topRight_cell_not_shares_iff_onGamma_succ_succ', 'topRight_cell_onGamma_succ_xor_succ_succ')]


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def env_pinned(lean_path):
    env = dict(os.environ)
    for key in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LAKE_PACKAGES_DIR', 'LAKE_CACHE_DIR', 'LAKE_HOME'):
        env.pop(key, None)
    env.update(ELAN_TOOLCHAIN='leanprover/lean4:v4.34.1', LEAN_SYSROOT=str(TOOLCHAIN), LEAN_NUM_THREADS='2',
               LEAN_PATH=str(lean_path), PATH=str(TOOLCHAIN / 'bin') + ':/usr/bin:/bin')
    return env


def run(label, args, cwd, env, stdout_path=None, limit=3600):
    """One process at a time, at low priority, with BSD time; records a JSON row like the reviewed run.py."""
    logs = W / 'logs'
    logs.mkdir(parents=True, exist_ok=True)
    out = pathlib.Path(stdout_path) if stdout_path else logs / (label + '.stdout')
    meta = {'label': label, 'cwd': str(cwd), 'argv': [str(a) for a in args],
            'start_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'limit_s': limit, 'stdout': str(out)}
    t = time.time()
    with open(out, 'wb') as o, open(logs / (label + '.stderr'), 'wb') as e:
        p = subprocess.run(['/usr/bin/nice', '-n', '19', '/usr/bin/time', '-l', '-o', str(logs / (label + '.time')), *map(str, args)],
                           cwd=str(cwd), env=env, stdout=o, stderr=e, timeout=limit)
    meta['exit'] = p.returncode
    meta['wall_s'] = round(time.time() - t, 3)
    (logs / (label + '.json')).write_text(json.dumps(meta, indent=2) + '\n')
    print(label, 'exit', p.returncode, 'wall_s', meta['wall_s'], flush=True)
    return p.returncode
