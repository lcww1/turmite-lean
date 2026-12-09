"""Step 6. Structural read-back of the unchanged export against the freshly built objects with the reviewed
comparator (scripts/Compare.lean of the reviewed audit, run from its path, unmodified; it needs lean4export's
Export.Parse objects, read in place), then the three pipeline controls: the reviewed audit's own fixtures
(valid, ill-typed body, forbidden axiom), copied here and hash-checked, run through nanoda with this audit's policy."""
import json, shutil, sys
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from common import *

mods = (W / 'coverage/import-roots.txt').read_text().split()
compare = AUD / 'scripts/Compare.lean'
print('comparator sha256:', sha256(compare))
env = env_pinned(str(W / 'olean') + ':' + str(EXPORT_LIB))
rc = run('focused-match', [LEAN, '-j1', '--run', compare, W / 'exports/focused.ndjson', *mods], W, env, limit=2400)
print('read-back stdout:', (W / 'logs/focused-match.stdout').read_text().strip()[:300])
print('read-back stderr:', (W / 'logs/focused-match.stderr').read_text().strip()[:300])
assert rc == 0, 'read-back did not exit 0'
pinned = committed_pins()
assert sha256(compare) == pinned['scripts/Compare.lean'], 'comparator differs from the committed manifest'
expect = {'valid': 0, 'illtyped': 101, 'forbidden': 1}
out = {}
for name, want in expect.items():
    src = AUD / 'controls' / (name + '.ndjson')
    dst = W / 'controls' / (name + '.ndjson')
    shutil.copyfile(src, dst)
    assert sha256(dst) == pinned['controls/' + name + '.ndjson'], name
    cfg = dict(export_file_path=str(dst), use_stdin=False, num_threads=2, stack_size_bytes=33554432, permitted_axioms=AXIOMS,
               unpermitted_axiom_hard_error=True, unsafe_permit_all_axioms=False, nat_extension=True, string_extension=True,
               pp_to_stdout=False, pp_declars=[], print_success_message=True, print_axioms=True,
               pp_output_path=str(W / 'controls' / (name + '-pretty.txt')))
    (W / 'configs' / (name + '.json')).write_text(json.dumps(cfg, indent=2) + '\n')
    (W / 'controls' / (name + '-pretty.txt')).write_text('')
    rc = run('control-' + name, [NANODA, W / 'configs' / (name + '.json')], W, dict(os.environ, RUST_BACKTRACE='1'), limit=120)
    so = (W / 'logs' / ('control-' + name + '.stdout')).read_text().strip()
    se = (W / 'logs' / ('control-' + name + '.stderr')).read_text().strip()
    out[name] = dict(exit=rc, expected=want, stdout=so[:200], stderr_first_lines=se.split('\n')[:4])
    print('control %-9s exit %3d (expected %3d) | stdout %r | stderr %r' % (name, rc, want, so[:80], ' / '.join(se.split('\n')[:3])[:200]))
(W / 'controls/results.json').write_text(json.dumps(out, indent=2) + '\n')
assert all(v['exit'] == v['expected'] for v in out.values()), out
for path, want in PINNED.items():
    assert sha256(path) == want, path
print('tool hashes unchanged after the run')
