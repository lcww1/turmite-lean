"""Step 4. Export of the selected roots with their complete dependencies by the reviewed, unpatched lean4export
(executed in place, read-only; hash checked in step 1), then the nanoda check with the reviewed policy: two workers,
32 MiB stacks, Nat and String extensions, exactly three permitted axioms, hard error, permit-all disabled."""
import json, sys
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from common import *

mods = (W / 'coverage/import-roots.txt').read_text().split()
names = (W / 'coverage/focused-roots.txt').read_text().splitlines()
assert names and len(names) == len(set(names))
rc = run('focused-export', [EXPORTER, *mods, '--', *names], W, env_pinned(W / 'olean'), stdout_path=W / 'exports/focused.ndjson', limit=2400)
assert rc == 0, 'export failed'
(W / 'coverage/principal-roots.txt').write_text(''.join(n + '\n' for n in PRINCIPAL))
assert set(PRINCIPAL) <= set(names), sorted(set(PRINCIPAL) - set(names))
principal = list(PRINCIPAL)
config = dict(export_file_path=str(W / 'exports/focused.ndjson'), use_stdin=False, num_threads=2, stack_size_bytes=33554432,
              permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True, unsafe_permit_all_axioms=False, nat_extension=True,
              string_extension=True, pp_to_stdout=False, pp_declars=principal, print_success_message=True, print_axioms=True,
              pp_output_path=str(W / 'coverage/focused-pretty.txt'))
(W / 'configs/focused.json').write_text(json.dumps(config, indent=2) + '\n')
(W / 'coverage/focused-pretty.txt').write_text('')            # the printer needs an existing destination
env = dict(os.environ, RUST_BACKTRACE='1')
rc = run('focused-check', [NANODA, W / 'configs/focused.json'], W, env, limit=7200)
print('nanoda stdout:', (W / 'logs/focused-check.stdout').read_text().strip()[:300])
print('nanoda stderr bytes:', (W / 'logs/focused-check.stderr').stat().st_size)
print('export bytes:', (W / 'exports/focused.ndjson').stat().st_size, '| sha256', sha256(W / 'exports/focused.ndjson'))
assert rc == 0, 'nanoda did not exit 0'
