"""Phase A2: comparison of the root scripts/verify.sh run on the fresh scratch replica A/replicas/vsh_replica_a2 with
the preserved original of the previous milestone and with the tracked copies (the Phase A comparison, repeated).
Every path is written out. Writes A/existing_verify_sh_comparison_a2.txt and prints it. Exit 0 iff everything matches.
Usage: python3 -I vsh_compare_a2.py <status-before line count> <status-after line count> <run start> <run end> <exit>
"""
import hashlib, re, sys
NEW = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/existing_verify_sh_output_a2.txt'
ORIG = '/Users/liamwelsh/Claude/turmite-lean/docs/m6_stage13_zero_forcing_evidence/existing_verify_sh_output.txt'
PHASE_A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/existing_verify_sh_output.txt'
PAIRS = [
    ('scripts/TheoremStatements.lean',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/replicas/vsh_replica_a2/scripts/TheoremStatements.lean',
     '/Users/liamwelsh/Claude/turmite-lean/scripts/TheoremStatements.lean'),
    ('docs/kernel_axiom_audit.txt',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/replicas/vsh_replica_a2/docs/kernel_axiom_audit.txt',
     '/Users/liamwelsh/Claude/turmite-lean/docs/kernel_axiom_audit.txt'),
    ('docs/theorem_statements.txt',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/replicas/vsh_replica_a2/docs/theorem_statements.txt',
     '/Users/liamwelsh/Claude/turmite-lean/docs/theorem_statements.txt'),
]
OUT = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/existing_verify_sh_comparison_a2.txt'
st_before, st_after, t0, t1, ex = sys.argv[1:6]
OPENED = []
def rb(p):
    OPENED.append(p)
    return open(p, 'rb').read()
new, orig, pa = rb(NEW), rb(ORIG), rb(PHASE_A)
nl = new.decode('utf-8').split('\n')
if nl and nl[-1] == '':
    nl = nl[:-1]
ok = new == orig and ex == '0' and st_before == st_after
L = ['Comparison of the root scripts/verify.sh run on a FRESH scratch replica in Phase A2 (2026-11-21 %s-%s GMT, exit %s)' % (t0, t1, ex),
     'with the preserved original docs/m6_stage13_zero_forcing_evidence/existing_verify_sh_output.txt and the tracked copies.',
     'Replica: A/replicas/vsh_replica_a2, created 03:01:47-03:01:50 GMT inside a subshell (rsync -a without .git, .lake, backups,',
     'docs/postrelease_* and the two .lake excludes .lake/phase3_reference_reconciliation and .lake/maintenance_adjacent_box,',
     'status 0; then, chained with `;`, mkdir -p of the replica\'s .lake (status 0) and .lake/build copied by rsync -a (status 0);',
     '458M; 0 symbolic links in the replica (find -type l)); inside it, in the same subshell, lean-toolchain',
     'leanprover/lean4:v4.34.1 and lean --version 4.34.1 before the run. scripts/verify.sh prints no PASS line.',
     '',
     '1. output vs the preserved original (byte comparison):',
     '   %s (%d lines); vs the Phase A replica output: %s' % ('identical' if new == orig else 'DIFFERENT', len(nl),
                                                           'identical' if new == pa else 'DIFFERENT'),
     '   numbers in the new output: %d Compiled lines; %s %s %s %s' % (
         sum(1 for l in nl if l.startswith('Compiled ')),
         [l for l in nl if l.startswith('Prepared signatures')], [l for l in nl if l.startswith('Proof-source scan')],
         [l for l in nl if l.startswith('Kernel dependency audit')], [l for l in nl if l.startswith('Preserved all')]),
     '   warning/error lines: %d' % sum(1 for l in nl if re.search(r'warning|error', l, re.I)),
     '',
     '2. the three regenerated files of the replica vs the tracked copies in the repository (byte comparison):']
for name, rep, trk in PAIRS:
    a, b = rb(rep), rb(trk)
    ok &= a == b
    L.append('   %s: %s (%d lines, sha256 %s...)' % (name, 'identical' if a == b else 'DIFFERENT', a.count(b'\n'),
                                                    hashlib.sha256(a).hexdigest()[:16]))
L += ['', 'The repository\'s status was unchanged by the replica run (the porcelain listing before and after: %s and %s lines).'
      % (st_before, st_after),
      'files opened: ' + ', '.join(OPENED), 'VERDICT: %s' % ('PASS' if ok else 'FAIL')]
open(OUT, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
print('\n'.join(L))
sys.exit(0 if ok else 1)
