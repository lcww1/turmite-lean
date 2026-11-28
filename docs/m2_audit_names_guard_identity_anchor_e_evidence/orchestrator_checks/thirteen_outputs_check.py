#!/usr/bin/env python3
"""Orchestrator (audit names, guard identity, anchor E): read-only comparison of the thirteen verifier outputs of this milestone's one
production run with the baseline's, the placed verifier with the session's second version, and the run's captured
output with the previous milestone's. Reads the named files only; writes nothing; starts no process.
usage: python3 -I thirteen_outputs_check.py <captured run output> <second version of the verifier>"""
import datetime, hashlib, os, re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
NEW = REPO + 'docs/m2_audit_names_guard_identity_anchor_e_evidence/'
OLD = REPO + 'docs/m2_verifier_repair_terminal_contact_evidence/'
NAMES = ['toolchain.txt'] + [p + s for p in ('', 'highways_', 'plateau_', 'plateau_separation_', 'plateau_first_contact_',
         'plateau_terminal_sliding_') for s in ('kernel_axiom_audit.txt', 'theorem_statements.txt')]
h = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
print('time', datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%d %H:%M:%S GMT'))
same = 0
for n in NAMES:
    a, b = h(NEW + n), h(OLD + n)
    same += a == b
    print('%-9s %s  %8d bytes  %s' % ('identical' if a == b else 'DIFFERS', a, os.path.getsize(NEW + n), n))
print('outputs identical to docs/m2_verifier_repair_terminal_contact_evidence: %d of %d' % (same, len(NAMES)))
aud = open(NEW + 'plateau_terminal_sliding_kernel_axiom_audit.txt', encoding='utf-8').read().splitlines()
st = open(NEW + 'plateau_terminal_sliding_theorem_statements.txt', encoding='utf-8').read().splitlines()
print('terminal-sliding audit: %d records, %d beginning with the private prefix | signature blocks: %d' % (
    len(aud), sum(1 for l in aud if l.startswith("'_private.")), sum(1 for l in st if re.match(r'^@?TurmiteLean\.', l))))
ver = REPO + 'scripts/verify_parity.sh'
print('placed verifier: sha256 %s, %d lines | equal to the final scratch version given: %s' % (
    h(ver), open(ver, 'rb').read().count(b'\n'), h(ver) == h(sys.argv[2])))
out = open(sys.argv[1], 'rb').read()
lines = out.decode('utf-8', 'replace').splitlines()
print('captured run output: %d bytes, %d lines, sha256 %s | last line %r | Compiled lines %d | lines with warning or error %d' % (
    len(out), len(lines), hashlib.sha256(out).hexdigest(), lines[-1], sum(1 for l in lines if l.startswith('Compiled ')),
    sum(1 for l in lines if re.search(r'warning|error', l))))
print('captured run output equal to the previous milestone\'s verify_parity_output.txt: %s' % (out == open(OLD + 'verify_parity_output.txt', 'rb').read()))
