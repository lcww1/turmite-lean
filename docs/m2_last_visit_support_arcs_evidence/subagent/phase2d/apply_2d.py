"""Phase 2d, step 1 (maker: the Phase 1/2 subagent). Text processing only; it starts no process.

Checks that lines 2 to 10 of the shell driver equal P/driver_header_lines_2_to_10_OLD.txt and that line 4 of
TheoremStatements.lean equals P/statements_line_4_OLD.txt, byte for byte; then writes the two files with those lines
replaced by the bytes of P/driver_header_NEW_v3.txt and P/statements_line_4_NEW_v3.txt (no retyping). Nothing else in
the two files changes. The pre-edit copies (pre_2d_*) are made by the calling command before this script runs, and this
script checks that they equal the files it reads.
"""
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
P = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs_inputs_phase2d'
A = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs'
SH = WT + '/scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh'
TS = WT + '/scripts/plateau_last_visit_support_arcs/TheoremStatements.lean'


def read(path):
    with open(path, 'rb') as handle:
        return handle.read()


old_header = read(P + '/driver_header_lines_2_to_10_OLD.txt')
new_header = read(P + '/driver_header_NEW_v3.txt')
old_line4 = read(P + '/statements_line_4_OLD.txt')
new_line4 = read(P + '/statements_line_4_NEW_v3.txt')
assert old_header.endswith(b'\n') and old_header.count(b'\n') == 9, old_header.count(b'\n')
assert new_header.endswith(b'\n') and new_header.count(b'\n') == 13, new_header.count(b'\n')
assert old_line4.endswith(b'\n') and old_line4.count(b'\n') == 1
assert new_line4.endswith(b'\n') and new_line4.count(b'\n') == 1

sh = read(SH)
ts = read(TS)
assert sh == read(A + '/pre_2d_verify_plateau_last_visit_support_arcs.sh')
assert ts == read(A + '/pre_2d_TheoremStatements.lean')

sh_lines = sh.split(b'\n')
assert sh_lines[-1] == b'' and sh_lines[0] == b'#!/bin/sh' and sh_lines[10] == b'#'
assert b'\n'.join(sh_lines[1:10]) + b'\n' == old_header, 'lines 2 to 10 of the shell driver are not the OLD bytes'
assert sh.count(old_header) == 1
new_sh = sh_lines[0] + b'\n' + new_header + b'\n'.join(sh_lines[10:])
assert new_sh.count(b'\n') == sh.count(b'\n') + 4

ts_lines = ts.split(b'\n')
assert ts_lines[-1] == b''
assert ts_lines[3] + b'\n' == old_line4, 'line 4 of TheoremStatements.lean is not the OLD bytes'
new_ts = b'\n'.join(ts_lines[:3]) + b'\n' + new_line4 + b'\n'.join(ts_lines[4:])
assert new_ts.count(b'\n') == ts.count(b'\n')

# Everything outside the replaced lines is unchanged.
assert new_sh.startswith(sh_lines[0] + b'\n' + new_header)
assert new_sh.endswith(b'\n'.join(sh_lines[10:]))
assert new_ts.startswith(b'\n'.join(ts_lines[:3]) + b'\n' + new_line4)
assert new_ts.endswith(b'\n'.join(ts_lines[4:]))

with open(SH, 'wb') as handle:
    handle.write(new_sh)
with open(TS, 'wb') as handle:
    handle.write(new_ts)
print('shell driver: lines 2-10 (9 lines, %d bytes) replaced by 13 lines (%d bytes); %d -> %d bytes'
      % (len(old_header), len(new_header), len(sh), len(new_sh)))
print('TheoremStatements.lean: line 4 (%d bytes) replaced (%d bytes); %d -> %d bytes'
      % (len(old_line4), len(new_line4), len(ts), len(new_ts)))
