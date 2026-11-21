"""Phase A2 tail probe: copy a placed module, inserting `example : (1 : Nat) = 2 := rfl` immediately before its closing
`end TurmiteLean.Parity` line (the Phase A probe text). Compiling the copy must report exactly one error, at that line.
Usage (paths written out by the caller, one module per command): python3 -I make_tailprobe.py <module.lean> <probe.lean>
"""
import sys
src, dst = sys.argv[1:3]
text = open(src, encoding='utf-8').read()
assert text.endswith('end TurmiteLean.Parity\n'), 'unexpected module tail'
lines = text.split('\n')
idx = len(lines) - 2
assert lines[idx] == 'end TurmiteLean.Parity'
lines.insert(idx, 'example : (1 : Nat) = 2 := rfl')
open(dst, 'w', encoding='utf-8').write('\n'.join(lines))
print('opened:', src)
print('written:', dst, '; example inserted at line', idx + 1, '; the end line moves to', idx + 2)
