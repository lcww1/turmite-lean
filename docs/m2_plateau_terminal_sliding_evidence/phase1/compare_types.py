# compare_types.py — compares the printed types of the 28 fixed declarations (A/conform_ctx_out.txt) with the printed
# target propositions (OPEN/targets_fixed_out.txt), whitespace collapsed (run with python3 -I). Writes
# A/compare_types_out.txt.
import re

OPEN = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/pts_inputs_open'
A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/pts'


def blocks(path):
    bl = []
    for line in open(path, encoding='utf-8').read().split('\n'):
        if line == '':
            continue
        if not line[0].isspace():
            bl.append(line)
        else:
            bl[-1] += '\n' + line
    return bl


def norm(s):
    return re.sub(r'\s+', ' ', s).strip()


tb = blocks(OPEN + '/targets_fixed_out.txt')
cb = blocks(A + '/conform_ctx_out.txt')
conf = open(A + '/conform_ctx.lean', encoding='utf-8').read().split('\n')
names = [l[len('#check @'):] for l in conf if l.startswith('#check @') and l != '#check @Parity.blank']
assert len(tb) == 28, len(tb)
assert len(names) == 28
assert len(cb) == 29, len(cb)
rep = []
ok = 0
for n, (t, c, name) in enumerate(zip(tb, cb[:28], names), 1):
    tt = norm(t)
    assert tt.endswith(' : Prop'), tt[-20:]
    tt = tt[:-len(' : Prop')]
    cc = norm(c)
    assert cc.startswith(name + ' : '), (name, cc[:60])
    cc = cc[len(name + ' : '):]
    same = (tt == cc)
    ok += same
    rep.append('%2d %-34s printed type identical to the target (whitespace collapsed): %s' % (n, name, same))
    if not same:
        rep.append('   target: ' + tt)
        rep.append('   decl  : ' + cc)
rep.append('identical: %d of 28' % ok)
rep.append('last block: ' + norm(cb[28]))
open(A + '/compare_types_out.txt', 'w', encoding='utf-8').write('\n'.join(rep) + '\n')
print('\n'.join(rep))
