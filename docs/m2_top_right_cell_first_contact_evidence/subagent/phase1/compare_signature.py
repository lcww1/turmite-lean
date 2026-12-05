"""Compare the plain #check output of conform_out.txt with the orchestrator's targets_fixed_out.txt (text only).

Normalisation: drop the leading "topRight_cell_ne_first_contact : " and the trailing " : Prop", print the
qualified `Parity.blank` as `blank` (the conformance namespace opens TurmiteLean.Parity), collapse white space.
"""
import re

CONFORM = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/conform_out.txt'
TARGET = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_open/targets_fixed_out.txt'
PREFIX = 'topRight_cell_ne_first_contact : '

conf = open(CONFORM, encoding='utf-8').read().split('\n')
starts = [k for k, ln in enumerate(conf) if ln.startswith(PREFIX)]
assert len(starts) == 2, starts
plain = '\n'.join(conf[starts[0]:starts[1]])[len(PREFIX):]
target = open(TARGET, encoding='utf-8').read().rstrip('\n')
assert target.endswith(' : Prop'), 'unexpected end of the targets output'
target = target[:-len(' : Prop')]


def norm(s):
    return re.sub(r'\s+', ' ', s.replace('Parity.blank', 'blank')).strip()


a, b = norm(plain), norm(target)
print('plain #check body (normalised):', len(a), 'characters')
print('targets_fixed_out body (normalised):', len(b), 'characters')
print('identical after normalisation:', a == b)
print('occurrences of Parity.blank replaced: conform %d, targets %d' % (plain.count('Parity.blank'),
                                                                        target.count('Parity.blank')))
if a != b:
    k = next(i for i in range(min(len(a), len(b))) if a[i] != b[i])
    print('first difference at', k, repr(a[k - 40:k + 40]), repr(b[k - 40:k + 40]))
