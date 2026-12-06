"""Generate conform.lean from conform_template.lean and the orchestrator's targets_fixed.lean (text processing only).

Run as: python3 -I gen_conform.py (absolute paths are fixed below). It starts no process. It reads the two files,
extracts each `#check (... : Prop)` block of targets_fixed.lean verbatim (from just after `#check ` up to and
including the closing ` : Prop)`), takes the theorem name from the nearest preceding comment line `-- T1 <name>` or
`-- T2 <name>`, and replaces the one marker line of the template by, for each block in file order,

    example : <the parenthesised proposition, verbatim> :=
      @<name>

It refuses to overwrite an existing output file. It prints the line ranges, the names, the sha256 of each input and
of the output, and checks that each extracted proposition occurs verbatim in both the targets file and the output.
"""

import hashlib
import os
import sys

TARGETS = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs_inputs_open/targets_fixed.lean'
TEMPLATE = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs/conform_template.lean'
OUT = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs/conform.lean'
MARKER = '-- @@GENERATED_TARGET_EXAMPLES@@'
EXPECTED = [('T1', 'topRight_cell_not_connected_lower_support'), ('T2', 'singlePass_support_side')]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    if os.path.exists(OUT):
        print('refusing to overwrite existing output ' + OUT, file=sys.stderr)
        return 1
    targets_raw = open(TARGETS, 'rb').read()
    template_raw = open(TEMPLATE, 'rb').read()
    targets = targets_raw.decode('utf-8')
    template = template_raw.decode('utf-8')
    lines = targets.split('\n')
    blocks = []
    i = 0
    while i < len(lines):
        if lines[i].startswith('#check ('):
            name = None
            j = i - 1
            while j >= 0 and lines[j].startswith('--'):
                parts = lines[j].split()
                if len(parts) == 3 and parts[0] == '--' and parts[1] in ('T1', 'T2'):
                    name = (parts[1], parts[2])
                    break
                j -= 1
            k = i
            while k < len(lines) and not lines[k].endswith(' : Prop)'):
                k += 1
            if k == len(lines):
                print('unterminated #check block at line %d' % (i + 1), file=sys.stderr)
                return 1
            block = '\n'.join(lines[i:k + 1])
            prop = block[len('#check '):]
            blocks.append((name, prop, i + 1, k + 1))
            i = k + 1
        else:
            i += 1
    if [b[0] for b in blocks] != EXPECTED:
        print('unexpected blocks: %r' % ([(b[0], b[2], b[3]) for b in blocks],), file=sys.stderr)
        return 1
    if template.count(MARKER) != 1:
        print('marker count in template: %d' % template.count(MARKER), file=sys.stderr)
        return 1
    generated = []
    for (tag, name), prop, first, last in blocks:
        generated.append('-- generated from targets_fixed.lean lines %d to %d (%s %s)' % (first, last, tag, name))
        generated.append('example : ' + prop + ' :=')
        generated.append('  @' + name)
        generated.append('')
    out_text = template.replace(MARKER, '\n'.join(generated).rstrip('\n'))
    for (tag, name), prop, first, last in blocks:
        if targets.count(prop) != 1 or out_text.count(prop) != 1:
            print('verbatim check failed for ' + name, file=sys.stderr)
            return 1
    out_raw = out_text.encode('utf-8')
    with open(OUT, 'xb') as handle:
        handle.write(out_raw)
    print('targets_fixed.lean sha256 ' + sha(targets_raw) + ', ' + str(len(lines) - 1) + ' lines')
    print('conform_template.lean sha256 ' + sha(template_raw))
    for (tag, name), prop, first, last in blocks:
        print('%s %s: targets lines %d to %d, %d characters, verbatim in targets and output: yes'
              % (tag, name, first, last, len(prop)))
    print('conform.lean written, sha256 ' + sha(out_raw) + ', ' + str(out_text.count('\n')) + ' lines')
    return 0


if __name__ == '__main__':
    sys.exit(main())
