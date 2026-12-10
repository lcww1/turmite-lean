"""Text comparison only (subagent scratch, Phase 1): for each named private helper, take the lines from its
`private theorem NAME` line up to (not including) the next line that starts a docstring, a comment block, a
`#print` line, an `end` line or another theorem, in a frozen source and in a new module, strip trailing blank lines,
and report whether the two blocks are identical. Usage:
  python3 -I compare_helpers.py FROZEN_FILE NEW_FILE NAME [NAME ...]
It reads the two files and prints; it writes nothing and starts no process."""
import sys


def block(lines, name):
    head = 'private theorem ' + name + ' '
    start = None
    for i, line in enumerate(lines):
        if line.startswith(head) or line.rstrip('\n') == head.rstrip():
            if start is not None:
                return None, 'twice'
            start = i
    if start is None:
        return None, 'absent'
    out = [lines[start]]
    for line in lines[start + 1:]:
        if (line.startswith('/--') or line.startswith('/-') or line.startswith('#print') or line.startswith('end ')
                or line.startswith('theorem ') or line.startswith('private theorem ')):
            break
        out.append(line)
    while out and out[-1].strip() == '':
        out.pop()
    return out, start + 1


def main():
    frozen_path, new_path = sys.argv[1], sys.argv[2]
    with open(frozen_path, encoding='utf-8') as f:
        frozen = f.readlines()
    with open(new_path, encoding='utf-8') as f:
        new = f.readlines()
    for name in sys.argv[3:]:
        a, la = block(frozen, name)
        b, lb = block(new, name)
        if a is None or b is None:
            print(f'{name}: frozen {la}, new {lb}: NOT COMPARED')
            continue
        same = a == b
        print(f'{name}: frozen line {la} ({len(a)} lines), new line {lb} ({len(b)} lines): '
              f'{"IDENTICAL" if same else "DIFFERENT"}')
        if not same:
            for i, (x, y) in enumerate(zip(a, b)):
                if x != y:
                    print(f'  first difference at block line {i + 1}:')
                    print('  frozen: ' + x.rstrip('\n'))
                    print('  new:    ' + y.rstrip('\n'))
                    break


main()
