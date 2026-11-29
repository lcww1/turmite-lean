"""extract_hdiutil_log.py -- writes, for one guard run folder G (A/guard_<cs|ci>_<rN>), the file G/hdiutil_log.txt (mode
'x'): every block of G/out/guard_log.txt that records an hdiutil command (the line beginning "  $ hdiutil" and its
"exit", "stdout" and "stderr" lines, verbatim) and the line that reports the mount point after the detach. Reads only
G/out/guard_log.txt. ASCII.
Usage: python3 -I extract_hdiutil_log.py G"""
import os, sys

G = os.path.realpath(sys.argv[1])
lines = open(os.path.join(G, 'out', 'guard_log.txt'), encoding='utf-8').read().split('\n')
out = [f'hdiutil_log.txt -- the hdiutil commands of {G}, copied verbatim from out/guard_log.txt by extract_hdiutil_log.py']
for i, l in enumerate(lines):
    if l.startswith('  $ hdiutil '):
        out += lines[i:i + 4]
    elif l.startswith('  attached: ') or l.startswith('after detach: '):
        out.append(l)
with open(os.path.join(G, 'hdiutil_log.txt'), 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print(f'{G}/hdiutil_log.txt: {len(out)} lines; hdiutil commands {sum(1 for l in out if l.startswith("  $ hdiutil "))}')
