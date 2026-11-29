"""char_inventory.py -- the characters outside ASCII in a text, and leftover placeholders (Phase 2 step 6, kie).
For each non-ASCII character: its code point, its Unicode name, how often it occurs and on which lines. Also every
line that holds the string 'TBD' or a C0 control other than LF, and whether the text ends with LF. Reads one file,
writes one (mode 'x') and prints it.
Usage: python3 -I char_inventory.py TEXT OUT.txt      This file is ASCII."""
import hashlib, sys, unicodedata

src, dst = sys.argv[1], sys.argv[2]
data = open(src, 'rb').read()
text = data.decode('utf-8')
found = {}
for no, line in enumerate(text.split('\n'), 1):
    for ch in line:
        if ord(ch) > 0x7E or (ord(ch) < 0x20 and ch != '\t'):
            found.setdefault(ch, []).append(no)
out = [f'{src}', f'sha256 {hashlib.sha256(data).hexdigest()}; {len(data)} bytes; ends with LF: {data.endswith(b"\n")}']
out.append(f'characters outside printable ASCII (TAB counted separately): {len(found)} distinct')
for ch in sorted(found):
    lines = found[ch]
    shown = sorted(set(lines))
    out.append(f'  U+{ord(ch):04X} {unicodedata.name(ch, "(no name)")}: {len(lines)} times, lines {shown[:40]}'
               + (' ...' if len(shown) > 40 else ''))
tabs = [no for no, line in enumerate(text.split('\n'), 1) if '\t' in line]
out.append(f'lines holding a TAB: {tabs}')
tbd = [no for no, line in enumerate(text.split('\n'), 1) if 'TBD' in line]
out.append(f'lines holding "TBD": {tbd}')
with open(dst, 'x', encoding='utf-8') as f:
    f.write('\n'.join(out) + '\n')
print('\n'.join(out))
