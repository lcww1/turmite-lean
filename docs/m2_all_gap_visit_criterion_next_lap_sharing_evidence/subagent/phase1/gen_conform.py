"""Generate the conformance file (subagent scratch, Phase 1, step 5). Text processing only: it reads the four files
named on the command line, writes the one output file named there (under the subagent's scratch folder), prints, and
starts no process. Usage:
  python3 -I gen_conform.py HEAD_PART TARGETS_FILE TAIL_PART OUTPUT

The two propositions of part (vii) are COPIED from TARGETS_FILE, never retyped: each is the text between `#check (`
and the first following ` : Prop)`, preceded in the targets file by a comment line `-- TA NAME` or `-- TB NAME` that
names the theorem. The namespace line and the open line of the targets file are copied as well, so that part (vii)
and the signature block elaborate in the context in which the targets file was checked."""
import hashlib
import re
import sys

head_path, targets_path, tail_path, out_path = sys.argv[1:5]
with open(targets_path, 'rb') as f:
    targets_raw = f.read()
targets = targets_raw.decode('utf-8')
with open(head_path, encoding='utf-8') as f:
    head = f.read()
with open(tail_path, encoding='utf-8') as f:
    tail = f.read()

pairs = re.findall(r'^-- (TA|TB) (\S+)\n#check \((.*?) : Prop\)$', targets, flags=re.DOTALL | re.MULTILINE)
namespaces = re.findall(r'^namespace (\S+)$', targets, flags=re.MULTILINE)
opens = re.findall(r'^open (.+)$', targets, flags=re.MULTILINE)
print(f'targets file {targets_path}: sha256 {hashlib.sha256(targets_raw).hexdigest()}, {len(targets_raw)} bytes')
print(f'propositions found: {len(pairs)} {[(a, b) for a, b, _ in pairs]}')
print(f'namespace lines: {namespaces}; open lines: {opens}')
if len(pairs) != 2 or len(namespaces) != 1 or len(opens) != 1:
    sys.exit('unexpected shape of the targets file: nothing written')
ns = namespaces[0]
for tag, name, prop in pairs:
    if ('#check (' + prop + ' : Prop)') not in targets:
        sys.exit(f'{tag}: extracted text not found verbatim: nothing written')

out = [head.rstrip('\n'), '', '-- (vii) the two propositions of ' + targets_path + ',',
       '-- copied by ' + sys.argv[0] + ' (not retyped), each as example : <proposition> := @<name>,',
       '-- in the namespace and with the open line of that file; then the signature block',
       'namespace ' + ns, 'open ' + opens[0], '']
for tag, name, prop in pairs:
    out.append(f'-- (vii) {tag} {name}')
    out.append(f'example : {prop} :=')
    out.append(f'  @{ns}.{name}')
    out.append('')
out.append(tail.strip('\n'))
out.append('')
out.append('end ' + ns)
text = '\n'.join(out) + '\n'
for tag, name, prop in pairs:
    if (f'example : {prop} :=') not in text:
        sys.exit(f'{tag}: proposition not copied verbatim: nothing written')
with open(out_path, 'x', encoding='utf-8') as f:
    f.write(text)
data = text.encode('utf-8')
print(f'written {out_path}: {len(data)} bytes, {text.count(chr(10))} lines, sha256 {hashlib.sha256(data).hexdigest()}')
