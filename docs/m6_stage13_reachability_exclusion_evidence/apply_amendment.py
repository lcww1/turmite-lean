"""Phase A2: apply the orchestrating session's doc-comment amendment (docstring_amendment.json, final list, sha256
705a0aff...) to the three module TEMPLATES. Every path is written out; the loop only walks the literal list below.
Asserts: the JSON hash; exactly the three module keys and eight replacements; each old text occurs exactly ONCE in
its template; each replacement keeps the number of lines; each template keeps its line count; every `theorem` line
keeps its line number; and the text outside the replaced passages is unchanged (checked by undoing the replacements).
Usage: python3 -I apply_amendment.py
"""
import hashlib, json

JSON = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx_inputs_open/docstring_amendment.json'
JSON_SHA = '705a0aff15f55c494a31b99ebdad798c1a87d7dc5ef562cc2c51160c6342ee2b'
PAIRS = [
    ('ReturnChronology.lean',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/templates/ReturnChronology.lean.tmpl',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/templates2/ReturnChronology.lean.tmpl'),
    ('Stage13ReturnWindow.lean',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/templates/Stage13ReturnWindow.lean.tmpl',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/templates2/Stage13ReturnWindow.lean.tmpl'),
    ('Stage13ReachabilityExclusion.lean',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/templates/Stage13ReachabilityExclusion.lean.tmpl',
     '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/templates2/Stage13ReachabilityExclusion.lean.tmpl'),
]
OPENED, WROTE = [], []

raw = open(JSON, 'rb').read()
OPENED.append(JSON)
assert hashlib.sha256(raw).hexdigest() == JSON_SHA, 'amendment JSON sha256 mismatch'
amend = json.loads(raw.decode('utf-8'))
assert sorted(amend) == sorted(p[0] for p in PAIRS), sorted(amend)
assert sum(len(v) for v in amend.values()) == 8, 'not eight replacements'

def theorem_lines(text):
    return [(i + 1, l) for i, l in enumerate(text.split('\n')) if l.startswith('theorem ')]

total = 0
for key, src, dst in PAIRS:
    old_text = open(src, encoding='utf-8').read()
    OPENED.append(src)
    t = old_text
    for k, (old, new) in enumerate(amend[key], 1):
        n = t.count(old)
        assert n == 1, (key, k, 'old text occurs %d times' % n)
        assert old.count('\n') == new.count('\n'), (key, k, 'line count of the replacement differs')
        assert new not in old_text, (key, k, 'new text already present')
        t = t.replace(old, new)
        total += 1
        print('%s replacement %d: old text found once; %d line(s) -> %d line(s)' % (key, k, old.count('\n'), new.count('\n')))
    assert t.count('\n') == old_text.count('\n'), (key, 'template line count changed')
    assert theorem_lines(t) == [(i, l) for i, l in theorem_lines(old_text)], (key, 'a theorem line moved or changed')
    back = t
    for old, new in reversed(amend[key]):
        assert back.count(new) == 1, (key, 'new text not unique, cannot undo')
        back = back.replace(new, old)
    assert back == old_text, (key, 'text outside the replaced passages changed')
    open(dst, 'w', encoding='utf-8').write(t)
    WROTE.append(dst)
    print('%s: template %d lines (unchanged), %d theorem lines at unchanged numbers, undo check PASS' % (
        key, old_text.count('\n'), len(theorem_lines(t))))
print('replacements applied:', total)
print('files opened (%d):' % len(OPENED))
for p in OPENED:
    print('  ' + p)
print('files written (%d):' % len(WROTE))
for p in WROTE:
    print('  ' + p)
print('APPLY AMENDMENT PASS')
