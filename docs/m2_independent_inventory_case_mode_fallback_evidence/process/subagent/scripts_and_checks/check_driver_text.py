"""check_driver_text.py -- byte checks of a driver text (no Lean is run): ASCII only, LF line ends, a final LF, no
backslash, no tab, and the two patterns of the verifier's terminal-sliding source scan (lines 461-465 of
scripts/verify_parity.sh at ccf81af0) applied exactly as the scan applies them to a file not named KernelAudit.lean.
Usage: python3 -I check_driver_text.py FILE      (prints one line per check; exit 0 iff all pass)"""
import re, sys

data = open(sys.argv[1], 'rb').read()
text = data.decode('utf-8')
checks = [
    ('ASCII only', all(b < 128 for b in data)),
    ('no CR', b'\r' not in data),
    ('ends with one LF', data.endswith(b'\n') and not data.endswith(b'\n\n')),
    ('no backslash (no escape that a writing tool could alter)', b'\\' not in data),
    ('no tab', b'\t' not in data),
    ('scan pattern 1: not re.search(r"\\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\\b")',
     not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', text)),
    ('scan pattern 2: not re.search(r"#eval|#reduce")', not re.search(r'#eval|#reduce', text)),
]
for what, ok in checks:
    print(('PASS ' if ok else 'FAIL ') + what)
hits = [m.group(0) for m in re.finditer(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b|#eval|#reduce', text)]
print(f'{len(data)} bytes, {text.count(chr(10))} lines; forbidden-pattern hits: {hits}')
sys.exit(0 if all(ok for _, ok in checks) else 1)
