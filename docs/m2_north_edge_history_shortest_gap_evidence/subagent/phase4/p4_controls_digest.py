"""Text processing only (Phase 4, Task A): a short digest of my controls table controls/results.txt.

  python3 -I p4_controls_digest.py OUT

For every line of the table: its label, its exit field and the first 90 characters of its 'required:' field and of
its 'first line:' field; then counts by exit status and the labels whose required outcome mentions 'report'.
Writes OUT (exclusive creation) and prints it. Starts no process.
"""
import hashlib
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'


def main(out_path):
    data = open(f'{A}/controls/results.txt', 'rb').read()
    out = [f'controls/results.txt: lines {data.count(b"\n")}, bytes {len(data)}, '
           f'sha256 {hashlib.sha256(data).hexdigest()}']
    rows = 0
    by_exit = {}
    report_rows = []
    for number, line in enumerate(data.decode('utf-8').split('\n'), 1):
        if not line.strip():
            continue
        fields = [part.strip() for part in line.split(' | ')]
        match = re.match(r'exit (\d+)$', fields[1]) if len(fields) > 1 else None
        if not match:
            out.append(f'line {number} (not a row): {line[:150]}')
            continue
        rows += 1
        label = fields[0]
        status = int(match.group(1))
        by_exit.setdefault(status, []).append(label)
        required = next((f for f in fields if f.startswith('required:')), '')
        first = next((f for f in fields if f.startswith('first line:')), '')
        if 'report' in required.lower():
            report_rows.append(label)
        out.append(f'{label} | exit {status} | {required[:90]} | {first[:90]}')
    out.append(f'rows: {rows}')
    for status in sorted(by_exit):
        out.append(f'exit {status}: {len(by_exit[status])}: {" ".join(by_exit[status])}')
    out.append(f'rows whose required field mentions report: {len(report_rows)}: {" ".join(report_rows)}')
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(out) + '\n')
    print('\n'.join(out))


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: p4_controls_digest.py OUT')
    main(sys.argv[1])
