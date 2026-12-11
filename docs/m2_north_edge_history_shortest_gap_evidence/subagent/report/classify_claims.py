"""Text processing only (Phase 4, Task A, step 3): complete a generated claims list with a classification of the
digit-bearing tokens that the text does not mark as values.

  python3 -I classify_claims.py RAW_CLAIMS OUT

Copies RAW_CLAIMS line by line to OUT (exclusive creation); in its last section each line 'token | context' gets a
third field: the class of the token and, where it is a figure, the file it comes from. Prints the count of each class
and every UNCLASSIFIED line. Starts no process.
"""
import re
import sys

RUNS = '/private/tmp/claude-501/s/287161708042/scratchpad/neh/p4_runs_summary.txt'


def classify(token, context):
    bare = token.strip('(),.;:')
    if bare in {'5.5', '5.2'} and 'Claude' in context:
        return 'name: the model versions of the two parties, as the briefs name them'
    if bare == '4' and 'Addendum 4' in context:
        return 'name: Addendum 4, in the commission\'s words'
    if bare == '0' and context.strip().startswith('|') and 'PASS' not in context and context.count('|') >= 6:
        return f'exit status of a run of record, from {RUNS}'
    if re.search(r'conduct \(\d+\w?\)|\(\d+a?\)\s*(and|,|:)', context) and re.fullmatch(r'\(?\d+a?\)?[,.;:)]*', token):
        return 'label of an entry of the subagent\'s conduct log'
    if re.fullmatch(r'[A-Z]{1,2}\d+[a-z]?(\'s)?', bare) or bare in {'1b'} and 'Phase' not in context:
        return 'label of an item, a control, a failure, a check or an example'
    if re.search(r'(exit|exited|status|statuses)\s*' + re.escape(bare) + r'\b', context):
        return f'exit status, from the file named for that sentence or row ({RUNS} for the tables of the subagent\'s runs)'
    if bare == '2026-12-10' or bare == '2026-12-11':
        return 'date of the times in that table or sentence (the files named for them)'
    if bare.startswith('0145710d'):
        return 'abbreviation of the baseline commit 0145710df90a1a7da935e727d1d2a663ade05bcd (item A2)'
    if bare in {'sha256', 'lean4export', 'M2', 'M5', 'c.1', 'c.2'} or re.fullmatch(r'\(?c\.\d', bare):
        return 'name or notation'
    if re.search(r'(section|sections|Phase|Phases|phase|run|runs|Part|item|items|line|lines|hand-back)\s+(\d+[a-z]?\s*(,|and|to)\s*)*'
                 + re.escape(bare) + r'\b', context) or re.search(r'sections? \d', context) and re.fullmatch(r'\d+(\.\d)?', bare):
        return 'structural reference (section, phase, run, part, item or line number)'
    if re.search(r'^\|\s*' + re.escape(bare) + r'\s*\|', context.strip()) or context.strip().startswith('| ' + bare):
        return 'phase or run number of a table row'
    if re.search(r'[+−=<≤%×]\s*$', context.split(token)[0]) or re.search(r'^\s*[+−=<≤%)]', context.split(token, 1)[-1]) \
            or re.search(r'(length|parity|modulo|label|labels|n =|ρ \+|r \+|u \+|is|gives|reads|be|returns?)\s+' + re.escape(bare) + r'\b', context):
        return 'mathematical notation of the statements or of the commission'
    if re.search(r'\b(once|twice|one|two|three|four|five|six|seven|eight|nine)\b', context) and bare in {'1', '2'}:
        return 'mathematical notation of the statements or of the commission'
    return 'UNCLASSIFIED'


def main(raw_path, out_path):
    lines = open(raw_path, encoding='utf-8').read().split('\n')
    if lines and lines[-1] == '':
        lines = lines[:-1]
    out = []
    counts = {}
    unclassified = []
    in_other = False
    for line in lines:
        if line.startswith('== other'):
            in_other = True
            out.append(line + ' | class and source')
            continue
        if in_other and ' | ' in line:
            token, context = line.split(' | ', 1)
            kind = classify(token, context)
            counts[kind] = counts.get(kind, 0) + 1
            if kind == 'UNCLASSIFIED':
                unclassified.append(line)
            out.append(f'{line} | {kind}')
        else:
            out.append(line)
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(out) + '\n')
    for kind, count in sorted(counts.items(), key=lambda item: -item[1]):
        print(f'{count:4d}  {kind}')
    for line in unclassified:
        print('UNCLASSIFIED:', line[:150])


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('usage: classify_claims.py RAW_CLAIMS OUT')
    main(sys.argv[1], sys.argv[2])
