#!/usr/bin/env python3
# Orchestrator: print the text of every error-flagged tool result in a COPY of the subagent's record since a stamp,
# with the tool call it answers (tool name and target path or shortened command head). Agent-id-shaped tokens are
# masked. Reads nothing else of the record.
# Usage: python3 -I error_results_fcv.py <transcript copy .jsonl> <ISO start> [<max characters per result, default 600>]
import sys, json, re

def main():
    if len(sys.argv) not in (3, 4):
        sys.exit('usage: error_results_fcv.py <transcript copy .jsonl> <ISO start> [<max chars>]')
    path, start = sys.argv[1], sys.argv[2]
    mx = int(sys.argv[3]) if len(sys.argv) == 4 else 600
    calls = {}
    n = 0
    mask = lambda s: re.sub(r'\ba[0-9a-f]{16}\b', '[ID]', s)
    with open(path, encoding='utf-8') as f:
        for line in f:
            try:
                d = json.loads(line)
            except Exception:
                continue
            ts = d.get('timestamp') or ''
            msg = d.get('message') or {}
            content = msg.get('content')
            if not isinstance(content, list):
                continue
            for c in content:
                if not isinstance(c, dict):
                    continue
                if c.get('type') == 'tool_use':
                    inp = c.get('input') or {}
                    tgt = inp.get('file_path') or (inp.get('command') or '')[:120]
                    calls[c.get('id')] = (ts, c.get('name'), tgt)
                elif c.get('type') == 'tool_result' and c.get('is_error') and ts >= start:
                    n += 1
                    cts, name, tgt = calls.get(c.get('tool_use_id'), ('?', '?', '?'))
                    body = c.get('content')
                    if isinstance(body, list):
                        body = ' '.join(x.get('text', '') for x in body if isinstance(x, dict))
                    print('--- error-flagged result %d: result stamp %s; call stamp %s; tool %s; target %s' % (
                        n, ts, cts, name, mask(str(tgt))))
                    print(mask(str(body))[:mx])
    print('error-flagged results since %s: %d' % (start, n))

main()
