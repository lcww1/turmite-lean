# Orchestrator: scan a subagent transcript's RESULTS for failures (the lesson of the corner-avoidance review: failed
# draft-stage runs are visible only in the results). Usage: python3 -I failscan.py <transcript.jsonl> [all]
# Lists every Bash call whose result carries the harness error flag or a concrete failure marker, except calls whose
# command only READS a document (sed -n / cat / grep / head / tail / awk of a .md, .txt, .py or .sh file) unless `all`.
import json, sys, re
order = []; results = {}
for l in open(sys.argv[1], encoding='utf-8'):
    l = l.strip()
    if not l: continue
    r = json.loads(l)
    if r.get('type') == 'assistant':
        m = r.get('message') or {}; c = m.get('content'); w = r.get('wireToolInputs') or {}
        if isinstance(c, list):
            for b in c:
                if isinstance(b, dict) and b.get('type') == 'tool_use' and b.get('name') == 'Bash':
                    tid = b.get('id'); shown = b.get('input', {}).get('command', '')
                    wc = (w.get(tid) or {}).get('command', shown) if isinstance(w.get(tid), dict) else shown
                    order.append((r.get('timestamp'), tid, wc))
    elif r.get('type') == 'user':
        m = r.get('message') or {}; c = m.get('content')
        if isinstance(c, list):
            for b in c:
                if isinstance(b, dict) and b.get('type') == 'tool_result':
                    cc = b.get('content')
                    txt = '\n'.join(x.get('text', '') for x in cc if isinstance(x, dict)) if isinstance(cc, list) else str(cc)
                    results[b.get('tool_use_id')] = (b.get('is_error'), txt)
SPP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
pat = re.compile(r"(Traceback \(most recent call last\)|AssertionError|\b[A-Za-z_]*exit[= ]([1-9]\d*)\b|no such file or directory|No such file or directory|command not found|"
                 r"Permission denied|Exit code [1-9]|was denied|blocked by|CHECK FAIL|CHECKS? FAILED|verify_parity: FAIL|: error|error:|unknown (constant|identifier)|unsolved goals)")
reader = re.compile(r"^\s*cd \S+ && (date -u[^&;]*(&&|;)\s*)?(sed -n|cat|grep|head|tail|awk|wc|ls|cut)\b[^|;&]*\.(md|txt|py|sh|lean|tmpl)\b[^;&]*$", re.S)
show_all = len(sys.argv) > 2 and sys.argv[2] == 'all'
shown = 0; skipped = 0
for i, (t, tid, c) in enumerate(order):
    ie, txt = results.get(tid, (None, ''))
    ms = list(pat.finditer(txt))
    if not (ie or ms): continue
    if not show_all and not ie and reader.match(c) and len(c) < 700:
        skipped += 1; continue
    shown += 1
    print(f"#{i} {t[11:23] if t else '?'} is_error={ie} | cmd: {c[:170].replace(chr(10), '⏎').replace(SPP, '<SP>')}")
    seen = set()
    for mm in ms[:5]:
        s = max(0, mm.start() - 100); x = txt[s:mm.end() + 150].replace('\n', '⏎').replace(SPP, '<SP>')
        if x not in seen: print("      …" + x[:330]); seen.add(x)
    if ie and not ms: print("      RES: " + txt[:330].replace('\n', '⏎').replace(SPP, '<SP>'))
print("calls listed:", shown, "| document-reading calls skipped:", skipped, "| Bash calls:", len(order))
