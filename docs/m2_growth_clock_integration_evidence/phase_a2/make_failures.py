"""make_failures.py -- Phase A2 step 6 / R5: write A/ev_stage/failures_and_reruns.txt, BY PARTY.
 Part 1, the subagent (Claude Opus 5.5): the full text of its own logs A/failures.txt and A/conduct.txt, copied
         verbatim (they carry the clock readings).
 Part 2, the orchestrating session (Claude Fable 5.2): quoted as given, not retyped -- the list at the end of the
         Phase A2 brief (its lines 256-275, extracted from the file) and the two sentences of the continuation brief
         (extracted from its lines 71-77 by their opening and closing words).
Usage: python3 -I make_failures.py"""
import os, re

SP = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad"
A = SP + "/gci"
a2 = open(SP + "/gci_inputs_a2/brief_gci_a2.md", encoding="utf-8").read().split("\n")
a2b = open(SP + "/gci_inputs_a2b/brief_gci_a2b.md", encoding="utf-8").read().split("\n")
assert a2[254].startswith("## My own failures and odd commands so far"), a2[254]
items = a2[255:275]
assert items[0].startswith("- 22:06:08 GMT") and items[-1].startswith("  sealed file before any use"), (items[0], items[-1])
joined = " ".join(l.strip() for l in a2b[70:77])
q1 = re.search(r'"(The name pattern that the orchestrating session .*? run 2 is the run of record\.)"', joined).group(1)
q2 = re.search(r'"(The first run of the session\'s joint-import check .*? corrected and rerun\.)"', joined).group(1)
out = []
out.append("failures_and_reruns.txt -- m2-growth-clock-integration: every failed or repeated command, breach and harness")
out.append("display of this milestone, BY PARTY. Part 1 is the subagent's own record; Part 2 is the orchestrating session's,")
out.append("quoted as given. Neither party's entries are restated by the other.")
out.append("")
out.append("=" * 100)
out.append("PART 1 -- the subagent (Claude Opus 5.5): its logs failures.txt and conduct.txt, verbatim")
out.append("=" * 100)
out.append("")
out.append("---- failures.txt ----")
out.append(open(A + "/failures.txt", encoding="utf-8").read().rstrip("\n"))
out.append("")
out.append("---- conduct.txt ----")
out.append(open(A + "/conduct.txt", encoding="utf-8").read().rstrip("\n"))
out.append("")
out.append("=" * 100)
out.append("PART 2 -- the orchestrating session (Claude Fable 5.2), quoted as given")
out.append("=" * 100)
out.append("")
out.append("From its Phase A2 brief, section 'My own failures and odd commands so far':")
out.extend(items)
out.append("")
out.append("From its continuation brief of Phase A2:")
out.append('- "' + q1 + '"')
out.append('- "' + q2 + '"')
text = "\n".join(out) + "\n"
p = A + "/ev_stage/failures_and_reruns.txt"
assert os.path.isdir(A + "/ev_stage") and not os.path.lexists(p)
fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
with os.fdopen(fd, "w", encoding="utf-8") as f:
    f.write(text)
print("written:", p, "lines:", text.count("\n"))
print("quoted from the A2 brief: %d lines; from the continuation brief: 2 sentences" % len(items))
