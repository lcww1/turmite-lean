# count_words_main.py — word count of a report draft under the stated rule (reads one file; writes nothing).
# Rule: remove (1) fenced code blocks, (2) table lines (lines beginning with "|"), (3) every backtick quotation
# immediately followed by an [M2:...] tag, together with its tag, (4) any remaining [M2:...] tag; then count the
# whitespace-separated tokens that contain at least one letter or digit. Also prints the plain whitespace count.
import re, sys
t = open(sys.argv[1], encoding="utf-8").read()
total_plain = len(t.split())
t1 = re.sub(r"```.*?```", " ", t, flags=re.S)
t2 = "\n".join(l for l in t1.split("\n") if not l.lstrip().startswith("|"))
tag = r"\[M2:[^\]]+\]"
t3 = re.sub(r"``[^`].*?``\s?" + tag, " ", t2, flags=re.S)
t3 = re.sub(r"`[^`\n]*`\s?" + tag, " ", t3)
t4 = re.sub(tag, " ", t3)
toks = [w for w in t4.split() if re.search(r"[A-Za-z0-9α-ωΑ-Ω]", w)]
print("whitespace tokens in the whole file:", total_plain)
print("counted words (rule above):", len(toks))
print("plain whitespace tokens after the removals:", len(t4.split()))
