"""Phase 6 helper (text only; starts no process): unified diff of the report's second and third versions, section 5
replaced in both by a one-line marker (section 5 is the session's text, inserted byte for byte; its fifth and sixth
versions are compared in final/passages_v5_v6_diff.txt). Writes final/diff_v2_v3.txt once."""
import difflib

A = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/final/'
V2, V3 = A + 'main_text_v2.md', A + 'main_text_v3.md'
S5 = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_phase5/replacement_passages.md'
S6 = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_phase6/replacement_passages.md'
t2, s5 = open(V2, encoding='utf-8').read(), open(S5, encoding='utf-8').read()
t3, s6 = open(V3, encoding='utf-8').read(), open(S6, encoding='utf-8').read()
assert t2.count(s5) == 1 and t3.count(s6) == 1
v2 = t2.replace(s5, '[SECTION 5, fifth version]\n')
v3 = t3.replace(s6, '[SECTION 5, sixth version]\n')
diff = difflib.unified_diff(v2.split('\n'), v3.split('\n'), 'main_text_v2.md', 'main_text_v3.md', lineterm='', n=0)
out = '\n'.join(diff) + '\n'
with open(A + 'diff_v2_v3.txt', 'x', encoding='utf-8') as handle:
    handle.write(out)
print('diff lines:', out.count('\n'), '; hunks:', out.count('\n@@'))
