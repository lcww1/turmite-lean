"""Phase 6b helper (text only; starts no process): unified diff of the report's third and fourth versions, section 5
(the sixth version of the passages in both, unchanged) replaced in both by a one-line marker. Writes
final/diff_v3_v4.txt once."""
import difflib

A = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/final/'
V3, V4 = A + 'main_text_v3.md', A + 'main_text_v4.md'
S6 = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_phase6/replacement_passages.md'
s6 = open(S6, encoding='utf-8').read()
t3, t4 = open(V3, encoding='utf-8').read(), open(V4, encoding='utf-8').read()
assert t3.count(s6) == 1 and t4.count(s6) == 1
v3 = t3.replace(s6, '[SECTION 5, sixth version]\n')
v4 = t4.replace(s6, '[SECTION 5, sixth version]\n')
diff = difflib.unified_diff(v3.split('\n'), v4.split('\n'), 'main_text_v3.md', 'main_text_v4.md', lineterm='', n=0)
out = '\n'.join(diff) + '\n'
with open(A + 'diff_v3_v4.txt', 'x', encoding='utf-8') as handle:
    handle.write(out)
print('diff lines:', out.count('\n'), '; hunks:', out.count('\n@@'))
