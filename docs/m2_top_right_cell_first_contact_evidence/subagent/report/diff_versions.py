"""Phase 5 helper (text only): unified diff of the report's first and second versions, section 5 replaced in both by a
one-line marker (section 5 is the session's text, inserted byte for byte; its own versions are compared elsewhere)."""
import difflib

A = '/private/tmp/claude-501/s/287161708042/scratchpad/trf/final/'
V1, V2 = A + 'main_text_v1.md', A + 'main_text_v2.md'
S4 = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_phase4/replacement_passages.md'
S5 = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_phase5/replacement_passages.md'
v1 = open(V1, encoding='utf-8').read().replace(open(S4, encoding='utf-8').read(), '[SECTION 5, fourth version]\n')
v2 = open(V2, encoding='utf-8').read().replace(open(S5, encoding='utf-8').read(), '[SECTION 5, fifth version]\n')
diff = difflib.unified_diff(v1.split('\n'), v2.split('\n'), 'main_text_v1.md', 'main_text_v2.md', lineterm='', n=0)
out = '\n'.join(diff) + '\n'
with open(A + 'diff_v1_v2.txt', 'x', encoding='utf-8') as handle:
    handle.write(out)
print('diff lines:', out.count('\n'), '; hunks:', out.count('\n@@'))
