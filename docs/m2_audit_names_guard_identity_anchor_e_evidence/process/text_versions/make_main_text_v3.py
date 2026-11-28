# make_main_text_v3.py -- Phase 4, step 1: builds A/main_text_v3.md from the FROZEN A/main_text_v2.md.
# Applies the session's findings S2-3 (re-wrap of v2 lines 32-34 and 127-129: whitespace only), S2-2 (two sentences
# added to the paragraph "Who decided and wrote what.", its v2 sentences kept verbatim) and S2-1 (the paragraph
# "Failures, by party." reframed, the subagent's two later Phase 3 entries added, the session's part shortened to a
# pointer). Nothing else changes; the assertions below check it. Writes main_text_v3.md and
# changes_main_v2_to_v3.txt with mode 'x' (never overwrites). Usage: python3 -I make_main_text_v3.py A
import difflib, hashlib, sys, textwrap

A = sys.argv[1]
SRC, DST, CHG = A + '/main_text_v2.md', A + '/main_text_v3.md', A + '/changes_main_v2_to_v3.txt'
BS, LAQ, RAQ = chr(92), chr(0xab), chr(0xbb)
WIDTH = 117

raw2 = open(SRC, 'rb').read()
sha2 = hashlib.sha256(raw2).hexdigest()
assert sha2 == '9e9cffec985a7de4d9c9fd3cd354d5526f39eb1cb88626884a7bfb7c244b2cfa', sha2
text2 = raw2.decode('utf-8')
assert text2.endswith('\n') and not text2.endswith('\n\n')
lines = text2[:-1].split('\n')
assert len(lines) == 158, len(lines)


def L(n):
    return lines[n - 1]


def rewrap(first, last, breaks, indent):
    old = lines[first - 1:last]
    rest = ' '.join(x.strip() for x in old)
    parts = []
    for b in breaks:
        assert rest.count(b) == 1, b
        i = rest.index(b)
        parts.append(rest[:i].rstrip())
        rest = rest[i:]
    parts.append(rest)
    new = [indent + p for p in parts]
    assert ' '.join(new).split() == ' '.join(old).split()
    assert all(len(x) <= 120 for x in new), [len(x) for x in new]
    return new


def wrap(par):
    out = textwrap.wrap(par, width=WIDTH, break_long_words=False, break_on_hyphens=False)
    assert ' '.join(out).split() == par.split()
    return out


# S2-3 (a): v2 lines 32-34; line 32 holds the escaped name pattern, which stays byte for byte
assert L(32).startswith('(`(?:') and L(32).endswith('in a payload,') and L(34) == 'the output format are unchanged.'
new_32_34 = rewrap(32, 34, ['`Quot.sound` in a payload', 'The other five stages'], '')
# S2-3 (b): v2 lines 127-129 (section 5, third bullet; its continuation lines are indented by two spaces)
assert L(127).startswith('  disposable disk image,') and L(127).endswith('untracked files is the')
assert L(129) == '  `orchestrator_checks/untracked_list_digest.txt`).'
new_127_129 = rewrap(127, 129, ['untracked files is the', '`orchestrator_checks/untracked_list_digest.txt`'], '  ')

# S2-2: the paragraph "Who decided and wrote what." (v2 lines 133-139)
assert L(133).startswith('Who decided and wrote what. The session (Claude Fable 5.2):') and L(140) == ''
who2 = ' '.join(L(n) for n in range(133, 140))
anchor = "the evidence folder's README and the commit message. "
assert who2.count(anchor) == 1 and who2.endswith('(one `cp` each) and this text.')
s_a = ("The session's own writes into the repository, as the snapshot of its clock records them (`process/`, "
       "entry 1): the creation of the branch and the placement of the commission's record, one command each. ")
s_b = (" This list ends where this text was frozen: later acts are not in it, among them the subagent's second "
       "reading of the session's two texts, its placement of this text, its placement of the evidence files and "
       "its one commit (the last two are named in the evidence folder's README).")
who3 = who2.replace(anchor, anchor + s_a) + s_b

# S2-1: the paragraph "Failures, by party." (v2 lines 141-155)
assert L(141).startswith('Failures, by party.') and L(156) == ''
fail2 = ' '.join(L(n) for n in range(141, 156))
head2 = "Failures, by party. The subagent's (`process/subagent/`, `process/failures_and_reruns.txt`): "
head3 = ("Failures, by party, up to the freezing of this text; the fuller list of both parties, generated at the "
         "placement of the evidence files, is `process/failures_and_reruns.txt`. The subagent's, dated by its log "
         "entries (`process/subagent/`): ")
mid2 = "(its second version prints the exact one); its Phase 1 wording for T-7, withdrawn as F-1. "
mid3 = ("(its second version prints the exact one); 19:09:27, a wrong `grep` expression in a check of this text's "
        "second version (a corrected check of record was made next); 19:10:32, a command that failed on shell "
        "quoting before it ran anything (nothing written; rerun); its Phase 1 wording for T-7, withdrawn as F-1. ")
sess2 = "The session's, as it states them (`process/`): "
sess3 = ("The session's, as it states them: its last list, appended unchanged after the subagent's part of "
         "`process/failures_and_reruns.txt`, under a heading that marks it as the session's.")
assert fail2.startswith(head2) and fail2.count(mid2) == 1 and fail2.count(sess2) == 1
assert fail2.index(mid2) < fail2.index(sess2)
assert fail2.endswith('("The session did not check the stored bytes of its own brief.").')
sub2 = fail2[len(head2):fail2.index(sess2)]
fail3 = head3 + sub2.replace(mid2, mid3) + sess3

new = (lines[0:31] + new_32_34 + lines[34:126] + new_127_129 + lines[129:132]
       + wrap(who3) + [''] + wrap(fail3) + lines[155:158])
text3 = '\n'.join(new) + '\n'
raw3 = text3.encode('utf-8')

# Checks: sections 1 to 5 keep their words; the closing paragraph is unchanged; the escapes and guillemets are kept;
# the added text is ASCII.
cut = '## 6 Provenance'
assert text2.count(cut) == 1 and text3.count(cut) == 1
assert text2.split(cut)[0].split() == text3.split(cut)[0].split()
assert text3.endswith('\n'.join(lines[155:158]) + '\n')
n_lesc, n_resc = text3.count(BS + 'u00ab'), text3.count(BS + 'u00bb')
assert n_lesc == text2.count(BS + 'u00ab') == 2 and n_resc == text2.count(BS + 'u00bb') == 2
assert text3.count(LAQ) == text2.count(LAQ) and text3.count(RAQ) == text2.count(RAQ)
added = s_a + s_b + head3 + mid3 + sess3
assert all(ord(c) < 128 for c in added)
long3 = [(i + 1, len(x)) for i, x in enumerate(new) if len(x) > 120]
long2 = [(i + 1, len(x)) for i, x in enumerate(lines) if len(x) > 120]

sha3 = hashlib.sha256(raw3).hexdigest()
with open(DST, 'xb') as f:
    f.write(raw3)
diff = ''.join(difflib.unified_diff(text2.splitlines(True), text3.splitlines(True),
                                    'main_text_v2.md', 'main_text_v3.md', n=0))
note = f"""changes_main_v2_to_v3.txt -- written by make_main_text_v3.py (Phase 4, step 1).
main_text_v2.md: sha256 {sha2}, {len(lines)} lines (frozen in Phase 3).
main_text_v3.md: sha256 {sha3}, {len(new)} lines.

S2-1 (applied). The paragraph "Failures, by party." now says that it ends at the freezing of this text and where
  the fuller list of both parties is (process/failures_and_reruns.txt, generated at the placement); it says that the
  subagent's entries are dated by its log entries (failures.txt logs the quoting failure at 19:10:32; the session's
  audit times the failed command itself at 19:10:12); it adds the subagent's two Phase 3 entries after 19:02:52
  (failures.txt, 19:09:27 and 19:10:32; no Phase 4 entry exists at this freezing). The session's part is a pointer
  to its last list, which the second version of the generator appends unchanged: the quotations of its items 0-4
  are dropped (its list has items 0-8 now and is the session's to state).
S2-2 (applied). (a) One sentence after the session's list: its writes into the repository as the snapshot of its
  clock records them (entry 1): the branch and the commission's record, one command each. The count is left to
  the session's record, not stated in the subagent's words. (b) One sentence at the end: the list ends where this
  text was frozen; later acts are named as examples; the README names two of them (the placement of the evidence
  files; the commit), not the placement of this text, so the sentence says which two.
S2-3 (applied). v2 lines 32-34 and 127-129 re-wrapped: whitespace only (the token sequences are asserted equal; the
  escaped pattern of line 32 is kept byte for byte: {n_lesc} + {n_resc} escapes). Line 24 (one long quoted record)
  stays, as the session said. Line 4 (125 characters) was not named by S2-3 and is left as it is.
  Lines over 120 characters: v2 {long2}; v3 {long3}.
Checks by this script: sections 1 to 5 have the same words in v2 and v3; the closing paragraph is unchanged; the
  guillemet counts are unchanged; the added text is ASCII; each replaced anchor occurred exactly once.

Unified diff, v2 -> v3 (no context lines):
"""
with open(CHG, 'x', encoding='utf-8') as f:
    f.write(note + diff)
print(f'{DST}: sha256 {sha3}, {len(new)} lines; over 120 characters: {long3}')
print(f'escapes kept: {n_lesc} + {n_resc}; sections 1-5 word sequence identical; closing paragraph identical')
print(f'{CHG}: written ({len(diff.splitlines())} diff lines)')
