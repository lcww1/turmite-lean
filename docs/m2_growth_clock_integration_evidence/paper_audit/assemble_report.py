#!/usr/bin/env python3
"""Orchestrator: assemble the final report from (1) the session's draft of the header and sections 1, 2, 5 and
(2) the subagent's reconciled audit text (sections 3 and 4), with a summary and a small number of scripted edits to
the audit text, each asserted to apply exactly once. Version 3: after the subagent's reviews of the assembled text
in Phase B1, six corrections of the first round and one of the second; each is named in a comment that contains
"B1 correction". Usage: python3 -I assemble_report.py <out.md>"""
import sys, hashlib
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad'
draft = open(SP + '/gci_inputs_b/report_draft_orchestrator.md', encoding='utf-8').read()
audit = open(SP + '/gci/paper_audit_final.md', encoding='utf-8').read()
assert hashlib.sha256(audit.encode()).hexdigest() == '4068f37960247a32ecd1d8c4b8067deb208b8f7bd2acc514d5cf8bdbcf768ecd'

def once(text, old, new):
    assert text.count(old) == 1, ('anchor count', text.count(old), old[:70])
    return text.replace(old, new)

# --- the session's draft: split into header, sections 1-2, section 5
i1 = draft.index('## 1. What now compiles against the M2 baseline')
i5 = draft.index('## 5. Verification, preservation and limits')
head, s12, s5 = draft[:i1], draft[i1:i5], draft[i5:]
# B1 correction: the draft called confined_prefix "the one unconditional time bound in sight"; section 3.2 names a second
s12 = once(s12, "`transfer_epoch`, and the one unconditional time bound in sight, `confined_prefix` (exponential in the carrier).",
           "`transfer_epoch`, and `confined_prefix`, an unconditional but exponential bound of time by the size of a\n  confining carrier (eight-colour walker).")
# B1 correction: a shorthand path
s12 = once(s12, "`TurmiteLean.lean` and `Parity/All.lean` are untouched", "`TurmiteLean.lean` and `TurmiteLean/Parity/All.lean` are untouched")
head = once(head, 'Evidence: `docs/m2_growth_clock_integration_evidence/` (paths below are relative to it). Process, parties, failures\nand reruns: `docs/m2_growth_clock_integration_completion_record.md`.',
            'Evidence: `docs/m2_growth_clock_integration_evidence/` (paths below are relative to it). Process, parties, failures\nand reruns: `docs/m2_growth_clock_integration_completion_record.md`. Sections 1, 2 and 5 were drafted by the\norchestrating session (Claude Fable 5.2) and checked by the subagent (Claude Opus 5.5); sections 3 and 4 are the\nsubagent\'s paper audit after reconciliation with the session\'s sealed notes.')
# B1 correction (first round), in the summary text below: item 3 now gives the second open premise of the joint-dyadic
# route its right role (it is needed to go BEYOND the cofinal common cuts, not to reach them).
# B1 correction (first round), item 4: the collision pair's different rotor fields are marked as a paper inference.
# B1 correction (second round), item 4: the inference also uses the M5 report's statement that the two tours differ.
summary = """## Summary

1. **What compiles.** Nine new modules under `TurmiteLean/Highways` (1,295 lines: four M5 files byte-identical, one
   identical except its import line, three reduced, one new) compile against the M2 baseline with the pinned Lean
   4.34.1. No existing module, definition or theorem statement was changed. Repository verifier: PASS. Focused
   nanoda audit: 3,766 declarations checked, no errors.
2. **Imported, unconditional.** The bridge `fast_parity` (the M5 word walker on `llrr` is the library's blank
   parity walker, step for step); the footprint clock `V8(2*T_i + k) = V4(T_i + min(k, L_i))` for `0 ≤ k ≤ 2*L_i`,
   with first arrivals and the footprint sandwich; the exact return balance `T i = 2*oddTime i + bits D i` with at
   most two edge bits per carrier cell; `local_hit_clock`; and for every `n`
   `Z n + n ≤ H4 (n+1) ≤ 2*Z n + 2*n` and `2*Z n + n ≤ H8 (n+1) ≤ 4*Z n + 4*n`. The quadratic time-versus-area
   bound is imported as a CONDITIONAL theorem; its premise `∀ n, 4*Z n ≤ n*n` is open.
3. **Weakest missing dynamical statement.** (EV): there are `C` and `q` such that any two returns of the blank
   LLRR history with the same stored visited set of `m` cells are at most `C·m^q` steps apart — a polynomial
   strengthening of the M2 library's exponential `equal_visited_returns_duration_lt`, equivalent on paper to a
   power-law lower bound on the footprint. No next theorem with dynamical content weaker than the conclusion was
   found. The joint-dyadic route reaches cofinal common cuts only under an open premise, needs a second open
   premise (the room) to go beyond them, and even then ends on the tour-index axis. Recommended next theorem: the
   formal "plateau reduction", which has no new dynamical content (section 3.5).
4. **Determination on R.** Nothing here decides it, in either direction. The M5 collision is a collision in a
   smaller observation type; on paper (from the M5's frozen-rotor lemma and its report's statement that the two
   tours differ) its two tours have different rotor fields; it says nothing about `BlankReturnDataEq`. A bridge
   of objects, on paper: every `BlankReturnDataEq` pair lies inside one zero gap of the growth clock.
   Determination asks whether the permitted data are injective along such a run, growth whether the run is
   polynomially short; neither implies the other (section 4).
5. **Verification and limits** (section 5). The nanoda audit was run by the orchestrating session, not by an
   independent party; two compiler-generated helpers are outside it; the M5 build was compared with the M2 build as
   data, not re-checked; every paper inference of sections 3 and 4 is unchecked by Lean.

"""
# --- the audit text: scripted edits
a = audit
a = once(a, "It condenses the frozen pass-1 audit `A/paper_audit_blind.md` (sha256 d031870b…), which keeps the full 62-row classification and the longer arguments, and adds the results of the reconciliation with the coordinator's sealed notes.",
         "It condenses the frozen pass-1 audit, `paper_audit/paper_audit_pass1_blind.md` in the evidence directory (sha256 d031870b…), which keeps the full 62-row classification and the longer arguments, and adds the results of the reconciliation with the sealed notes of the orchestrating session (called the coordinator below; its notes and the reconciliation note are in `paper_audit/` too).")
a = once(a, "It needs only integrated statements and M2 library statements; the forms (PE) and (ML), which need M5-only lemmas, can stay outside it.",
         "It needs only integrated statements and M2 library statements — among them `seen_at_return`, `zero_gap_flat`, `distinct`, `mem_sites`, `hit_spec`, `bracket`, `physical_offset`, `confined_prefix` and `sharp_zero_area` of the integrated modules, and `equal_visited_returns_duration_lt`, `equal_visited_returns_index_pos`, `atOrigin_W_returnTime`, `returnTime_succ` and `returnTime_lt` of the library; the forms (PE) and (ML), which need M5-only lemmas, can stay outside it.")
a = once(a, "*The mismatch, beside the bridge.* (1) Different targets:",
         "*A note on the integrated clock itself* (orchestrating session's addition). The crossing clock imported in this milestone is defined through the walker state's crossing counters at returns, `(W Parity.blank (T i)).counters p % 2` [M2:TurmiteLean/Highways/EdgeClock.lean:14]: historical information that the walker state carries. It is used inside theorems about times and areas only; nothing in this milestone adds it, an index, a starting field or a past trajectory to the M6 access model as an oracle.\n\n*The mismatch, beside the bridge.* (1) Different targets:")
a = once(a, "### Not checked\n", "### Not checked (sections 3 and 4)\n")
# B1 correction: say where a reader finds the commission lines that the [CM:...] tags name
a = once(a, "`[CM:commission_gci.txt:n]` the commission;", "`[CM:commission_gci.txt:n]` the commission (its line n is line n+6 of `docs/m2_growth_clock_integration_instruction_verbatim.md`);")
# B1 correction (first round): the note below first named an "M6/M7 interface"; no M7 document was used
a = once(a, "- The search behind 3.3 covers the 249 fetched `.lean` files only; the M6 access model is partly paper deduction (Lemma A).",
         "- The search behind 3.3 covers the 249 fetched `.lean` files only; the M6 access model is partly paper deduction (Lemma A).\n- The M6 permitted data are taken from the M2's formal statements (`DeterminedByData`, `BlankReturnDataEq`, `stageRecord`) and from the M2 report on current-data determination; no M7 document was used, and the M6 and M7 documents in the protected trees were not read (orchestrating session's note).")
out = head + summary + s12 + a.rstrip('\n') + '\n\n' + s5
open(sys.argv[1], 'w', encoding='utf-8').write(out)
L = out.split('\n')
print('written', sys.argv[1])
print('lines %d | bytes %d | words %d | sha256 %s' % (out.count('\n'), len(out.encode()), len(out.split()), hashlib.sha256(out.encode()).hexdigest()))
print('headings:')
for i, l in enumerate(L, 1):
    if l.startswith('#'): print('  %4d %s' % (i, l[:100]))
print('tabs %d | trailing-space lines %d | "A/" scratch paths left: %d | "SP/" left: %d | "@@" %d' % (out.count('\t'), sum(1 for l in L if l != l.rstrip()), out.count('`A/'), out.count('SP/'), out.count('@@')))
