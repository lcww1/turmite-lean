# Go-ahead — M2 plateau end strip, Phase 2 (the append, then the three Lean modules)

Phase 1 is accepted. `OPEN/brief_pes.md` stays in force in full (paths, rules 1–16, D1–D3, Phase 2 steps 1–6,
Hand-back 2); this note adds to it and, where it differs, replaces it. `IN2` = `SP/pes_inputs_phase2` (read-only):
this note; `append_section_v3.md`; `edits_append_1.txt`; `sealed_note_pes.md`.

## My review of Phase 1
- My script audit of your Phase 1 (submitted tool inputs only; I do not read your transcript): 51 tool calls
  (20 Bash, 20 Read, 10 Write, the hand-back); no message with two calls; every Bash command with the leading `cd`
  and no other; no lean or lake; no git write; no Write outside `A`; no closed module read; nothing under the
  protected locations. It agrees with your hand-back.
- My own citation check of your `A/append_section_v2.md` (sha256 `b077daad…28e1`): 46 tagged quotations, none failing.
  My own search of the unchanged report and of the 63 evidence files finds the places you list and no other.
- THE PINNED TEXT is `IN2/append_section_v3.md`: your v2 with FOUR edits of mine (`IN2/edits_append_1.txt`, as
  old/new blocks): 22 lines, 15,683 bytes, sha256
  `c53019123b710204e9f75ce01e0ef3374e2f4e7d69ee1abbf5ffc667a554b7ed`; it begins and ends with a line feed; my check:
  47 tagged quotations, none failing. The edits: (1) the header's last sentence now says "reviewed and edited" and
  that the draft and my edits are kept in the milestone's evidence (your point 6); (2) "unvisited in laps i and
  i + 1" became "not passed in laps i and i + 1 (vc_i c = vc_{i+1} c = 0; A.4 (c))", because the witness lies in the
  visited set V_i; (3) one sentence added on Summary item 4's "no exponential or polynomial duration bound
  separates two returns" (your point 8: my decision is to give its reading and leave it unchanged; line 148's "no
  handle in the data" stays as you wrote it); (4) one sentence added on the review folder's two other files (your
  point 5: confirmed — I read `RESULT.json` and nothing else there; I listed the two other files by name and size).
- Your points 7 and 9: the heading's date stands only if the append runs on 26 November GMT — see step 1; the
  neutral record of the earlier fourth reading's judgement stays as you wrote it.
- `IN2/sealed_note_pes.md` is my own note, written before the brief and not shown to you until now. Its sections
  1–4 are my expectations for the two corrections; section 5 gives the proof routes I expect for D2.

## Step 0 — your check of my edits and of my note (BEFORE anything is appended)
Compare `IN2/append_section_v3.md` with your v2 by a script (the differences must be exactly the four edits). Read
each of the four edited sentences against the report lines it cites and against the commission, and run your
quotation check on v3. Read my note's sections 1–4 against the pinned text. If you have ANY finding on the pinned
text — a statement that is false or unsupported, a count or "all/only/every" that is not checked, a quotation that
is not the source's own words, or a wording you judge inexact — STOP before appending: hand back with the first line
`STOPPED: findings on the pinned section` and the findings (line, text, why, proposed replacement), marked MATERIAL
or WORDING. Do not edit the pinned text yourself. If you have none, say so in Hand-back 2 and go on.

## Step 1 — the append (replaces step 1 of the brief only in its figures)
Take a `date -u` reading first, in a command of its own: the append must run on 2026-11-26 GMT (the heading's date).
If the reading is on 27 November, STOP and tell me. ONE script run that (i) checks the report's sha256 is
`8c759a394ef3e13fb75bc6c06b81de489d5cb76cf68f4dc006c1edc391f89906` (34,059 bytes), (ii) checks the pinned file's
sha256 above and appends exactly its 15,683 bytes, (iii) checks that the result has 49,742 bytes and that its first
34,059 bytes keep the sha256 above, and prints the new size, line count and sha256. That run is alone in its command.

## Steps 2–6 — as in the brief, with these notes
- `Shadow.lean` imports no Highways module, so it opens `TurmiteLean.Parity` only (your note is right); the two
  definitions and S1–S10 use Parity names only. Inside `namespace TurmiteLean.Highways.PlateauSeparation` write
  `Parity.blank`, as `targets_fixed.lean` does (check for yourself in `TurmiteLean/Highways/WordWalker.lean`, which
  you may read, why the bare name does not resolve to the symbol field there).
- `discovery_tour_even` lives in `TurmiteLean.Highways.Footprint`: write `Footprint.discovery_tour_even` or open
  that namespace in `EndStrip.lean`; either is fine, say which.
- Pinned Lean 4.34.1 with the core library only: there is no `by_contra`, `set`, `push_neg`, `linarith`, `ring` or
  `norm_num`; use `Classical.byContradiction`, `omega`, `simp only […]`, `rcases`/`obtain`, `funext`,
  `Bool.eq_iff_iff`, `show`/`change`. `omega` understands `%` by a numeral and truncated subtraction. Read how
  `Geometry.lean` writes its proofs and follow that style.
- The proofs of S8 and S10 go by case analysis on the bounded offset k (0, 1, 2, 3 and 0, …, 4) at the VARIABLE
  indices i and j, each step through `lapIter_succ'` / `visitedIter_succ'`, `lapSymbols_toggleOn`,
  `visitCount_toggleOn` and the definition of `lapVisited`. Nothing is unfolded at a numeral index.
- N5 is classical (by contradiction, with an induction that a sequence without strict increase from m₀ on is
  constant from m₀ on); N1 uses `rank_rises` and `0 ≤ H4 1` only.
- If a fixed statement turns out false or not provable as written: rule 16 — STOP, say precisely why.
- After a compaction notice from the harness: log it, re-read the brief's rules and this note before your next
  command.
- ONE tool call per message, the leading `cd` and no other, `nice -n 19` on every lean/lake run, one build at a
  time: every message, to the end.
