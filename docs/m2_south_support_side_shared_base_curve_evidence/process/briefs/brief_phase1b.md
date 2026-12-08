# Brief — M2: the south support side and a shared base curve — Phase 1b (one docstring correction in module A)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/ssc_inputs_open/brief_ssc.md`) stays in force: its paths (`REPO`, `SP`, `A`, `OPEN`, `B`) and its rules 1 to 16
apply to every tool call of this phase. This brief is `P1B/brief_ssc_phase1b.md`, where `P1B` =
`SP/ssc_inputs_p1b` (read-only). The commission (`OPEN/commission_ssc.txt`) wins over every brief; tell me where they
differ. Nothing here authorises a push, a tag, an amend, a change of an existing tracked file, a file under `docs/` or
`scripts/`, staging, a commit, a run of a verifier script, or any network use. ONE tool call per message, as before.

## 1. What stands
- **Phase 1 is received.** Both statements are the fixed ones. My own check, run at 23:45:46 to 23:45:50 GMT while no
  process of yours ran: my separately written conformance file (which you have not seen) elaborates against your two
  modules with exit status 0, no error output and 182 lines of standard output; the four printed types (each theorem
  plainly and with proof terms printed) equal my printed targets; both theorems depend on `propext`,
  `Classical.choice` and `Quot.sound` and on nothing else. My nine examples are: A for a prescribed cell; B for the
  same prescribed cell; the binding example (the cell of `topRight_cell_ne_first_contact` obtained once, with its
  top-right conjunction, its one departure, its difference from every first-contact cell, the label 1 at its south
  side by A and the sharing contact of B); A at that witness without the gap equality; A and B each with an unused
  `BlankReturnDataEq (u + 2) (v + 2)`; B at ρ = 4; and two scope examples from existing theorems only (the gap
  equality forces an even ρ; at ρ = 4 the +2 slide fails).
- I read both modules in full. I have no objection to a proof, to a statement of a helper, or to the way the closing
  move and the component agreement are carried out. Your three "minor points" are accepted as you describe them.
- My script audit of your record from my send stamp counts 105 tool calls (Bash 46, Edit 1, Read 48, Write 9 and your
  hand-back call), no message with more than one tool call, no error-flagged result, no command without the leading
  `cd` or with a second one, 15 commands with `lake` or `lean` as a command word, no git mutation, no network
  command, no `rm`, no Read of a closed module or under my folders; Write and Edit outside `A`: the two module files,
  each written once. My script flags three commands as naming a repository path in relative form (my audit dates them
  23:33:26, 23:34:32 and 23:36:44) and none as writing to one; I looked at the three: the first holds the grep
  PATTERN that rule 4 prescribes, the other two are the log lines that quote git's status line of the new directory.
  That agrees with your own count of two. No compaction mark in your record.
- State by my check at 23:40:05 GMT: 19 status entries (the author's 17, the record, the new directory), nothing
  staged, all 9,982 tracked and 9,261 archive files of the baseline lists unchanged, the author-owned untracked list
  unchanged by count and digest.
- The two modules as you handed them back (I keep read-only copies of these bytes):
  `SouthSide.lean` 377 lines, 25,457 bytes, sha256
  `fefbe1b4d0660e44fb1257d889e93a4126951f3ebe981e9d67e1804afa845faf`; `SharedBaseCurve.lean` 257 lines, 17,838
  bytes, sha256 `f8cfb56fc9375919c5c6d44d624fe1e7015860f03d6ad7f0a9999e9f09f56d22`.

## 2. The one finding (F1) — a docstring attribution in `SouthSide.lean`
I checked, by script over the 333 files of `OPEN/lean_files_no_replay.txt`, every name of the two paragraphs
"**Inherited, not reproved.**" against the file that declares it: 51 names in module A's paragraph, 46 in module
B's. One attribution is wrong:

- `SouthSide.lean`, line 66, lists `initial` in the group that ends "(`Returns`)" (lines 66 to 68). My search finds
  `def initial (σ : SymbolField) (V : Cell → Bool) (t : Counters) : WalkerState :=` at
  `TurmiteLean/Parity/Walker.lean:71`, and no declaration of that name in `TurmiteLean/Parity/Returns.lean` (that
  file USES it, e.g. in its line 55, the definition of `W`). The paragraph already has a group for that module:
  "`exitSide` (`Walker`)" (line 69).

Everything else of the two paragraphs agrees with the declaring files. (Three names my pattern did not find as
declarations are in order: `arc_constant` is a field of the structure `AdmissibleChange`, as your text says;
`cross_involutive` stands in `TurmiteLean/Lattice.lean` line 23 behind an attribute on the same line;
`topRight_cell_south_support_side` is in your new module, which my list does not contain.) Module B's paragraph does
not name `initial`.

This is a wrong statement in a source file that the report will cite, so it is corrected now, before my independent
check fixes the final bytes. It changes no declaration and no proof.

## 3. The task
Check F1 yourself first (step 1). If you find that I am wrong, do NOT edit: hand back `STOPPED: F1 disputed` with
your evidence. Otherwise correct the paragraph and rebuild.

**The permitted change, all of it.** In `SouthSide.lean`, in the ONE paragraph "**Inherited, not reproved.**"
(lines 62 to 74 now): the name `initial` leaves the group "(`Returns`)" and joins the group "(`Walker`)", which then
reads "`exitSide` and `initial` (`Walker`)". No other word of the paragraph changes, no other line of the file
changes, the order of the groups stays. Re-wrap the paragraph's lines as needed: no line of the file may be longer
than 119 characters (code points), which is the longest line of the file now. Rule 11 allows the Edit (your own new,
uncommitted file); make it as ONE Edit call whose old text is the affected lines. `SharedBaseCurve.lean` is not
edited.

### Steps
0. Preflight, read-only: `date -u`; HEAD (`1084a422924579ab3e9b03bb0c242cd0d50d0721`), branch; the status per rule 4
   (19 lines; nothing staged); `shasum -a 256` of the two modules (the digests of section 1; if one differs: STOP).
   Log the clock.
1. Your own check of F1: ONE `/usr/bin/grep -n` over
   `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Walker.lean` and, in a second command, ONE over
   `/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Returns.lean`, for the word `initial`.
2. Keep the old bytes: `cp -p` of the present `SouthSide.lean` to `A/SouthSide_v1.lean` (written out; scratch).
3. The ONE Edit.
4. Show the change: `diff -u` of `A/SouthSide_v1.lean` against the module (absolute paths; exit status 1 is
   expected), kept in `A/diff_SouthSide_v1_v2.txt` and displayed; then lines, bytes, sha256 and the longest line
   (in code points) of the module.
5. Rebuild, one process at a time, each `nice -n 19`, outputs kept under NEW names in `A`:
   `lake build TurmiteLean.Highways.PlateauSouthSupportSide.SouthSide` (`A/build_SouthSide_2.txt`); then
   `lake build TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve` (`A/build_SharedBaseCurve_2.txt`; B
   imports A, so it is rebuilt); then `lake env lean` on each of the two final module files
   (`A/lean_SouthSide_2.txt`, `A/lean_SharedBaseCurve_2.txt`); then the repository build `lake build`
   (`A/build_repository_2.txt`; BACKGROUND option if it may exceed two minutes, rule 9). Record every warning
   verbatim.
6. Re-run, unchanged: your conformance file (`A/conform_out_2.txt`), your inventory (`A/inventory_out_2.txt`) and
   your scan (`A/scan_2.txt`). Compare each new output with the first one by `cmp` and report the three results. I
   expect the conformance and inventory outputs to be byte-identical to the first ones; if one differs, do not
   adjust anything: report the difference.
7. State check, read-only, as step 8 of Phase 1 (19 status lines; `diff --stat` empty; nothing staged; the 9,982
   lines of `B/tracked.sha256` all `: OK`); `shasum -a 256` of the two modules.

### STOP conditions of this phase (first line `STOPPED: ...`)
Rule 12 (a harness refusal: stop at once, no retry in any form). A module's digest differs in step 0. F1 disputed.
A build, the conformance file or the inventory fails after the Edit. Anything would require a change beyond the
permitted one.

## 4. What follows (do NOT start it)
After your hand-back I run my independent check (the pinned exporter and nanoda on a fresh serial build of an
isolated snapshot of the final bytes, with controls); while it runs you run nothing. From then on the two modules
are FROZEN. Phase 2 is the focused driver; its brief comes after my check.

## Hand-back 1b (your final message; concise, by item)
First line `PHASE 1b COMPLETE: one docstring paragraph corrected; both modules rebuilt; nothing staged` or
`STOPPED: ...`. Then: your check of F1 (the grep lines); the diff verbatim; each module (lines, bytes, sha256,
longest line); the builds (commands, times, last lines, every warning); the three `cmp` results; the state check;
every failure, rerun, breach and harness display with its clock reading — count your messages with more than one
tool call, your commands with a relative repository path and your commands with a second `cd` before you write a
number; whether your context was compacted; what you did NOT do.
