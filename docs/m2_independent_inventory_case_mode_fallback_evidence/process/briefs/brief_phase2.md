# Brief — M2: independent kernel inventory and the case-mode fallback: Phase 2 (second versions; EVERY control again; nothing placed)

Phase 1 is accepted. This brief continues the first one: its paths, rules and the commission stay in force, with the
changes below. Nothing here authorises a staging, a commit, a push, a tag or any network use. Git stays READ-ONLY.
THE REPOSITORY IS NOT CHANGED IN THIS PHASE EITHER (rule 11 stands as written): the placement and THE ONE production
run come in Phase 3, after I have read your second versions — the commission wants one run "on the final production
sources", so the sources must be final before anything is placed.

## What my review of Phase 1 found
1. My script audits (from a copy of your record made at 16:23:37 GMT on 2026-11-29): 378 tool calls (72 Bash, 39
   Edit, 246 Read, 20 Write, the hand-back); two messages with more than one tool call (14:35:59, three Reads;
   15:26:06, two Edits: your B-2 and B-1); no error-flagged result; no Bash command of yours between any of the five
   background launches and its notice (by the record's stamps: 15:10:14 to 15:12:09, 15:18:01 to 15:20:39, 15:23:08
   to 15:25:43, 15:27:52 to 15:49:31, 15:50:44 to 15:57:29); no git write; no second `cd`; no Write or Edit outside
   `A`; nothing created in the repository; one compaction record (16:04:11). My state check at 16:24:42 GMT is
   identical to the one at the launch apart from its time line (HEAD, branch, 18 status entries, nothing staged,
   7,682 / 7,001 / 1,514 hashes all OK).
2. I read `spec_check.txt`, its addendum, the diff and the driver in full. My own `diff -u` of your verifier against
   the parent is byte-identical to `A/verifier_diff_v1.txt` (6 hunks, 63 lines added, 32 removed); lines 366-607 of
   v1 and 335-576 of the parent have the same sha256 (`333518800bfe…beb8`); `sh -n` passes; the driver holds no byte
   outside ASCII and none of the scan's words.
3. My own reader of the stream and my own extraction of the parent's final block (run with the repository as working
   directory; the block only reads) on your labelled copies M1, M2, M3, M4, M7, E10, E11 and the faulty producer's
   pair: each is internally consistent and differs from the genuine pair as its label says (M1: exactly one byte of
   the stream, the transcript identical; M2: one record less in both files), and the parent's block accepts every
   one of them (exit 0). M5a, M5b, M5c: the same SET of identities as the genuine fixture pair, the same transcript,
   two positions exchanged. (`IN2/session_checks/my_mutants_check_output_v1.txt`.)
4. My own fault sample of the guard, with my own `python3` shim, on my own two images (80 runs: ten scenarios, parent
   and v1, the upper-case spelling and an unrelated sibling, both modes): no mismatch with my own derivation, and it
   agrees with your table for S0 to S7 (`IN2/session_checks/my_fault_spot_output_v1_CS.txt`, `..._CI.txt`).
5. I read `Lean/Util/CollectAxioms.lean` of the pinned toolchain myself: your R-10 is right (for an imported
   constant `collectAxioms` returns the pre-computed list stored in the built module where one is stored).
6. Your findings. R-2, R-4, R-5, R-7 and the implementation choices in `departures.txt`: accepted as implemented.
   R-1 and R-10 go into the report's limits AND into two comments (changes V1 and D2 below). R-3, R-6, R-8, R-9,
   R-11: noted. F-1 stays UNREPAIRED (it lies outside section 4 of the commission) and goes into the report's limits
   with its concrete consequences (among them: with a failing lookup of the destination itself, an unrelated
   destination is accepted by both versions, your S6-unrelated). F-2 to F-7: limits or observations for the report.
   Your nit on "either": change D1.
7. ONE FLAW OF MINE, found by my own sample (scenario N7: the native query left in place, EIO on the lookup of the
   reserved name, the upper-case spelling as destination): F3 as I specified it refuses with the sentence "the case
   mode of docs/ could not be established". On the case-sensitive image the mode IS established there; the refusal
   (intended: a failed lookup of the pair refuses a fold-equal spelling) states a reason that is not the reason.
   Change G1 gives that case a refusal reason of its own. And my labels F1, F2, F3 stand in the comments beside the
   guard's own `F` ("docs/F ... (F3)"): change G2 renames them.
8. My own failures so far: `IN2/my_failures.txt`.

## New paths
- `IN2` = `SP/iif_inputs_phase2` (read-only): this brief; `my_failures.txt`; `session_checks/` (my outputs of points
  3 and 4, and the two scripts that made them, for your information: do not run them, do not build on them).
- Your Phase 1 results in `A` stay as they are: no file of Phase 1 is overwritten or edited; this phase writes new
  files (suffix `_v2` / `_r2`) and new folders (`A/w3` for the isolated copy of this phase; `A/guard_cs_r2`,
  `A/guard_ci_r2` with NEW images created, attached and detached by your script).

## The changes that make the second versions (exactly these five; nothing else in either file changes)
G1 (verifier, the loop over the reserved names — CODE). A failed lookup of docs/F or of docs/N keeps v1's OUTCOME
   (the destination is refused exactly when F agrees with N after canonical decomposition and case folding;
   otherwise the loop goes on) but gets its OWN reason. The unknown-mode refusal keeps its sentence BYTE FOR BYTE (the
   commission: "A fold-equivalent absent reservation must be refused with the unknown-mode reason"). The form I
   intend (use it unless you find it wrong; say so if you change it):
   ```python
       there = entry(other)
       reason = None
       if here[0] == 'failed' or there[0] == 'failed':
           culprit, code = (first, here[1]) if here[0] == 'failed' else (other, there[1])
           reason = (f'the lookup of docs/{culprit} failed ({errno.errorcode.get(code, code)}), so the file system did '
                     'not say whether the two name the same entry')
           same = (unicodedata.normalize('NFD', first).casefold() == unicodedata.normalize('NFD', other).casefold())
       elif here[0] == 'found' or there[0] == 'found':
           same = here == there
       else:
           mode = docs_case_mode() if mode is None else mode
           if mode == 'unknown':
               reason = 'the case mode of docs/ could not be established'
           same = mode != 'sensitive' and (...the same comparison...)
       if same and reason:
           refuse(f'{dest!r} resolves to {resolved}, at or beneath docs/{first}, which may name the same entry of docs/ as '
                  f'the reserved archive name {name} (name equivalence in docs/: {reason}, and the two spellings agree '
                  'after case folding); these archives are preserved byte-for-byte')
       if same:
           refuse(...the name-equivalence refusal, unchanged...)
   ```
   So three refusal classes exist after the "historical archive" one: KNOWN (the name-equivalence text, unchanged),
   UNKNOWN (contains "the case mode of docs/ could not be established", unchanged byte for byte) and LOOKUP (contains
   "the lookup of docs/<entry> failed (<errno name>)"). `entry()` and `docs_case_mode()` stay exactly as in v1.
G2 (verifier, the two comment passages that v1 restated — COMMENTS ONLY). (a) The labels: "(F1)" becomes "(L1)",
   "(F3)" becomes "(L2)", and "F2" disappears ("fallback (F2):" becomes "fallback:", "(E2, F2)" becomes "(E2)").
   (b) The sentence on a failed lookup of the pair, in both passages, says what G1 does: either lookup failed — the
   file system gave no answer for the pair, and F is refused exactly when it agrees with N after canonical
   decomposition and case folding, the refusal naming the lookup that failed and its error (it does not say that the
   case mode is unknown). (c) E3's clause "unknown, or a failed lookup of the pair: that same comparison decides ...
   and the refusal says that the case mode of docs/ could not be established" (header) and "Unknown, or a failed
   lookup of the pair: the same comparison protects ..." (code comment) go back to the unknown mode alone, since (b)
   now covers the failed lookup. Keep every other sentence of v1's two passages. No line longer than 120 characters.
V1 (verifier, the usage paragraph on V7 — COMMENT). After "It writes nothing." add: "It is independent in its
   inputs, not in its implementation: it runs on the same toolchain and the same built modules as the audit script
   and calls the same library functions (Name.toString, Name.lt and collectAxioms, which for an imported constant
   returns the list that Lean stored in the built module where one is stored)."
D1 (driver — one message text). The transcript's status sentence loses the word "either" in every use: "The
   delivered transcript is not the one this environment requires: its first difference is at byte offset N." (v1's
   "not the required one either" presumes a stream that was read and differed; your nit.)
D2 (driver — COMMENT, lines 4-7 of v1). After "..., in its own process." add one sentence with V1's content,
   worded so that the scan still finds none of its words (the name `collectAxioms` passes; the bare word does not).

## Steps (rules as before; ONE tool call per message — count before you send; you breached it twice in Phase 1)
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (the same 18 lines); nothing staged;
   `shasum -a 256` of your two v1 files (`2bb8d622…8a16`, `6b9c1260…11e7`) and of this brief (the value is in the
   message that sent you here; if it differs, STOP).
1. Read G1 to D2 against the commission's section 4 and section 2 BEFORE you implement: write
   `A/spec_check_v2.txt` (a finding UNSOUND as rule 16 defines it: STOP; otherwise go on and report). In particular:
   is there a reachable case in which G1's LOOKUP reason is itself untrue, or in which the unknown-mode sentence
   changes by a byte?
2. THE SECOND VERSIONS, by a script (`A/make_repaired_v2.py`; each replacement exact and occurring once, applied to
   your v1 files): `A/verify_parity_repaired_v2.sh` and `A/KernelReference_v2.lean`. With them: the diffs v1 → v2
   (`A/verifier_diff_v1_to_v2.txt`, `A/driver_diff_v1_to_v2.txt`) and parent → v2 (`A/verifier_diff_v2.txt`; the
   driver against `/dev/null` as before); the checks of Phase 1 again (`sh -n`; both here-documents compile and are
   ASCII; the final block byte-identical to the parent's lines 335-576; the driver ASCII, LF only, none of the
   scan's words, the same two imports); and two new checks by script: outside the loop of G1, the v1 → v2 diff of the
   verifier touches comment lines only; the parent's unknown-mode refusal f-string and v2's produce the same bytes for
   the same `dest`, `resolved`, `first` and `name`. Lines, bytes, sha256. FREEZE them and say when.
3. EVERY CONTROL OF PHASE 1 AGAIN ON v2 (`A/iif_audit_r2.py`, `A/iif_guard_r2.py` and the summary scripts as `_r2`
   copies; one process at a time; rule 9 for every run over about two minutes). If an expectation is not met: STOP
   and hand back; do not adjust an expectation after a run without saying so (your F-4 was handled correctly).
   Corrections to the scripts themselves: the docstring (it said "E1-E13" and omitted `faultystage`); the log line
   "the producer is the parent's (unchanged)", which must say what the state holds (in the X-producer states the
   producer is the labelled faulty one); R-all's expectation of the stage's printed lines (the three lines, each
   exactly once, with 112, 8 and 112).
   For R (all in `A/w3`): build, prodstage, stageall; the mutants of Phase 1 (M1 to M7, E1 to E15, X-axiom-d) with
   the parent's and the repaired final block as before; faultystage; the evidence suite (the 42 labelled copies);
   the full runs R-all, X-forbidden, X-axiom, X-missing, X-producer on v2 and the PARENT entry point on X-producer.
   NEW for R:
   - E16: the stream variable not set AND the transcript changed (D1's sentence, where no stream was read).
   - X-producer-b, a second labelled faulty producer, for the commission's FIRST bullet at the entry point: its
     stream carries M1's change (one byte of the identity of `F1_witness._proof_1_1`, a well-formed identity that no
     constant has; the count, the dependencies and every text genuine; the transcript therefore the genuine one). At
     stage level (DIRECT): the pair is internally consistent, the parent's final block accepts it, the driver rejects
     it naming record 2 and the declaration identity. At the ENTRY POINT: the repaired verifier ends non-zero at V7
     without `verify_parity: PASS`; the PARENT entry point on the same state prints `verify_parity: PASS`.
   That makes eight full runs; chain them in ONE background command, as in Phase 1.
   For F (new images, both modes): every group of Phase 1 again, parent against v2; F-faults S0 to S7 again; NEW
   scenarios N6 and N7, SIMULATED, with the native query LEFT IN PLACE (the shim injects only the lstat fault): N6 =
   EIO on docs/F itself, N7 = EIO on the reserved docs/N; for the upper-case spelling, the unrelated sibling and the
   exact reserved spelling. The summary names the refusal CLASS of every refused case (archive / KNOWN / UNKNOWN /
   LOOKUP) and quotes in full, once per mode, the refusal's last lines for S1, S6, S7, N6 and N7 on v2. My own
   derivation for the upper-case spelling, parent → v2 (check it; if you derive otherwise, say so before the runs):
   S1, S2: A → UNKNOWN (both modes). S3, S5: UNKNOWN → UNKNOWN. S4: CS KNOWN → UNKNOWN, CI A → UNKNOWN.
   S6, S7, N6, N7: CS A → LOOKUP, CI KNOWN → LOOKUP. S0: CS A → A, CI KNOWN → KNOWN. S3b: CS A → UNKNOWN, CI KNOWN →
   UNKNOWN. The unrelated sibling: accepted everywhere by both. The exact spelling: archive everywhere.
   `A/guard_summary_r2.txt`, and a comparison of r2 with Phase 1 (`A/compare_r1_r2.txt`): every case whose outcome,
   class or standard error differs between v1 and v2 — I expect exactly S6-upper and S7-upper per mode (the reason
   text) and the new cases.
4. State check as in step 6 of Phase 1 (status; nothing staged; `shasum -a 256 -c` of `B/tracked.sha256`; no process
   of yours left; both new images detached; nothing mounted under `A`).

## Hand-back 2 (concise: I re-check everything myself; do not repeat what is unchanged from Phase 1 — say that it is)
First line `PHASE 2 COMPLETE: second versions in scratch; every control met; nothing placed` or `STOPPED: ...`. Then:
the v2 files (sha256, lines, bytes; diff counts v1 → v2 and parent → v2; the checks of step 2, each with its result;
the freeze time); `spec_check_v2.txt` in three lines; the controls for R (per batch: expectations met / not met;
the new E16 line and both X-producer-b results with their first V7 line; the eight full runs with exit status,
duration and last line; anything that differs from Phase 1 beyond the new cases); the controls for F (runs and
expectations met / not met per mode; the F-faults table with the class per cell; the five quoted refusals; what
`compare_r1_r2.txt` lists); every failure, rerun, breach and harness display with its clock reading — count your
messages with more than one tool call, your commands with a relative repository path, your commands with a second
`cd` and your Bash commands between each background launch and its notice before you write "none"; what you did
not do or did not verify.
