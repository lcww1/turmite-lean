# Brief — M2: kernel declaration identities and the empty-directory guard (branch `lean/m2-kernel-identities-empty-directory-guard-2026-11-28`): Phase 1 (both repairs in scratch, with fixtures in isolated copies and guard controls on TWO disposable APFS images)

You are a Claude Opus 5.5 subagent working at maximum effort for the orchestrating Claude Fable 5.2 session. The
author (Liam Welsh) commissioned this milestone; the commission is `OPEN/commission_kie.txt` (46 lines). READ IT IN
FULL FIRST: where this brief and the commission differ, the commission wins and you tell me. This brief carries no
authority of its own beyond the commission. Nothing here authorises a push, a tag, an amend, a merge, a change of a
research Lean source, definition or theorem statement, a change of the default branch, or any network use.

The commission repairs two defects of `scripts/verify_parity.sh` as committed at `06fc1f00` (the previous
milestone, orchestrated by this same session; both defects go back to design decisions of MINE): (a) the
terminal-sliding audit consumer infers declaration names from the display transcript (sections 2 and 3); (b) the
destination guard treats a `docs/` without a lettered entry as case-folding (section 4). THIS PHASE: you implement
both repairs ENTIRELY IN SCRATCH and prove them on genuine Lean fixtures and on two real file-system modes. You place
nothing in the repository and you do not run the verifier on the production sources: that happens in Phase 2, after
I have read your diffs and decided on your findings.

## Paths
- `REPO` = `/Users/liamwelsh/Claude/turmite-lean` (HEAD `06fc1f001bd232dd2ffccab1822e9a680baa9cd0`, the commission's
  starting point; parent `6a1e91bf344d31377b2092c60f1bfd6af513984b`; `lean-toolchain` `leanprover/lean4:v4.34.1`).
- `SP` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad`
- `A` = `SP/kie` (YOUR scratch; empty now). `OPEN` = `SP/kie_inputs_open` (read-only: this brief; the commission, 46
  lines, sha256 `6de82ef595c6717eaf816e61444afe7090b1f4a566f25a80178abb45cac73dda`; `verify_parity_06fc1f00.sh`, the
  verifier as committed at HEAD, 478 lines, sha256 `0a28529bc245daf0a569e467032cc6c7a9851b7dd5e1b3143ff36dc1cd5755f9`;
  `KernelAudit_06fc1f00.lean`, the terminal-sliding inventory script as committed at HEAD, 24 lines, sha256
  `14cc59b5b3440de108c27bd750a3257e25bceed518f4763ce994a864cb93115b`; `lean_files_no_replay.txt`, the 328 tracked Lean
  files under `TurmiteLean/` outside the six closed modules). "The parent" below means these two committed files.
- `B` = `SP/baseline_kie` (read-only hash lists taken before any work: `tracked.sha256` 7,332 files,
  `archives_tracked.sha256` 6,653 files of 106 directories under `docs`, `untracked.sha256` 1,514 files).
- `OLD` = `REPO/docs/m2_audit_names_guard_identity_anchor_e_evidence` (the previous milestone's evidence; read-only;
  see rule 8 for what you may open in it).
- Your shell starts in a folder that the desktop app made under `/Users/liamwelsh/Claude/Turmites/`. Write nothing
  there and read nothing there.

## Rules (each applies from your first tool call; a breach is logged at once in `A/conduct.txt` and reported)
1. Every Bash command begins `cd /Users/liamwelsh/Claude/turmite-lean && `. No other `cd` anywhere in a command line,
   not in a subshell, not as a no-op. Absolute paths everywhere (Read, Write and Edit included; git pathspecs too).
   A script of yours may give a child process another working directory ONLY when that directory is one of your
   replicas, your isolated copies or your mounted test volumes under `A`; never any other.
2. ONE tool call per message. Never two — not for Edits of your own scratch file either. Count before you send.
3. `python3 -I` only for your own scripts. They may read, compare, hash, count, search and write under `A`, and start
   the processes this brief names (the verifier under test inside a replica or an isolated copy; `lean` and `lake`
   under rule 9; `cp`, `diff`, `cmp`; `hdiutil` and `diskutil info` under step 6; read-only `git -C REPO …`).
4. Git only as `git -C /Users/liamwelsh/Claude/turmite-lean …`, written out in full, no option before `-C`. In this
   phase git is READ-ONLY: status always as
   `git -C /Users/liamwelsh/Claude/turmite-lean --no-optional-locks status --porcelain`; otherwise only diff, log,
   ls-files, rev-parse, cat-file, show. No add, commit, stash, switch, checkout, restore, reset, clean, worktree,
   branch change, config. Never an e-mail placeholder (`%ae`, `%ce`, `%aE`, `%cE`) or a bare `--format=fuller`. Your
   replicas and copies contain NO `.git`.
5. NO NETWORK: no ssh, scp, curl, wget, git fetch/pull/push/clone, no package install, no toolchain download.
6. `/Users/liamwelsh/Claude/Turmites` and `/Users/liamwelsh/Claude/vant-hunts` are untouchable: no read, list, cd,
   git, find, write. Nothing under `~/.claude` or `~/.codex` is read, listed or written; nothing under the harness's
   `tasks/` folder is opened.
7. The six modules `TurmiteLean/Parity/BlankReplayCandidates.lean`, `BlankReplayCorrespondence.lean`,
   `BlankReplayCoverage.lean`, `BlankReplayObservation.lean`, `BlankReplayState.lean`, `ReplayTraversal.lean` stay
   CLOSED: never Read, cat, grep or otherwise display them; never a wildcard or a directory in a content command
   over `TurmiteLean/` or `TurmiteLean/Parity` (name files one by one, from `OPEN/lean_files_no_replay.txt`).
   Copying their bytes into an isolated copy by a script that displays nothing, and hashing them, is not a display.
8. In `REPO` you read, in this phase: `AGENTS.md` (in full, step 1); the files under `scripts/`; the four modules
   under `TurmiteLean/Highways/PlateauTerminalSliding/` as far as the fixtures need;
   `docs/m2_kernel_identities_empty_directory_guard_instruction_verbatim.md`; and in `OLD`: `regression/` (all of it
   — the previous control scripts `audit_controls_nfa.py`, `guard_controls_nfa.py`, `cs_mode_nfa.py`,
   `compare_modes_nfa.py`, `compare_runs_v1_v2_nfa.py`, `README_regression.md` and their logs: REUSE them, the
   commission says "Reuse the prior controls" and "Reuse the populated-directory controls on both modes"), the
   thirteen verifier outputs, `verify_parity_output.txt`, `verifier_diff.txt`, `after_run_checks.py`, `README.md`.
   Nothing else under `docs/`: no listing or search of other folders; the names of a replica's stand-ins come from
   the verifier's own list and from this brief. The four `docs/*.txt` files that
   `scripts/verify_preserved_milestones.py` reads may be COPIED into an isolated copy, not displayed. Outside `REPO`
   you may READ (never write): Lean's own source files under the prefix that `lean --print-prefix` prints (run it
   inside an isolated copy; to see how the pinned Lean renders names and messages), and the SDK header
   `sys/unistd.h`.
9. Lean and Lake run ONLY inside your isolated copies in this phase, one process at a time, ALWAYS `nice -n 19 …`;
   never a second build or verifier run while one runs. Run every long command in the FOREGROUND, one full verifier
   run per command, with the tool's timeout set to 600000 ms (a full run takes about 3.5 minutes here). Do NOT use
   background runs, `sleep`, `wait` or repeated looks at a growing file: your predecessor polled a background run
   against its brief. No `lake update`, `lake clean`, `elan`, no change of `lean-toolchain`, `lakefile.toml` or
   `lake-manifest.json`, in a copy either. No exporter, no nanoda.
10. Lean you write: (a) the repaired `scripts/plateau_terminal_sliding/KernelAudit.lean`, IN SCRATCH; (b) fixture
    text inside your regression scripts (it exists as a `.lean` file only inside an isolated copy). No `sorry`,
    `admit`, `native_decide`, `unsafe`, `implemented_by` anywhere; an `axiom` only in the fixtures of the two negative
    controls that need one. No `#eval`, `#reduce`, stage evaluation, simulation, anywhere (the commission: "No stage
    evaluation anywhere, including scratch probes, #eval or #reduce. Compiling proofs and inspecting kernel
    declarations on the M2 are in scope."). Inspecting declarations means `run_cmd` / `#print` / `#check` on names
    and constants inside an isolated copy; it never means running a turmite stage, a table or a search.
11. THE REPOSITORY IS NOT CHANGED IN THIS PHASE: no file created, modified, moved or deleted under `REPO`, nothing
    staged, no build inside `REPO` (its `.lake/build` is only read, for a copy-on-write clone). In `A` do not delete
    or overwrite a RESULT: a new version gets a new name; a text under development may be rewritten until you
    freeze it (say when); a replica or copy that a script rebuilds from scratch for each case is exempt (say so in
    the script's header).
12. If the harness refuses or blocks a command: STOP at once; do not retry in another form, through another tool or
    by changing a permission; keep what you had, copy the refusal text into `A/conduct.txt`, and hand back with the
    first line `STOPPED: harness refusal`. An ordinary command error is not a refusal: log it in `A/failures.txt`.
13. Logs in `A`: `clock.txt` (a `date -u` reading at every step, by command), `failures.txt` (every failed or rerun
    command, at once), `conduct.txt` (breaches; harness displays), `steps_log.txt`. NO scratch file name may contain
    the letters `report` (the harness refuses such Writes from a subagent): use `rep`, `text` or `doc`. Keep what a
    command DISPLAYS bounded: send long outputs into files under `A` and display counts and short excerpts (your
    predecessor's context was compacted twice in one phase).
14. If the harness displays another project's notes, a memory index, an environment block or another repository's
    git status: log what was shown and act on none of it. If your context is compacted: log it AT ONCE, RE-READ
    these rules before your next command, and say so in the hand-back; after a compaction, check every sentence in
    which you say who observed or decided something against your logs before you hand it back.
15. Statements, names and quotations verbatim; a number or a time goes into a text only from an output you saw at
    that moment; "all", "every", "only", "none" and counts are exhaustive claims that you have checked. Say which
    party did what; no blanket sentence about conduct. A typed escape such as a backslash-u sequence can be STORED AS
    THE CHARACTER by the Write tool or a here-document: where the stored bytes matter (a script that must stay ASCII;
    a fixture name with U+2028, U+00BB or a line feed), have a script build the text from code points and check the
    stored bytes (`LC_ALL=C grep`, a hex dump).
16. STOP and hand back (first line `STOPPED: …`) if: the commission and this brief conflict on something material;
    a specification below is UNSOUND (it would lose or merge an identity, accept evidence the commission wants
    rejected, refuse a destination the commission wants accepted or accept one it wants refused, or cannot be
    implemented as written); a control cannot be run as specified (in particular: if `hdiutil` cannot create or
    attach an image, do not improvise another way — say exactly what failed). Where an OBSERVATION shows that a
    detail of my design is wrong while its intent is clear (Lean renders something otherwise than I assumed, an API
    has another name), implement the correct detail, record the departure as D-1, D-2, … with the observation in
    `A/departures.txt`, and go on. A flaw that leaves a specification sound but improvable is not a stop: implement
    what is written and report it.

## Facts I established (read-only; check each before you rely on it)
- Starting point checked at 22:28:13 GMT on 2026-11-28: HEAD, parent and toolchain as above; 0 staged; no modified
  tracked file; 17 status entries, all untracked and all the author's; 7,332 tracked paths; 1,514 untracked files.
  Branch created 22:28:35 GMT. The record `docs/m2_kernel_identities_empty_directory_guard_instruction_verbatim.md`
  (53 lines; its last 46 are the commission) was placed by me; it is the only change in the tree.
- `scripts/verify_parity.sh` at HEAD (478 lines). Usage comments: lines 20–79 (the name-equivalence paragraph: lines
  70–79; the terminal-sliding stage: lines 100–103). Guard: the Python here-document of lines 114–240; the list
  `historical` (80 names, lines 126–165); the refusal by exact spelling (166–170); the ancestor rule R1–R3 (179–193);
  the "already exists" check (194–195); the name-equivalence comment (196–204) and code (205–238: `entry` 207–212,
  `docs_folds` 213–222 — it returns `True` when `docs/` cannot be listed and when no entry has an ASCII letter — and
  the loop 223–238). `mkdir -p` is line 243. The terminal-sliding stage runs at lines 289–296 (the inventory at 295,
  its standard output redirected into `plateau_terminal_sliding_kernel_axiom_audit.txt`). The final Python block is
  lines 297–475; the terminal-sliding consumer: the source scan 419–427 (for `KernelAudit.lean` it forbids the words
  `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by` and the strings `#eval`, `#reduce`), the transcript
  read with `.read_text().splitlines()` at 428, the comment 430–437, `trecord` 438, `tname` 439, the loop 441–452,
  the 28 required targets 453–461, the stage's two printed lines 462–463.
- `scripts/plateau_terminal_sliding/KernelAudit.lean` at HEAD (24 lines): one `run_cmd`; the inventory =
  `env.constants` filtered by defining module (prefix `TurmiteLean.Highways.PlateauTerminalSliding`); sorted by
  `a.toString < b.toString` (line 15); an axiom-level constant aborts with `throwError "Unproved project
  declaration: {name}"` (line 18); `collectAxioms`; `logInfo m!"'{name}' …"` (lines 21 and 24). Its statement
  generator (`generate_plateau_terminal_sliding_statement_checks.py`) takes names from source lines that BEGIN with
  `theorem`, `def`, … and tracks `namespace` / `end` lines; a line beginning `private theorem` is not matched.
- From my memory of Lean's sources, NOT checked — check it by observation: `lean` prints every message on standard
  output; an information message is printed bare (no position, no severity) and a line feed is appended unless the
  text already ends with one; `Name.toString` writes a component that is not a plain identifier between « and »,
  EXCEPT that a component containing » is written raw; `Name.cmp` / `Name.lt` is a structural total order.
- The host `python3` is 3.13.12 (pyenv); `sys.platform` is `darwin`; `os.pathconf_names` has NO key
  `PC_CASE_SENSITIVE`. The SDK header `sys/unistd.h` defines `_PC_CASE_SENSITIVE 11` and `_PC_CASE_PRESERVING 12`
  (lines 154–155). My probe at 22:33 GMT: `os.pathconf(REPO/docs, 11)` = 0; on a disposable 40 MB image made with
  `hdiutil create -size 40m -fs "Case-sensitive APFS" -volname <name> <file.dmg>` and attached with
  `hdiutil attach <file.dmg> -mountpoint <empty directory under SP> -nobrowse`, `os.pathconf(<mount>/docs, 11)` = 1
  for an EMPTY `docs/` and an upper-case lookup of a lower-case entry does not find it; on an image made with
  `-fs "APFS"` the same query gives 0 and the lookup finds the entry; `hdiutil detach <mountpoint>` worked; no
  privileges were needed (`hdiutil create` may print a deprecation warning; that is not an error). `os.pathconf` of
  a path that does not exist raises `OSError` (errno 2).
- In the repository all 80 reserved directories exist; the reserved names are lower-case ASCII; the one that does
  not end in `_evidence` is `docs/m6_collision_paper_scratch_archive`.
- The previous controls in `OLD/regression/`: `audit_controls_nfa.py` (isolated copy by an explicit file list with a
  copy-on-write clone of `REPO/.lake/build`; fixtures as Lean text in the script; full runs of the entry point),
  `guard_controls_nfa.py` (replica of stand-in archives, shimmed `lean`/`lake`, every case against a baseline script
  and a script under test; 258 cases), `cs_mode_nfa.py` (the case-sensitive image), the comparison scripts, logs.

## SPECIFICATION K — kernel identities (the commission's sections 2 and 3). The design is mine and UNPROVEN: step 2
## is your adversarial check of it against the commission and against what the pinned Lean really does.
What stays: the selection by defining module, private and generated declarations included; the abort on an
axiom-level constant of the target modules; the human-readable transcript
`plateau_terminal_sliding_kernel_axiom_audit.txt` — for the production sources it must stay BYTE-IDENTICAL to the
one in `OLD`; the other five stages and their checks; the thirteen historical outputs; the stage's two printed lines
(their wording; the number in the second comes from the identities, see K3).
 (K1) THE TRAVERSAL (`KernelAudit.lean` of the terminal-sliding stage; one loop, as now). For every selected
      constant it holds the `Lean.Name` and the `Lean.Name`s that `collectAxioms` returns. Order: the historical one
      (by `toString`), with a structural tie-break so that two DIFFERENT names with the same display spelling have a
      fixed order. For each constant the loop (i) builds the record's transcript text ONCE as a `String` and logs
      exactly that text, and (ii) appends one record to the identity stream. The stream is written by the same
      traversal to the path given in an environment variable that the verifier sets (suggested:
      `TURMITE_LEAN_KERNEL_IDENTITIES`); if the variable is not set, only the transcript is printed (the by-hand
      command of earlier reproduction notes keeps working). The Lean side judges nothing beyond what it judges
      now: it emits; the consumer validates. (I considered the commission's "simplest option", checking the
      `Lean.Name` values inside the traversal and aborting there: the transcript would then stop at the first bad
      record, and the consumer would still need a second channel to detect damaged evidence. If you think the
      in-traversal check is better, or should be added, say so with reasons — that is a finding for me, not a
      departure to implement on your own.)
 (K2) THE ENCODING ("a lossless, unambiguously framed encoding of Name.anonymous, Name.str and Name.num that
      preserves component boundaries, exact string contents and numeric values"). Requirements: ASCII only; TOTAL
      (every `Name` has an encoding); INJECTIVE (different names, different encodings) and CANONICAL (one encoding
      per name; the consumer rejects every other spelling); self-delimiting inside a record; no content of a name
      can produce a separator. A format that meets them (improve it if you find a fault; then it is a departure):
        name       := `<k>` then k times `/<component>`, root first; `0` alone is `Name.anonymous`
        component  := `s:<lower-case hex of the UTF-8 bytes of the string, possibly none>` | `n:<decimal>` (no sign,
                      no leading zero except `0` itself)
        header     := `turmite-lean-kernel-identities 1 plateau_terminal_sliding <N>`
        record i   := `D <i> <name> <d> <dependency name 1> … <dependency name d> <lower-case hex of the UTF-8 bytes
                      of the record's transcript text>` — fields separated by ONE space, i = 0 … N−1 in order
        trailer    := `end <N> <sum of the d> <sum of the transcript-text byte lengths>`
      Every line ends with one LF; no CR; no empty line; nothing after the trailer.
 (K3) THE CONSUMER (the terminal-sliding part of the final Python block). It never splits the transcript into
      lines and never reads a name out of display text. It reads the stream AS BYTES and checks, each with its own
      message (keep the V-number style): (V1) the stream is well formed and complete: ASCII, the line structure, the
      header, N ≥ 1 ("a nonempty inventory"), every record's index and field count, every field's grammar by a full
      match, every hex string valid UTF-8, the trailer's three totals; (V2) the declaration identities are pairwise
      different — an identity is the decoded tuple of typed components, never a display string; (V3) every
      dependency decodes to exactly one of the three foundation identities — the one-component name `propext`, the
      two-component names `Classical`/`choice` and `Quot`/`sound` — with no identity twice in a record; (V4) each of
      the 28 required targets, built as the identity of the four string components `TurmiteLean`, `Highways`,
      `PlateauTerminalSliding`, `<short name>` (the list of short names unchanged, in the same order), is a record's
      identity; (V5) the bytes of the transcript file equal, exactly, the concatenation over the records in order of
      the record's transcript text and one LF (adapt this rule to what you OBSERVE about how `lean` terminates a
      message) — so a cut, extended, reordered, duplicated or altered transcript is rejected; (V6) each record's
      transcript text begins with `'` and ENDS with the status that its dependency identities determine: `' does
      not depend on any axioms` for d = 0, otherwise `' depends on axioms: [` + the display names of its
      dependencies in stream order joined by `, ` + `]` (after V3 a display name is one of the three fixed spellings
      `propext`, `Classical.choice`, `Quot.sound`), with at least one character of name between. The number in
      the stage's second printed line is N.
 (K4) THE VERIFIER'S STAGE COMMAND sets the variable to a NEW file inside the evidence destination (suggested:
      `plateau_terminal_sliding_kernel_identities.txt`), "distinct from the 13 historical outputs"; the usage
      comments (lines 100–103) and the comment of `KernelAudit.lean` say what is written and what is checked.
 Keep both diffs narrow: no reformatting, no renaming, no change of any other line or stage.

## SPECIFICATION E — the case mode of `docs/` when both names are absent (the commission's section 4)
Unchanged in outcome and message: everything of the guard before the name-equivalence block; rule I1 (if `docs/F`
or `docs/N` exists, `lstat` identity decides); exit status 2 and the message form; every check before `mkdir`, tools
and writes; ONLY read-only operations, "without creating a probe entry". REPLACE `docs_folds()` and its use by a
THREE-valued determination of the case mode of the resolved `docs/` directory, used only when neither `docs/F` nor
`docs/N` exists:
 (E1) CAPABILITY. On Darwin (`sys.platform == 'darwin'`) query `os.pathconf` on the resolved `docs/` with the key
      `os.pathconf_names['PC_CASE_SENSITIVE']` if the host Python has it and otherwise with 11, the SDK's
      `_PC_CASE_SENSITIVE` ("The host Python may omit the symbolic key"). A result > 0: case-SENSITIVE. A result of
      exactly 0: case-INSENSITIVE. An `OSError`, a negative result or anything else: not established by the
      capability ("Distinguish a positive result, zero and an unavailable or indeterminate query"). On any other
      platform the number 11 means something else: no capability query there.
 (E2) FALLBACK, read-only and documented in the comments ("Keep a documented read-only fallback on platforms
      without the capability"), used only when E1 does not establish the mode: the present lookup probe (the first
      sorted entry of `docs/` whose name holds an ASCII letter, looked up with the case of those letters swapped:
      the same entry ⇒ insensitive; otherwise ⇒ sensitive). If `docs/` cannot be listed or holds no such entry, the
      mode is UNKNOWN.
 (E3) DECISION for a reserved `N` spelled differently from `F`: sensitive ⇒ different names, no reservation;
      insensitive ⇒ the same entry exactly when they agree after NFD + casefold (as now); UNKNOWN ⇒ protect: refuse
      exactly when they agree after NFD + casefold, and say in the refusal that the case mode of `docs/` could not
      be established ("Protect ambiguous reserved spellings when the mode genuinely cannot be established and
      continue to accept unrelated fresh destinations").
REPLACE the header lines 70–79 and the comment at the code by text that states E1–E3 exactly.

## Steps
0. Preflight (one command): `date -u`; HEAD; branch; the status of rule 4 (expected: the author's 17 entries and
   `?? docs/m2_kernel_identities_empty_directory_guard_instruction_verbatim.md`); nothing staged; `shasum -a 256` of
   `REPO/scripts/verify_parity.sh` and `REPO/scripts/plateau_terminal_sliding/KernelAudit.lean` against the two
   files in `OPEN`. Start the logs.
1. Read: the commission in full; `AGENTS.md` in full; the verifier's guard block and final block; the inventory
   script and the statement generator; `OLD/regression/README_regression.md` and the control scripts.
2. `A/spec_check.txt`, BEFORE you implement: for each sentence of the commission's sections 2, 3 and 4, which
   clause of K / E and which control below answers it, and anything that answers none; and your adversarial reading
   of K and E: every way you can see for an identity to be lost, merged or forged, for damaged evidence to pass, for
   a refusal or an acceptance to go against the commission's table. Findings S-1, … each UNSOUND (then rule 16: stop)
   or IMPROVABLE (go on; report).
3. OBSERVATION FIRST (an isolated copy, as `audit_controls_nfa.py` builds it; the PARENT scripts in it). Put into a
   target module of the copy genuine fixture declarations and record, for each, exactly what the parent's inventory
   prints (bytes, as a hex dump where a control character or a non-ASCII character is involved) and what `Lean.Name`
   it is (its components, by `run_cmd` in the copy):
   - F-lf: a private quoted theorem whose name contains an ACTUAL line feed (written in the source between « and »
     if the pinned Lean accepts that; say what it accepts);
   - F-ls: "the U+2028 line-separator case": the same with U+2028 in the name;
   - F-gen: "a kernel-generated single-line name with the literal component “review» anchor”" (U+00BB, then a
     space): added through the kernel by a small fixture metaprogram, since no source identifier can spell it;
   - F-pub: a public theorem that depends on a private fixture (`PaperReview.ordinaryName`, as in the previous
     controls, now using F-lf);
   - F-pair: "a pair of distinct kernel names with the same display spelling" — FIND such a pair by observation and
     show the two `toString` results byte-identical and the two names different;
   - F-num: a name with a numeric component and a name with the string component of the same digits under the same
     parent ("a numeric component and a string component containing those digits round-trip distinctly");
   - the prior ones: an ordinarily named private theorem; a private definition with generated auxiliaries; an
     imported declaration defined OUTSIDE the target modules whose name lies inside the stage's namespace.
   Keep the statement generator working (it must not pick up an awkward name) and the source scan's rules in mind.
4. THE TWO REPAIRED FILES, in scratch: `A/verify_parity_repaired_v1.sh` from `OPEN/verify_parity_06fc1f00.sh` and
   `A/KernelAudit_repaired_v1.lean` from `OPEN/KernelAudit_06fc1f00.lean`, each made by a script of yours (exact
   replacements, each applying exactly once; it prints the unified diff into `A/verifier_diff_v1.txt` and
   `A/kernelaudit_diff_v1.txt`). The scripts stay ASCII where they are ASCII now (check the stored bytes). A later
   version gets a new name and its own diff; the LAST version is the one you hand back.
5. THE CONTROLS FOR K, each recorded with its command, the records concerned (their identities decoded
   unambiguously: every string component as a JSON string with `ensure_ascii`, every numeric one as a number; the
   transcript text as hex and as `repr`) and the exit status:
   - P-lf, P-ls, P-gen ("reproduce each rejection at 06fc1f00"): three separate states, each with ONE of the three
     awkward fixtures, a real inventory by the parent's script, through the parent's own final check block
     (extracted byte for byte) or a full run of the parent entry point: each rejected, with the parent's reason.
   - R-all (a FULL run of the REPAIRED entry point in the copy, "with the same fixture sources"): every good fixture
     of step 3 in ONE inventory: `verify_parity: PASS`; the stream holds the 96 production identities plus exactly
     the fixtures' identities, each ONCE ("Show each declaration enters the audit once"); both names of F-pair and
     both of F-num are separate identities; NO identity for the imported declaration; the transcript = the 96
     production records plus the fixtures' records; the statements = the 36 production blocks plus the public
     fixture's; the other eleven historical outputs byte-identical to those in `OLD`.
   - R-prod-stage (stage level, the UNCHANGED production sources in a copy): the repaired inventory's transcript is
     byte-identical to `OLD/plateau_terminal_sliding_kernel_axiom_audit.txt`, and the stream has N = 96.
   - X-forbidden (FULL run, repaired): "a real forbidden dependency through an awkwardly named theorem": an `axiom`
     in a module outside the target modules, the F-lf theorem proved from it: rejected by V3, non-zero, no PASS.
   - X-axiom (FULL run, repaired): "a target-module axiom": the traversal aborts; non-zero; no PASS; where the
     reason appears.
   - X-missing (FULL run, repaired): "a missing required target": one of the 28 renamed in the copy: V4.
   - X-evidence (stage level; LABELLED copies of the genuine R-all transcript and stream, each derived file marked as
     derived): the transcript cut, extended, with one record duplicated, with two records swapped, with one byte
     changed; the stream with a record removed, a record duplicated, a wrong index, a wrong header count, a wrong
     trailer total, a missing trailer, text after the trailer, a missing final LF, a CR, an empty line, a non-ASCII
     byte, upper-case hex, an odd number of hex digits, hex that is not UTF-8, a leading zero in a number, a wrong
     component count, a dependency outside the three, a dependency twice, a declaration identity twice, a status
     text that disagrees with the dependency fields, a required target's record removed from both files. Each is
     rejected by the repaired block with its reason; say also what the PARENT block does with the transcript ones.
     Where a damage would be caught by an earlier check than the one you mean to exercise, adjust the labelled copy
     (indices, counts, totals) so that the intended check is the one that fires, and record which check fired.
   - An encoder/decoder property check in Python over the R-all stream: decode every name and re-encode it:
     identical text.
   One full run per command (rule 9): R-all, X-forbidden, X-axiom, X-missing.
6. THE GUARD CONTROLS, on TWO DISPOSABLE IMAGES ("Use a disposable image or volume for the write tests"): mode CS
   (`-fs "Case-sensitive APFS"`) and mode CI (`-fs "APFS"`), 64 MB each, created and attached under `A` by your
   script, detached at the end (also on failure). The WHOLE replica lives on the volume under test. Shims, logs and
   the mode-check fixture live OUTSIDE the replica's `docs/` ("Keep shims, logs and mode-check fixtures outside
   docs/"). For each mode record the volume's file-system personality (`diskutil info <mountpoint>`: record what it
   prints). IMMEDIATELY BEFORE EACH TEST the script (i) establishes the mode independently — a lookup of a
   mode-check entry outside `docs/` with its letter case changed — and (ii) records the names in the replica's
   `docs/` ("Independently establish the mode and record the contents of docs/ immediately before each test"). The
   replica is rebuilt between independent cases ("Reset the fixture"). Every case runs the actual entry point of the
   PARENT script and of the REPAIRED script. ACCEPTED = the exit status of the shim, the intended destination
   created and holding `toolchain.txt`, the shim log not empty. REFUSED = exit 2, the refusal on standard error, the
   shim log EMPTY, the replica's whole tree unchanged (names, types, sizes, link targets, hashes).
   - E-empty: `docs/` GENUINELY EMPTY; E-digit: `docs/` holding only an entry named with digits. In both, with the
     reservation absent, the commission's table (parent → repaired; R refused, A accepted):
       exact reserved spelling `docs/m6_collision_paper_scratch_archive`, root and a new descendant: CS R→R; CI R→R;
       upper-case spelling `docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE`, root and a new descendant: CS R→A ("Show the
       parent's false refusal and the repaired result"); CI R→R;
       an unrelated fresh destination: CS A→A; CI A→A.
     Add the same for one reserved name ending in `_evidence`, and the first-run / child-refusal lifecycle starting
     from the empty `docs/` (a fresh destination accepted, then the same path, its child and deeper child refused).
   - E-populated: the complete previous matrix of `guard_controls_nfa.py` (258 cases) on both images, parent and
     repaired: per mode, verifier runs, expectations met / not met, and every case whose outcome or standard error
     differs between parent and repaired (I expect none; if there is one, explain it).
   - E-fallback (SIMULATED, and labelled so in every file): the branches E2 and UNKNOWN cannot be reached on this
     host by a real file system. Run the UNMODIFIED repaired entry point with a `python3` shim first on `PATH` that
     starts the real interpreter with the capability made unavailable (three variants: `os.pathconf` raises
     `OSError`; it returns −1; `sys.platform` reads `linux`), on both images, for the E-empty, E-digit and one
     lettered state: with a lettered entry the lookup decides as the real mode does; with no usable entry the
     upper-case spelling is REFUSED in both modes with the "could not be established" text, and the unrelated
     destination is ACCEPTED. No test hook goes into the production script for this.
   - Preserved handling (parent = repaired, same standard error): outside `docs/`, `docs` itself, an existing file,
     directory, symlink, a dangling symlink, dot segments, `EVIDENCE` unset or empty, in both modes.
   Totals per mode from the cases run. The images are detached at the end; say what remains under `A`.
7. State check and hand-back: `date -u`; HEAD; the status of rule 4; nothing staged; `shasum -a 256 -c` of
   `B/tracked.sha256` (7,332 OK); the repository's two scripts still byte-identical to the parent; no process of
   yours left running (list only your own, by pid); no image attached.

## Hand-back 1 (concise; I re-check everything myself)
First line `PHASE 1 COMPLETE: both repairs in scratch; nothing placed` or `STOPPED: …`. Then: the two final files
(path, sha256, lines) and their diffs (added / removed; each changed block in one sentence); your findings on K and
E (S-…) and your departures (D-…); what the pinned Lean printed for each fixture and what its components are; the
same-display pair; the K controls one by one (what ran, expected and observed, the reason quoted, the exit status;
times of the full runs); the guard controls PER MODE (the personality as recorded; the mode check; the table above
with parent and repaired outcomes; E-populated totals and differences; E-fallback, marked simulated); every claim of
this phase that is NOT verified by a run, named as such; every failure, rerun, breach and harness display with its
clock reading — count your messages with more than one tool call, your commands with a relative repository path and
your commands with a second `cd` before you write "none"; what you did not do. Do NOT place anything in the
repository.
