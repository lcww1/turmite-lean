# Brief — M2: the focused driver's archive guard — Phase 1b (candidate v2: archive identities on the whole chain; controls again; nothing placed)

From the orchestrating Claude Fable 5.2 session to the same Claude Opus 5.5 subagent. The first brief
(`SP/gka_inputs_open/brief_gka.md`: paths, rules 1 to 16, G0 to G9, C0 to C3) stays in force with the changes stated
here. This brief is `SP/gka_inputs_phase1b/brief_gka_phase1b.md` (read-only). The commission wins over every brief.
Nothing here authorises a push, a tag, an amend, a change of any file of the repository, `git add`, a commit, or any
network use. As in Phase 1: you write NOTHING under `REPO`, run NO Lean and NO Lake, and the entry point runs only in
disposable replicas with shims.

## 1. What stands after Phase 1
- Phase 1 is accepted as a phase; candidate v1 is NOT the version to place (section 2: one gap, in MY
  specification, which you had named yourself as limit L2).
- My script audit of your record (58 tool calls) confirms your counts: two messages with two tool calls, one command
  with a relative repository path (the `ls-files` pathspecs), no command without the leading `cd`, none with a
  second `cd`, no `lean` or `lake` command, no network command, no git mutation, no `rm`. Its pattern for protected
  locations matches only text of your conduct log and the commission's record. Your B3 (two fixture names holding the
  letters of rule 13 inside a detached image) and B5 (the race shim starts `/bin/mkdir`) are noted; both stayed
  inside replicas. For the reruns: C0's process list now includes `/bin/mkdir` started by that one shim.
- My state check at 00:31:52 GMT: 18 entries, nothing staged, all three baseline lists unchanged.
- I read v1's header and guard (lines 1 to 112 and 148 to 416; the reserved list between them I compared with the
  reference's by a script of mine: 80 names, equal in order) against G0 to G9 and found no departure from what I
  specified. Your
  answers to my design points are accepted: the docs lookup after `exists` and before the walk; the here-document
  in a shell function with the `A`/`R` marker; the Python 3.10 check (limit L7 stands and is stated); K15's third
  item as SIMULATED only; K8's class on the insensitive volume (the marker comes first); K13 for the base.
- **My own sample of v1** (39 cases that the first brief does not name, each on the scratch volume and on a
  disposable case-sensitive image; the harness and its results stay with me): every case met my expectation
  except the two I had planted as probes of my own specification — a reserved name that IS a link to a directory
  outside `docs/`, and a link in `docs/` whose name ends in `_evidence`, each with a new child spelled beneath it:
  v1 ACCEPTED both and created the child in the link's target. (My first run of the sample was void through my own
  harness: it put `/usr/bin` first, where `python3` is 3.9.6 on this machine, and v1 refused every case as
  `internal` — limit L7 seen at work.)

## 2. The amendment: G3b (it replaces the identity test of G4 and closes L2 for archives directly in docs/)
The commission: "refuse a destination at or beneath a protected archive, however deep the child is" and "Cover ...
existing archive identities". An archive that exists in `docs/` IS the directory its name leads to; a child of
that directory is beneath the archive wherever the directory lies and however the destination is spelled. v1 applies
the identity test only to directories strictly between `docs/` and the destination; the reference never needed
more, because it refuses everything that resolves outside `docs/`.

**G3b Archive identities, on the whole chain.** When `docs` exists, then after the docs lookup and before the walk
the guard collects the identities (device and inode by `os.stat`, that is THROUGH a link) of the archives present
directly in `docs/`:
- every one of the 80 reserved names (one `stat` each);
- every entry of `docs/` whose name ends in `_evidence` ignoring case (ONE listing of `docs/`, then one `stat` per
  such entry).
Only directories count. Three-valued: ENOENT (the name is absent, or a dangling link) gives no identity; any other
error of a `stat`, or of the listing, is a refusal of class `lookup` that names the path and the error — for EVERY
destination, in `docs/` or outside it ("An I/O or permissions error that prevents a necessary destination or
ancestor check must give a refusal before a write."). During the walk up, a directory ANYWHERE on the chain whose
identity is in the set is refused (`archive`; the reason names the archive's name in `docs/`), whether or not the
chain passes through `docs/`.
- This replaces v1's "same directory as an existing reserved one" for directories between `docs/` and the
  destination, and v1's `reserved_failed` handling in the walk. The rule by NAME (`_evidence`, ignoring case) for
  existing directories strictly between `docs/` and the destination stays. G3 (the marker) stays. The name
  equivalence of the first component stays exactly as it is, with its own `lstat` lookups and the reference's own
  exception for a failed lookup there (G6) — a fault that hits only the `lstat` of a reserved name still refuses
  only when the spellings agree after folding; a fault that hits its `stat` refuses every destination.
- Order of the checks (G7), now complete: leaf; parent; lookup of the parent; exists; the lookups of `docs` and of
  the archive identities (class `lookup`); then walking UP from the resolved parent, per directory: its own lookup,
  the marker, the archive identity, and strictly beneath `docs/` the `_evidence` name; then reserved /
  unknown-mode.
- The header comment (G9) says all of this truthfully, with the limits as they now stand: an archive name deeper
  than `docs/`'s own entries that is a link out of `docs/` is recognised only by the marker in its target; an
  unmarked, unreserved archive whose name does not end in `_evidence` is not recognised, as in the reference.
Everything else of v1 stays byte for byte where it can: write v2 as
`A/guard/verify_plateau_slide_failure_candidate_v2.sh` by a script from v1 and a parts file, and show
`diff` v1 → v2 (only the header comment and the guard between the docs lookup and the end of the walk are expected to
change).

If you see that G3b is wrong, over-refuses a legitimate destination, or conflicts with the commission, say so
BEFORE building on it (rule 16).

## 3. Controls for v2
- C1 again for v2 (the list; `diff` base → v2 touching only the comment header, the guard and the `mkdir` line;
  `sh -n`; none of the four forbidden predicates, every `realpath` strict).
- C2 again, every case of your r4 runs against the base and v2, on both image modes, under a NEW run label, with
  these changes to the expectations — derive them from section 2, state each, and tell me every case whose
  expectation or class changes against r4:
  - a fault on the `lstat` of a reserved name alone: unchanged (K16);
  - K16's inconclusive fallback probe must still be reachable: the listing of G3b succeeds, the probe is
    inconclusive (an unrelated fresh name: ACCEPTED; a both-absent variant of a reserved name: `unknown-mode`).
- New group K17 (archives that are links, and archive identities off the `docs/` chain), each case on both modes:
  a reserved name that is a link to a directory outside `docs/` — the destination spelled beneath the link, deeper
  beneath it, spelled directly beneath the TARGET with no `docs` in the spelling (relative and absolute), and
  reached through a second link; the same four for a link in `docs/` whose name ends in `_evidence` (also with the
  suffix in another case); a reserved name that is a link to another archive inside `docs/`; a dangling link under
  a reserved name and under a suffix name (a scratch destination and a fresh `docs/` destination stay ACCEPTED; a
  destination AT the dangling link is `exists`); a FILE in `docs/` whose name ends in `_evidence` (no effect); an
  ordinary directory that no archive name leads to, beside a target (ACCEPTED). SIMULATED: the `stat` of a
  reserved name fails (EACCES; EIO; ELOOP) with a scratch destination and with a fresh `docs/` destination
  (REFUSED `lookup`); the `stat` of a suffix-named entry fails; the listing of `docs/` for G3b fails (REFUSED
  `lookup`) while the later listing of the fallback probe is untouched, and the reverse.
- C3 again for v2: `A/guard/spec_check_v2.txt` (G3b line by line; every departure from the reference; the limits
  L1 to L10 as they stand for v2).
- Step 5 of the first brief again (status into `A/private/`, counts only; `diff --stat` empty; nothing staged;
  `shasum -a 256 -c` of `B/tracked.sha256`).

## STOP conditions
As in the first brief (rule 12; rule 16).

## Hand-back 1b (final message; concise)
First line `PHASE 1B COMPLETE: candidate v2 and controls in scratch; nothing written in the repository` or
`STOPPED: ...`. Then: v2 (lines, bytes, sha256; the numbers of `diff` base → v2 and v1 → v2); C1; C2 per mode (runs,
cases, met, not met, ACTUAL and SIMULATED apart; per group); every case whose outcome or class differs between v1
(r4) and v2, with the reason; K17 case by case in one line each; C3 in summary (departures, limits); any objection
to G3b; every failure, rerun, breach and harness display with its clock reading — count your messages with more
than one tool call, your commands with a relative repository path and your commands with a second `cd` before you
write "none"; whether your context was compacted; what you did NOT do.
