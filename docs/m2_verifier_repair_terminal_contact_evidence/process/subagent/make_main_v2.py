"""make_main_v2.py -- Phase 5, step 1: the second version of the report text from the frozen first version.

Usage: python3 -I make_main_v2.py V1_MD OUT_MD CHANGES_TXT
Applies the exact replacements below to V1_MD (each must occur exactly once in the first version), writes OUT_MD and
CHANGES_TXT (for each change: its id, the finding it answers, the old and the new text; then the unified diff of the
two versions). Refuses to overwrite an existing OUT_MD or CHANGES_TXT (rule 11: a new version gets a new name).
The findings are those of the session's reading of the first version (R-1 to R-12); "forced" marks a change that a
changed passage or the Phase 5 placement plan forces.
"""
import difflib, os, sys

v1_path, out_path, changes_path = sys.argv[1:4]
for p in (out_path, changes_path):
    if os.path.exists(p):
        sys.exit(f'refusing to overwrite {p}')
v1 = open(v1_path, encoding='utf-8').read()

CHANGES = [
    ('C01', 'R-4', 'A1, finding 1: the accepted destinations lay beneath the unlisted archives; g14 named',
     "two unlisted `_evidence` archives (g09), a child of an ordinary directory holding `toolchain.txt` (g10), and children of archives its own first runs had created (g13).",
     "paths beneath two unlisted `_evidence` archives (g09), a child of an ordinary directory holding `toolchain.txt` (g10), children of archives its own first runs had created (g13), and, beyond finding 1, a removed reserved name in another letter case, root and child (g14)."),
    ('C02', 'R-5', 'A1, finding 2: the private record was removed from the two derived audits',
     "On derived audits the same block accepted a payload",
     "On derived audits without the private record (with it, the block stops there) the same block accepted a payload"),
    ('C03', 'R-6', 'table, g07: the archive is the terminal-sliding archive',
     "| g07 | letter case: the new archive, two reserved archives (3) |",
     "| g07 | letter case: the terminal-sliding archive, two reserved archives (3) |"),
    ('C04', 'R-7', 'table, g13: the repeated path, refused by both versions',
     "| first runs and a fresh sibling A in both; then each child A → R |",
     "| first runs and a fresh sibling A in both; the same path again R in both; each child A → R |"),
    ('C05', 'R-2', 'A3: the private-name alternative was written before the observation run, which confirmed it',
     "The pattern was fixed from the record Lean printed in the observation run (its name is quoted in A1), private prefix, defining module, Lean's separator `0` and declaration name: ",
     "The private-name alternative (private prefix, defining module, Lean's separator `0`, declaration name) was written before the observation run, from Lean's construction of private names, although the brief asked to observe first; the record that run printed (its name is in A1) has exactly that form, so the pattern needed no change: "),
    ('C06', 'R-1', "A6: the Parity stage's inventory by name prefix is the subagent's Phase 1 observation, confirmed by the session",
     "- The Parity stage is unchanged; the session describes its inventory as selecting by name prefix (its generator was not reread here).",
     "- The Parity stage is unchanged: its inventory (`scripts/parity/KernelAudit.lean`) selects constants by name prefix `TurmiteLean.Parity`, not by defining module as the five later stages do, so `_private.` Parity constants never enter it; observed by the subagent in Phase 1, confirmed by the session in its review of this text."),
    ('C07', 'R-12', 'A6: when the two wording findings were made, and why they are not applied',
     "are not applied: the script would differ from the one that made the production run.",
     "were made before the placement (Phase 2, step 1, 14:07:34) and reached the session only after the run, as the Phase 2 brief stopped on MATERIAL findings alone; they are not applied: the script would differ from the one that made the production run."),
    ('C08', 'R-9', 'B2, the curve K: "both" for delta = 1 on K and its avoidances; the unvisited cells are the subagent\'s',
     "The curve K (NP, subagent): the T_u curve through x's other arc.",
     "The curve K (NP, both; the unvisited cells: subagent): the T_u curve through x's other arc."),
    ('C09', 'R-8', 'B5: "(B2)" is this text\'s section, not the anchor of Anchors.lean',
     "K passes no anchor cell at u (B2), and anchor (E) needs",
     "K passes no anchor cell at u (section B2), and anchor (E) needs"),
    ('C10', 'R-11', 'B7: the laps counted are u <= r < v, all of them above u + rho',
     "x's δ = 1 half-edges lie on an odd number of Γ_r with u < r < v, none with r ≤ u + ρ (zero_below and B6's KT):",
     "x's δ = 1 half-edges lie on an odd number of the Γ_r with u ≤ r < v, all with u + ρ < r (zero_below and B6's KT):"),
    ('C11', 'R-10 (and forced: the placement plan puts the pass in process/subagent/)', "Part C, credits: the session's reviews and texts; the subagent's reviews named",
     "Credits. The session: the briefs, the specifications G and V, the letter-case lines, and the paper note (`process/orchestrator_note_paper.md`) with (L), (C), the class rule, (T) and F1–F3. The subagent: the implementation, the regression scripts, every run, the reviews, the blind pass (`process/paper_pass1.md`) and this text.",
     "Credits. The session: the briefs; the specifications G and V; the letter-case lines; the paper note (`process/orchestrator_note_paper.md`) with (L), (C), the class rule, (T) and F1–F3; script audits of the subagent's record after each phase; its reading of the diff and the logs of record; its read-only comparisons of the outputs and the placed verifier; its citation checks and readings of the pass and this text; the evidence README and the commit message. The subagent: the implementation, the regression scripts, every run, its reviews of the session's eight lines, note and texts, the blind pass (`process/subagent/paper_pass1.md`) and this text."),
    ('C12', 'forced (the placement plan puts the subagent\'s logs in process/subagent/)', 'Part C: where the subagent\'s logs will be',
     "Failures, reruns and breaches of the subagent (its logs in `process/`).",
     "Failures, reruns and breaches of the subagent (its logs in `process/subagent/`)."),
    ('C13', 'R-2', "Part C: the pattern written before the observation run, among the subagent's deviations",
     "a process listing that displayed the session's process (13:57:19). Phase 2:",
     "a process listing that displayed the session's process (13:57:19); the private-name alternative written at 13:27:55, before the observation run that the brief put first. Phase 2:"),
    ('C14', 'R-3 (and the subagent\'s own Phase 5 log: rule 11)', 'Part C: the compaction of Phase 4, the rules not re-read, the overwritten drafts and check outputs',
     "three Edit calls in one message, a breach of rule 2 (logged 15:33:11). Harness displays",
     "three Edit calls in one message, a breach of rule 2 (logged 15:33:11), after a compaction of its context (between 14:57:06 and 14:59:03), logged only at 15:40:19, without a re-read of the Rules (a breach of rule 14); drafts and two check outputs overwritten before freezing (a possible breach of rule 11); both logged in Phase 5. Harness displays"),
    ('C15', 'brief step 1 (the session\'s list, 11 items)', "Part C: the session's items 9-11; item 9 carries a time",
     "(its list gives times for item 4 only)",
     "(its list gives times for items 4 and 9 only)"),
    ('C16', 'brief step 1 (the session\'s list, 11 items)', "Part C: the session's items 9-11",
     "(8) see above.",
     "(8) see above; (9) its Phase 2 brief stopped only on MATERIAL findings, so the wording findings (14:07:34) reached it after the run; (10) the third baseline hash list is placed only as a digest and line count, against the record's header; (11) its first commit-message draft dated those findings after the run."),
    ('C17', 'forced (C11 now names the session\'s read-only comparisons; and the Part C limit)', 'Part C: a duplicate sentence removed',
     " The session compared the outputs read-only.",
     ""),
]

text = v1
for cid, finding, what, old, new in CHANGES:
    n = text.count(old)
    if n != 1:
        sys.exit(f'{cid}: the old text occurs {n} times (must be exactly once)')
    text = text.replace(old, new)
open(out_path, 'x', encoding='utf-8').write(text)

lines = [f'changes_main_v1_to_v2 -- the changes from {os.path.basename(v1_path)} to {os.path.basename(out_path)},',
         'made by make_main_v2.py (exact replacements, each applied once). For each: id, the finding it answers, what, old, new.',
         '']
for cid, finding, what, old, new in CHANGES:
    lines += [f'{cid}  answers {finding}: {what}', f'  old: {old}', f'  new: {new if new else "(removed)"}', '']
lines += ['=== unified diff of the two versions ===']
lines += list(difflib.unified_diff(v1.split('\n'), text.split('\n'), fromfile=os.path.basename(v1_path),
                                   tofile=os.path.basename(out_path), lineterm=''))
open(changes_path, 'x', encoding='utf-8').write('\n'.join(lines) + '\n')
print(f'{len(CHANGES)} changes applied; {out_path}: {len(text.split())} words; {changes_path} written')
