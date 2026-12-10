"""check_claims_2.py (subagent scratch, Phase 5, step 3): the claims list of the report's second version. It is
check_claims.py with the entries of the second version and a corrected header line. Text processing only; it starts
no process. Usage: python3 -I check_claims_2.py TEXT OUTPUT

Each entry names a fragment of the text that holds numbers, times or digests, the source file they come from and a
needle: the needle must occur in the source, white space collapsed (or, with a line number, in that line of the
source). The fragment must occur in the text (paragraphs joined, white space collapsed). OUTPUT (written once,
exclusive creation) lists every entry with the source line that holds the needle. Then every number of the text
outside code spans, quotations in guillemets and their tags is tested for coverage by some fragment; uncovered numbers
are listed, and numbers exempt as section or phase references, table row labels or constants of mathematical
expressions are listed with their reason."""
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/agv/'
P4 = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase4/'
P5 = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_inputs_phase5/'
R = '/Users/liamwelsh/Claude/turmite-lean/'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/agv_record/focused_all_gap_sharing/'
SRC = {
    'SF': P4 + 'session_figures.txt', 'ADD': P5 + 'session_figures_addendum_1.txt', 'BR4': P4 + 'brief_agv_phase4.md',
    'CLK': A + 'clock.txt', 'STP': A + 'steps_log.txt', 'CND': A + 'conduct.txt', 'FAI': A + 'failures.txt',
    'REC': R + 'docs/m2_all_gap_visit_criterion_next_lap_sharing_instruction_verbatim.md',
    'AUD': R + 'docs/m2_larger_gap_first_contact_shared_curve_audit.md',
    'ER': R + 'docs/m2_first_contact_visit_count_shortest_gap_sharing_report.md',
    'VC': R + 'TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean',
    'NL': R + 'TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean',
    'D2': A + 'p4_source_displays_2.txt', 'D3': A + 'p4_source_displays_3.txt',
    'T1': A + 'p4_text_facts_1.txt', 'T2': A + 'p4_text_facts_2.txt', 'T4': A + 'p4_text_facts_4.txt',
    'T5': A + 'p4_text_facts_5.txt', 'P5D1': A + 'p5_displays_1.txt', 'P5PRE': A + 'p5_preflight_step0.txt',
    'P5F1': A + 'p5_facts_1.txt', 'FRESH': A + 'p3_freshness.txt', 'BVC': A + 'build_VisitCriterion.txt',
    'BNL': A + 'build_NextLapSharing.txt', 'RAGV': A + 'record_agv_run.txt',
    'IDS': REC + 'plateau_all_gap_sharing_kernel_identities.txt', 'P3F': A + 'p3_frozen.sha256',
    'P4F': A + 'p4_frozen_check_step0.txt', 'LIST': A + 'p4_listing_1.txt', 'RBLD': A + 'record_build_start.txt',
    'CP': R + 'docs/m2_first_contact_visit_count_shortest_gap_sharing_evidence/subagent/controls/controls_prep.py',
}
WINDOWS = {'CP': (270, 345), 'ER': (732, 1127)}   # the only lines of these two files that this script looks at

# (fragment of the text, source key, needle) or (fragment, source key, needle, line of the source)
E = [
    # preface
    ('second version, 2026-12-10', 'CLK', 'Phase 5 start (coordinator message received), digest check of the eight inputs: Thu Dec 10'),
    ('(Claude Opus 5.5)', 'BR4', 'Claude Opus 5.5'), ('(Claude Fable 5.2)', 'BR4', 'Claude Fable 5.2'),
    ('whose lines 12 to 67 are the commission', 'BR4', 'the commission is its lines 12 to 67'),
    ('`0a9680affec2892970485187bed6015164346875`', 'SF', 'commit 0a9680affec2892970485187bed6015164346875'),
    # section 1
    ('the pinned Lean, version 4.34.1', 'STP', 'Lean (version 4.34.1'),
    ('(`NextLapSharing.lean` line 222)', 'NL', 'exact (topRight_cell_shares_iff_visit', 222),
    # section 2
    ('sole parent `91357a8bafa38c51d3ad9a3112c0713e6395fc02`', 'SF', 'its one parent 91357a8bafa38c51d3ad9a3112c0713e6395fc02'),
    ('`leanprover/lean4:v4.34.1`; 11,095 paths are tracked, 830 of them ending in `.lean` and 1,321 under `docs/m6_*`',
     'SF', '11,095 tracked paths at that commit, of them 830 ending in .lean and 1,321 under docs/m6_*'),
    ('Apple M2, Mac14,2 (item A2)', 'SF', 'machine Mac14,2 (Apple M2)'),
    ('printed version 4.34.1 at 2026-12-09 22:56:28 GMT', 'CLK', 'step 0 lean version check: Wed Dec  9 22:56:28'),
    ('(reflog time 2026-12-09 22:43:31 GMT, item A4)', 'SF', 'reflog time 22:43:31'),
    ('its section 4 (lines 53 to 65)', 'AUD', '## 4. The direct criterion', 53),
    ('its section 4 (lines 53 to 65)', 'AUD', 'zero_below (StoppedShadow.lean:97–99, KT) excludes', 64),
    ('item (ii) of its section 0 (line 9)', 'AUD', '(ii) At any gap, the target holds when q★ lies on Γ_{r+1}', 9),
    ('its line 49', 'AUD', 'Conditional route (NP following KP)', 49),
    ('(67 lines, 13,281 bytes, sha256 `2a28fb320f321f36458192ac89a617f0e9ed9137caf19166cda6a8986e573ee8`)', 'SF',
     '67 lines (an 11-line header and the 56 lines of the commission), 13,281 bytes, sha256 '
     '2a28fb320f321f36458192ac89a617f0e9ed9137caf19166cda6a8986e573ee8'),
    ('(modification time 2026-12-09 22:44:52 GMT)', 'SF', 'its modification time is 22:44:52'),
    ('its last 56 lines are the commission (8,255 bytes, sha256 '
     '`2a78d437ea7243d1daad829a4cbbe8b167293085be7db2aef686960ead5751dd`;', 'SF',
     '56 lines (23 of them empty), 8,255 bytes, sha256 2a78d437ea7243d1daad829a4cbbe8b167293085be7db2aef686960ead5751dd'),
    ('rechecked at 2026-12-10 00:13:39 GMT', 'CLK', 'Phase 4 step 0 preflight: Thu Dec 10 00:13:39'),
    ('rechecked at 2026-12-10 00:13:39 GMT', 'P4F', 'OK'),
    ('| 206 | 15,137 | `283c75cb26af91adf9703ed5a2b5b683f9dc6f278564e3f6dee041aa4edcc0c7` |', 'P3F',
     '283c75cb26af91adf9703ed5a2b5b683f9dc6f278564e3f6dee041aa4edcc0c7'),
    ('| 227 | 16,632 | `5719caa3bcc4b8ae010013ee03883c5f695f437940a8e92c74a13c804e125e30` |', 'P3F',
     '5719caa3bcc4b8ae010013ee03883c5f695f437940a8e92c74a13c804e125e30'),
    ('| 82 | 5,471 | `08060059e1a3d088866c2f7f1d65f148c9a4ec638b26f1555bd3dc767849ef3a` |', 'P3F',
     '08060059e1a3d088866c2f7f1d65f148c9a4ec638b26f1555bd3dc767849ef3a'),
    ('| 8 | 806 | `ac3382ff82652993d5c2954160f0125cea410fc4cbfaf7ff01c9f674c4354939` |', 'P3F',
     'ac3382ff82652993d5c2954160f0125cea410fc4cbfaf7ff01c9f674c4354939'),
    ('| 527 | 29,170 | `c35129c8bfe8ea7c50933eb56791b82236a5f30c0befa0d2961c6042da2ffbc0` |', 'P3F',
     'c35129c8bfe8ea7c50933eb56791b82236a5f30c0befa0d2961c6042da2ffbc0'),
    ('| 86 | 5,998 | `78fb17a42457cb4c9268a335662ed198bcafbe8cacc61e069e95a1d37449c9ab` |', 'P3F',
     '78fb17a42457cb4c9268a335662ed198bcafbe8cacc61e069e95a1d37449c9ab'),
    ('| 513 | 35,268 | `723401bba4d0a1f920cf698269d4cc67d4e4fc560b82df11b93f3272e00f7834` |', 'P3F',
     '723401bba4d0a1f920cf698269d4cc67d4e4fc560b82df11b93f3272e00f7834'),
    # section 3
    ('that module\'s only import, its line 1, is the module of A', 'NL',
     'import TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion', 1),
    ('Its two abbreviations (its lines 13 to 17)', 'BR4', "the commission's lines 13 to 17"),
    ('`ShortestGap.lean` lines 224 to 232 (653 bytes)', 'SF',
     'ShortestGap.lean lines 224 to 232 (the hypothesis on c of the private shares_of_onGamma_succ; 653 bytes)'),
    ('`VisitCriterion.lean` lines 137 to 145 and 182 to 190 (at line 190 after the two characters ending the binder '
     'list are removed) and `NextLapSharing.lean` lines 201 to 209 (item C6)', 'SF',
     'VisitCriterion.lean lines 137 to 145 (witness_of_visit) and 182 to 190 (TA; there after removing the two '
     'characters " :" that end the binder list on line 190), NextLapSharing.lean lines 201 to 209 (TB)'),
    ('B\'s statement (`NextLapSharing.lean` lines 199 to 212) equals that of the private `shares_of_onGamma_succ` '
     '(`ShortestGap.lean` lines 222 to 235)', 'SF',
     'The statement of TB (NextLapSharing.lean lines 199 to 212) equals the statement of the private '
     'shares_of_onGamma_succ (ShortestGap.lean lines 222 to 235)'),
    ('wrote five outputs, its declarations table and identity stream among them', 'LIST',
     'focused_first_contact_visit_count: plateau_first_contact_visit_count_kernel_axiom_audit.txt '
     'plateau_first_contact_visit_count_kernel_declarations.txt plateau_first_contact_visit_count_kernel_identities.txt'),
    ('(item F2, section 7.5)', 'SF', 'and the five of the first-contact-visit-count driver\'s run against focused/: 5 of 5'),
    ('u, v and ρ are the first three arguments of each theorem', 'RAGV', 'topRight_cell_shares_iff_visit'),
    ('last modified at 2026-12-09 22:48:36 GMT, before the subagent\'s launch', 'SF', 'last modified 22:48:36 — before your launch'),
    ('which ran with exit 0 at 2026-12-09 23:24:06 GMT, sixteen examples accepted (item C1)', 'SF',
     'run with `nice -n 19 lake env lean` at 23:24:06 on the Phase 1 bytes, which are the frozen bytes: exit 0'),
    ('which ran with exit 0 at 2026-12-09 23:24:06 GMT, sixteen examples accepted (item C1)', 'SF', '16 `example`s are accepted'),
    ('ran with exit 0 at 2026-12-09 23:15:16–23:15:20 GMT, eighteen examples accepted', 'CLK',
     'step 5 conform run 2 start: Wed Dec  9 23:15:16'),
    ('ran with exit 0 at 2026-12-09 23:15:16–23:15:20 GMT, eighteen examples accepted', 'CLK',
     'step 5 conform run 2 end: Wed Dec  9 23:15:20'),
    ('ran with exit 0 at 2026-12-09 23:15:16–23:15:20 GMT, eighteen examples accepted', 'T1', 'example lines 18'),
    ('ran with exit 0 at 2026-12-09 23:15:16–23:15:20 GMT, eighteen examples accepted', 'T1',
     'conform_out_2.txt: lines 181, error/warning/sorry lines 0'),
    # section 4
    ("The route is the commission's line 21 (record line 32)", 'BR4', "the route against the commission's line 21"),
    ("The route is the commission's line 21 (record line 32)", 'REC', 'In the forward direction take z = y and s = b.', 32),
    ('displayed them at 2026-12-10 00:15:04 GMT', 'CLK', 'source displays (inherited declarations): Thu Dec 10 00:15:04'),
    ('| 196–198 |', 'VC', '(⇒) z = y and s = b', 196), ('| 196–198 |', 'VC', 'hy.2.symm', 198),
    ('| 199–202 |', 'VC', '(⇐) the supplied z and s', 199), ('| 199–202 |', 'VC', 'hsp, hrow, hs, hconn', 202),
    ('| 150–154 |', 'VC', 'have hq : labelDifference u v ⟨c, Side.south⟩ = 1 :=', 150),
    ('| 150–154 |', 'VC', 'constant_on_connected hconn', 154),
    ('| 156 |', 'VC', 'gammaCell_iff', 156), ('| 158 |', 'VC', 'labelDifference_zero_on_gamma', 158),
    ('| 160 |', 'VC', 'changeMask_of_sides_ne', 160), ('| 162; 164–168 |', 'VC', 'mask_positive_iff_singlePass', 162),
    ('| 162; 164–168 |', 'VC', 'have hrow : 0 ≤ z.2 := by', 164), ('| 162; 164–168 |', 'VC', '(by omega) s hs Side.south hconn', 168),
    ('the count 1 of the lap r at y', 'VC', 'Nat.lt_of_lt_of_eq Nat.zero_lt_one hy.2.symm', 198),
    ('giving z.2 ≤ −1 from the negation of 0 ≤ z.2', 'VC', 'apply Classical.byContradiction', 165),
    ('| 135–169 |', 'VC', 'private theorem witness_of_visit', 135), ('| 135–169 |', 'VC', 'exact ⟨hsp, hrow, hs⟩', 169),
    ('commented (a) to (g) at lines 149 to 163', 'VC', '-- (a)', 149), ('commented (a) to (g) at lines 149 to 163', 'VC', '-- (g)', 163),
    ('`witness_of_visit` (line 201)', 'VC', 'witness_of_visit u v ρ hu hv huv h hρ c hc z s hconn hpos', 201),
    ('(lines 151 and 167)', 'VC', 'topRight_cell_south_support_side u v hu hv huv h c hc', 151),
    ('(lines 151 and 167)', 'VC', 'topRight_cell_not_connected_lower_support u v hu hv huv h c hc z', 167),
    ('the admissibility (line 153)', 'VC', 'labelDifference_admissible u v hu hv h', 153),
    ('(lines 158 and 162)', 'VC', 'hu hv h hρ ρ (Nat.le_refl ρ)', 158),
    ('(lines 158 and 162)', 'VC', 'mask_positive_iff_singlePass u v ρ hu hv h hρ z', 162),
    ('at line 165, where `Classical.byContradiction`', 'VC', 'apply Classical.byContradiction', 165),
    # section 5
    ("The route is the commission's line 23 (record line 34)", 'BR4', "the route against the commission's line 23"),
    ("The route is the commission's line 23 (record line 34)", 'REC', 'B. Publish OnGamma', 34),
    ('| 214–215, 218, 220 |', 'NL', 'have hq : labelDifference u v ⟨c, Side.south⟩ = 1 :=', 214),
    ('| 214–215, 218, 220 |', 'NL', 'topRight_cell_south_support_side u v hu hv huv h c hc', 215),
    ('| 214–215, 218, 220 |', 'NL', 'onCompanion_of_onGamma_next u v ρ hu hv h hρ', 218),
    ('| 214–215, 218, 220 |', 'NL', 'connection_transfer u v ρ hu hv h hρ', 220),
    ('Γᵣ excluded at lines 139 to 142', 'NL', 'exfalso', 139), ('Γᵣ excluded at lines 139 to 142', 'NL', 'parity_one_ne_zero hz', 142),
    ('| 222–223 |', 'NL', '(topRight_cell_shares_iff_visit u v ρ hu hv huv h hρ c hc).mpr', 222),
    ('| 222–223 |', 'NL', 'Nat.lt_of_lt_of_eq Nat.zero_lt_one hx₁.symm', 223),
    ('| 101–190 |', 'NL', 'private theorem arcEntry_label_eq', 101), ('| 101–190 |', 'NL', '(Configuration.curve_equivalence _).symm hp', 190),
    ('| `arcEntry_label_eq` | 130–135 | 101–106 | 103–108 |', 'SF', 'lines 101-106, 109-130, 133-143, 146-159, 162-177 and 180-190'),
    ('| `arcEntry_label_eq` | 130–135 | 101–106 | 103–108 |', 'SF', 'at its lines 130-135, 138-159, 162-172, 175-188, 191-206 and 209-219'),
    ('| `arcEntry_label_eq` | 130–135 | 101–106 | 103–108 |', 'SF', '(lines 103-108 and 111-132)'),
    ('| `changeMask_of_sides_ne` | 138–159 | 109–130 | 111–132 |', 'SF', '(lines 103-108 and 111-132)'),
    ('| `onCompanion_of_onGamma_next` | 162–172 | 133–143 | — |', 'SF', '162-172'),
    ('| `component_cell_unvisited` | 175–188 | 146–159 | — |', 'SF', '175-188'),
    ('| `component_tile_agree` | 191–206 | 162–177 | — |', 'SF', '191-206'),
    ('| `connection_transfer` | 209–219 | 180–190 | — |', 'SF', '209-219'),
    ('By the subagent\'s text comparison (2026-12-09 23:10:50 GMT)', 'STP', 'Helper comparison, 23:10:50 UTC'),
    ('at 2026-12-09 23:05:27 GMT, before two docstring edits moved them down one line', 'STP',
     'Helper comparison (python3 -I /private/tmp/claude-501/s/287161708042/scratchpad/agv/compare_helpers.py, text only), 23:05:27 UTC'),
    ('at 2026-12-09 23:05:27 GMT, before two docstring edits moved them down one line', 'STP', 'new line 102'),
    ('Against the private lemma\'s proof (`ShortestGap.lean` lines 236 to 256): its lines 236 to 242', 'D3',
     '236:   -- δ = 1 at the south side of the prescribed cell'),
    ('Against the private lemma\'s proof (`ShortestGap.lean` lines 236 to 256): its lines 236 to 242', 'D3',
     '242:   have hconn := connection_transfer'),
    ('lines 213 to 220 here', 'NL', '-- (1)', 213), ('lines 213 to 220 here', 'NL', 'have hconn := connection_transfer', 220),
    ('Its lines 243 to 256 derive', 'D3', '243:   -- δ = 1 at ⟨y, b⟩'), ('Its lines 243 to 256 derive', 'D3', '256:   exact ⟨y, b, ⟨hmask, hy₁⟩'),
    ('(`Classical.byContradiction` at its line 252)', 'D3', '252:     apply Classical.byContradiction'),
    ('the new proof applies A instead (lines 222 and 223)', 'NL', '.mpr', 222),
    ('`hg` at line 218', 'NL', 'hq hg', 218),
    ('at line 154 in `component_cell_unvisited`', 'NL', 'apply Classical.byContradiction', 154),
    ('lines 210, 212, 214, 218 and 220', 'NL', '(hg : OnGamma (lapIter (u + ρ + 1) Parity.blank) ⟨c, Side.south⟩)', 210),
    ('lines 210, 212, 214, 218 and 220', 'NL', 'CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩ := by', 212),
    ('lines 210, 212, 214, 218 and 220', 'NL', '⟨c, Side.south⟩ = 1', 214),
    ('lines 210, 212, 214, 218 and 220', 'NL', 'hρ ⟨c, Side.south⟩ hq hg', 218),
    ('lines 210, 212, 214, 218 and 220', 'NL', 'hρ ⟨c, Side.south⟩ hq ⟨x, w⟩ hxq', 220),
    # section 6
    ('both gave `e58c1168060cfe94050ba23e1039c19567c979b5` (2026-12-10 00:15:16 GMT)', 'D2', 'e58c1168060cfe94050ba23e1039c19567c979b5'),
    ('both gave `e58c1168060cfe94050ba23e1039c19567c979b5` (2026-12-10 00:15:16 GMT)', 'CLK',
     'source displays (driver lines, run lines, blob identities): Thu Dec 10 00:15:16'),
    ('### 6.1 Section 6 of the earlier report, lines 752 to 755', 'BR4', '### 6.1 Section 6 of the earlier report, lines 752 to 755'),
    ('Lines 752 to 755 of', 'BR4', 'lines 752 to 755 of'),
    ('lines 16 and 52 of this milestone\'s record hold other sentences', 'REC', '1. Two public theorems at every admissible gap', 16),
    ('lines 16 and 52 of this milestone\'s record hold other sentences', 'REC', 'Add the fresh proof module or modules', 52),
    ('### 6.2 Section 7.3 of the earlier report, lines 915 to 916', 'BR4', '### 6.2 Section 7.3 of the earlier report, lines 915 to 916'),
    ('Lines 915 to 916 of the same report', 'BR4', '915 to 916'),
    ('it begins with the last word of line 914 and ends in line 916', 'P5D1',
     'and 2 refused shell runs (exit 2, classes `exists` and `marker`). The'),
    ('it begins with the last word of line 914 and ends in line 916', 'ER',
     "declaring a target name of the other module. The session's reading of the table", 916),
    ('which goes on in line 917', 'P5D1', 'gave the same counts (E3); its own sample of the checker'),
    ('which goes on in line 917', 'ER', 'gave the same counts (E3)', 917),
    ('lines 278 to 283 make the two C17 checker controls', 'CP', '# C17 (check part)', 278),
    ('lines 278 to 283 make the two C17 checker controls', 'CP', "join_blocks(parts), toolchain, src)", 283),
    ('which line 174 of the same file binds to the genuine stream, transcript and table', 'P5D1',
     'g = (genuine[STREAM], genuine[TRANSCRIPT], genuine[TABLE])'),
    ('(block 1 of `VisitCount`, block 6 of `ShortestGap`)', 'CP', '(block 1 of VisitCount, block 6 of', 278),
    ('lines 334 to 342 make the two C17 scan controls', 'CP', '# C17 (scan part)', 334),
    ('lines 334 to 342 make the two C17 scan controls', 'CP', "'\\nprivate theorem topRight_cell_shares_iff_onGamma_succ ', 1))", 342),
    ('and lines 334 to 342 make source scans', 'CP', '# C17 (scan part)', 334),
    ('W4 is stated at lines 52 to 56 and applied at lines 366 to 369', 'D3', '52:     W4 Each required target'),
    ('W4 is stated at lines 52 to 56 and applied at lines 366 to 369', 'D3', '56:        topRight_cell_not_shares_iff_onGamma_succ_succ'),
    ('W4 is stated at lines 52 to 56 and applied at lines 366 to 369', 'D3', '366:     # W4: the required targets.'),
    ('W4 is stated at lines 52 to 56 and applied at lines 366 to 369', 'D3', "369:             fail(f'W4: required target missing"),
    ('W10 is stated at lines 77 to 81 and applied at lines 468 to 487', 'D3', '77:     W10 The signatures file'),
    ('W10 is stated at lines 77 to 81 and applied at lines 468 to 487', 'D3', '81:        the first line of the file'),
    ('W10 is stated at lines 77 to 81 and applied at lines 468 to 487', 'D3', '468:     # W10: the signatures.'),
    ('W10 is stated at lines 77 to 81 and applied at lines 468 to 487', 'D3', '487:'),
    ('failing at lines 482 to 484', 'D3', '482:     if len(starts) != len(TARGETS):'),
    ('failing at lines 482 to 484', 'D3', "484:              f'{[line[:80] for _, line in starts]!r}')"),
    ('`03fbbf55c8412493a1f5cd8e5f5b2f2f456f9122` and `ddc5353fcbe3d184bfb3a754350baa31ee37787f`', 'D2',
     '03fbbf55c8412493a1f5cd8e5f5b2f2f456f9122'),
    ('`03fbbf55c8412493a1f5cd8e5f5b2f2f456f9122` and `ddc5353fcbe3d184bfb3a754350baa31ee37787f`', 'D2',
     'ddc5353fcbe3d184bfb3a754350baa31ee37787f'),
    ('`git rev-parse`, 2026-12-10 00:15:16 GMT:', 'CLK', 'source displays (driver lines, run lines, blob identities): Thu Dec 10 00:15:16'),
    ('whose W4 loop (lines 366 to 369) runs before W10 (from line 468)', 'D3', '468:     # W10: the signatures.'),
    ('its two mutation controls each changing one line of the export (item D4)', 'SF', 'one line of the export changed'),
    ('refused each with exit status 1', 'T1', 'C17i_a | exit 1 | first diagnostic line: W4: required target missing'),
    ('Its W4 loop (lines 360 to 363)', 'T5', '360:    # W4: the required targets.'),
    ('Its W4 loop (lines 360 to 363)', 'T5', "363-            fail(f'W4: required target missing from the audit"),
    # section 7.1
    ('| 23:05:12–23:05:14 |', 'CLK', 'dev compile 1 of VisitCriterion start: Wed Dec  9 23:05:12'),
    ('| 23:05:12–23:05:14 |', 'CLK', 'step 2 dev compile 1 end: Wed Dec  9 23:05:14'),
    ('| 23:06:09–23:06:12 | `Build completed successfully (185 jobs).`; the module built (2.7s) |', 'CLK',
     'final lake build VisitCriterion start: Wed Dec  9 23:06:09'),
    ('| 23:06:09–23:06:12 | `Build completed successfully (185 jobs).`; the module built (2.7s) |', 'BVC',
     'Built TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion (2.7s)'),
    ('| 23:06:09–23:06:12 | `Build completed successfully (185 jobs).`; the module built (2.7s) |', 'BVC',
     'Build completed successfully (185 jobs).'),
    ('| 23:06:09–23:06:12 | `Build completed successfully (185 jobs).`; the module built (2.7s) |', 'BVC',
     'exit status: 0 ; end (date -u): Wed Dec  9 23:06:12'),
    ('| 23:09:08–23:09:11 |', 'CLK', 'final lake env lean VisitCriterion start: Wed Dec  9 23:09:08'),
    ('| 23:09:08–23:09:11 |', 'CLK', 'final lake env lean VisitCriterion end: Wed Dec  9 23:09:11'),
    ('| 23:10:44–23:10:46 |', 'CLK', 'dev compile 1 of NextLapSharing start: Wed Dec  9 23:10:44'),
    ('| 23:10:44–23:10:46 |', 'CLK', 'step 3 dev compile 1 end: Wed Dec  9 23:10:46'),
    ('| 23:10:59–23:11:00 | `Build completed successfully (186 jobs).`; the module built (903ms) |', 'CLK',
     'final lake build NextLapSharing start: Wed Dec  9 23:10:59'),
    ('| 23:10:59–23:11:00 | `Build completed successfully (186 jobs).`; the module built (903ms) |', 'BNL',
     'Built TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing (903ms)'),
    ('| 23:10:59–23:11:00 | `Build completed successfully (186 jobs).`; the module built (903ms) |', 'BNL',
     'Build completed successfully (186 jobs).'),
    ('| 23:10:59–23:11:00 | `Build completed successfully (186 jobs).`; the module built (903ms) |', 'BNL',
     'exit status: 0 ; end (date -u): Wed Dec  9 23:11:00'),
    ('| 23:11:42 |', 'CLK', 'final lake env lean NextLapSharing end: Wed Dec  9 23:11:42'),
    ('| 23:11:58 | `Build completed successfully (35 jobs).` only |', 'CLK', 'step 4 repository lake build start: Wed Dec  9 23:11:58'),
    ('| 23:11:58 | `Build completed successfully (35 jobs).` only |', 'T5', 'build_repository.txt: lines 2, warning/error lines 0'),
    ('| 3 | `lake build`, of record | 23:57:03 |', 'RBLD', '23:57:03'),
    ('| 3 | `lake build`, of record | 23:57:03 |', 'T4', 'build: 1 lines; last: Build completed successfully (35 jobs).'),
    ('each exited 0, no output line holds warning or error', 'T5', 'build_VisitCriterion.txt: lines 206, warning/error lines 0'),
    ('each exited 0, no output line holds warning or error', 'T5', 'lean_NextLapSharing.txt: lines 4, warning/error lines 0'),
    ('the root module file `TurmiteLean.lean` (31 lines)', 'T2', 'TurmiteLean.lean: lines 31; lines naming Highways: 0'),
    ('(the subagent\'s count, 2026-12-10 00:18:58 GMT)', 'CLK', 'facts 2 (root imports, no evaluation commands in my scratch Lean files): Thu Dec 10 00:18:58'),
    ('for the two new modules these are the module files of the subagent\'s Phase 1 (2026-12-09 23:06:12 GMT and '
     '2026-12-09 23:11:00 GMT)', 'SF', 'are of 23:06:12 (VisitCriterion) and 23:11:00 (NextLapSharing), your Phase 1'),
    ('(output lines 201 and 205)', 'SF', 'REPLAYED both modules (lines 201 and 205 of its output'),
    ('(output lines 201 and 205)', 'RAGV', 'Replayed TurmiteLean.Highways.PlateauAllGapSharing.VisitCriterion', 201),
    ('(output lines 201 and 205)', 'RAGV', 'Replayed TurmiteLean.Highways.PlateauAllGapSharing.NextLapSharing', 205),
    ('(lines 213 and 217)', 'RAGV', 'Compiled TurmiteLean/Highways/PlateauAllGapSharing/NextLapSharing.lean', 213),
    ('(lines 213 and 217)', 'RAGV', 'Compiled TurmiteLean/Highways/PlateauAllGapSharing/VisitCriterion.lean', 217),
    # section 7.2
    ('`targets_fixed.lean` (69 lines, sha256 `caedc5342fcecd133576b61e38788f1235a3f955e8131fa966db24d4d1922a2a`;', 'SF',
     'targets_fixed.lean (69 lines, 4,959 bytes, sha256 caedc5342fcecd133576b61e38788f1235a3f955e8131fa966db24d4d1922a2a'),
    ('elaborated at 2026-12-09 22:45:56–22:46:00 GMT and again, with exit 0 and the same output, at 2026-12-09 '
     '22:52:27–22:52:32 GMT', 'SF', 'elaborated again 22:52:27-22:52:32, exit 0, the same output bytes'),
    ('elaborated at 2026-12-09 22:45:56–22:46:00 GMT', 'SF', '(22:45:56-22:46:00 by the stamps of the call'),
    ('first wrote `VisitCriterion.lean` at 2026-12-09 23:05:07 GMT (item B1)', 'SF', 'your first write of VisitCriterion.lean is stamped 23:05:07'),
    ('(2026-12-09 22:50:12–22:50:16 GMT, exit 0)', 'SF', 'PRE-CHECK 22:50:12-22:50:16'),
    ('(2026-12-09 23:23:45–23:23:49 GMT) failed with 94 error lines', 'SF', 'FIRST RUN 23:23:45-23:23:49: exit 1, 94 error'),
    ('at 2026-12-09 23:35:04–23:35:07 GMT', 'CLK', 'signatures (lake env lean TheoremStatements.lean) start: Wed Dec  9 23:35:04'),
    ('at 2026-12-09 23:35:04–23:35:07 GMT', 'CLK', 'Phase 2 step 1 signatures end: Wed Dec  9 23:35:07'),
    ('The subagent\'s eighteen examples', 'T1', 'example lines 18'),
    ('The first run (2026-12-09 23:14:40–23:14:43 GMT) failed with five `dependsOnNoncomputable` errors', 'CLK',
     'step 5 conform run 1 start: Wed Dec  9 23:14:40'),
    ('The first run (2026-12-09 23:14:40–23:14:43 GMT) failed with five `dependsOnNoncomputable` errors', 'CLK',
     'step 5 conform run 1 end: Wed Dec  9 23:14:43'),
    ('The first run (2026-12-09 23:14:40–23:14:43 GMT) failed with five `dependsOnNoncomputable` errors', 'FAI',
     'five errors lean.dependsOnNoncomputable at lines 18, 20, 22, 24, 26'),
    ('(2026-12-09 23:15:16–23:15:20 GMT), exited 0 with both axiom lists', 'T4',
     "'TurmiteLean.Highways.PlateauAllGapSharing.topRight_cell_shares_of_onGamma_succ' depends on axioms: [propext,"),
    ('by the subagent\'s script (2026-12-09 23:15:31 GMT)', 'STP', 'Signature comparison (python3 -I, text only), 23:15:31 UTC'),
    ('three `#check` forms of each theorem', 'T1', '#check lines 6'),
    # section 7.3
    ('by 33 asserted replacements, 99 applications in all (2026-12-09 23:34:56 GMT)', 'T1', 'driver_replacements.txt: data lines 33'),
    ('by 33 asserted replacements, 99 applications in all (2026-12-09 23:34:56 GMT)', 'T1', 'applications in all: 39'),
    ('by 33 asserted replacements, 99 applications in all (2026-12-09 23:34:56 GMT)', 'CLK',
     'Phase 2 step 1 make_driver write: Wed Dec  9 23:34:56'),
    ('The run of record (2026-12-09 23:56:38–23:56:46 GMT) exited 0', 'SF', 'run 7 23:56:38-23:56:46'),
    ('Its inventory is 14 theorems, 2 public, 9 private and 3 generated under private names; 5 in `VisitCriterion`, 9 in '
     '`NextLapSharing`', 'RAGV', 'Kernel dependency audit passed for 14 plateau all-gap-sharing declarations: 2 public '
     'theorems, 9 private declarations, 3 generated auxiliaries.'),
    ('Its inventory is 14 theorems, 2 public, 9 private and 3 generated under private names; 5 in `VisitCriterion`, 9 in '
     '`NextLapSharing`', 'RAGV', 'Declarations by defining module: NextLapSharing 9, VisitCriterion 5.'),
    ('(trailer `end 14 41 2579`)', 'IDS', 'end 14 41 2579'),
    ('the two modules and two driver files pass (the run of record\'s output, line 218)', 'RAGV',
     'Proof-source scan passed for 2 plateau all-gap-sharing Lean modules and 2 driver files.', 218),
    ('are 44 invocations', 'T1', 'results.txt verdicts: as required 44, not 0'),
    ('| 30 runs of the checker on copies of the development outputs | 27 to fail', 'SF', '30 checker rows (27 with exit 1'),
    ('| 12 runs of the source scan | 7 to fail;', 'SF', '12 scan rows (7 with exit 1; C13, C14g, C17s_a, C17s_b and C18 with exit 0)'),
    ('| 2 runs of the shell driver into a refused destination | refusal with exit 2', 'SF',
     '2 shell rows (each exit 2, classes `exists` and `marker`)'),
    ('C23 (a usage error) to exit 2', 'SF', 'C23, the usage error, with exit 2'),
    ('a listing taken before them equals those taken after', 'T5', 'C15 before = after'),
    ('behaved as wanted in 68 of 71 cases', 'SF', '71 cases, 68 as wanted'),
    # section 7.4
    ('(2026-12-09 23:24:37–23:27:15 GMT;', 'SF', 'START 23:24:37, END 23:27:15'),
    ("the fresh build's exit codes all 0; of the chain's ten labelled runs, six ended with status 0", 'ADD',
     "the fresh serial build's exit codes are all 0; the chain's log holds ten labelled runs, of which six ended with "
     "status 0"),
    ('Its isolated snapshot of 185 modules, the two new ones and 183 of the import closure', 'SF',
     'Snapshot: 185 modules — the two new modules and 183 others of the import closure of NextLapSharing'),
    ('built serially from fresh in 135.9 s; its inventory from the fresh objects is 14 theorems, all export roots', 'SF',
     'Fresh serial build: 185 modules, 135.9 s'),
    ('built serially from fresh in 135.9 s; its inventory from the fresh objects is 14 theorems, all export roots', 'SF',
     'All 14 are export roots.'),
    ('wrote 26,381,781 bytes (sha256 `e7974f146523738cb24a7a74382ade88f1e1047dd9539c39536a14f76210da8b`), exactly the '
     'closure of the 14 roots', 'SF', '26,381,781 bytes, 479,018 lines, 450,121 expression records, sha256 '
     'e7974f146523738cb24a7a74382ade88f1e1047dd9539c39536a14f76210da8b'),
    ('printed `Checked 3518 declarations with no errors` (exit 0), and the reviewed comparator matched the 3,518 records',
     'SF', '"Checked 3518 declarations with no errors", exit 0'),
    ('printed `Checked 3518 declarations with no errors` (exit 0), and the reviewed comparator matched the 3,518 records',
     'SF', 'Matched 3518 declaration records'),
    ('fixtures exited 0, 101 and 1; a mutation of each public theorem, given its own statement as its body, exited 101',
     'SF', 'valid fixture exit 0 ("Checked 4 declarations with no errors"); ill-typed fixture exit 101; forbidden-axiom '
     'fixture exit 1'),
    ('fixtures exited 0, 101 and 1; a mutation of each public theorem, given its own statement as its body, exited 101',
     'SF', 'each rejected with exit 101'),
    ('hold the same 14 names', 'SF', '14 each, equal as sets'),
    ('5 of 5 and 9 of 9, though the files differ as bytes (item D7)', 'SF',
     'VisitCriterion 5 of 5 constants and NextLapSharing 9 of 9 identical'),
    ('(`subagent/phase1/inventory_out_2.txt`, last modified at 2026-12-09 23:16:05 GMT)', 'SF',
     'inventory_out_2.txt, 9,328 bytes, last modified 23:16:05'),
    ('(`subagent/phase1/inventory_out_2.txt`, last modified at 2026-12-09 23:16:05 GMT)', 'CLK',
     'step 6 inventory run 2 end: Wed Dec  9 23:16:05'),
    ('The subagent\'s logs name no closed module', 'P5D1', '== G19: lines of my logs naming a closed module'),
    # section 7.5
    ('| 23:50:18–23:53:59 | 0 | `verify_parity: PASS` | 1,182 |', 'SF', 'run 1 23:50:18-23:53:59'),
    ('| 23:50:18–23:53:59 | 0 | `verify_parity: PASS` | 1,182 |', 'T4', 'parity: 1182 lines; last: verify_parity: PASS'),
    ('| 23:54:54–23:55:05 | 0 | `verify_plateau_slide_failure: PASS` | 308 |', 'SF', 'run 2 23:54:54-23:55:05'),
    ('| 23:54:54–23:55:05 | 0 | `verify_plateau_slide_failure: PASS` | 308 |', 'T4', 'f2f3: 308 lines; last: verify_plateau_slide_failure: PASS'),
    ('| 23:55:25–23:55:32 | 0 | `verify_plateau_top_right_cell: PASS` | 200 |', 'SF', 'run 3 23:55:25-23:55:32'),
    ('| 23:55:25–23:55:32 | 0 | `verify_plateau_top_right_cell: PASS` | 200 |', 'T4', 'trc: 200 lines; last: verify_plateau_top_right_cell: PASS'),
    ('| 23:55:42–23:55:49 | 0 | `verify_plateau_lower_row_separation: PASS` | 206 |', 'SF', 'run 4 23:55:42-23:55:49'),
    ('| 23:55:42–23:55:49 | 0 | `verify_plateau_lower_row_separation: PASS` | 206 |', 'T4', 'lrs: 206 lines; last: verify_plateau_lower_row_separation: PASS'),
    ('| 23:55:59–23:56:09 | 0 | `verify_plateau_south_support_side: PASS` | 219 |', 'SF', 'run 5 23:55:59-23:56:09'),
    ('| 23:55:59–23:56:09 | 0 | `verify_plateau_south_support_side: PASS` | 219 |', 'T4', 'sss: 219 lines; last: verify_plateau_south_support_side: PASS'),
    ('| 23:56:20–23:56:27 | 0 | `verify_plateau_first_contact_visit_count: PASS` | 263 |', 'SF', 'run 6 23:56:20-23:56:27'),
    ('| 23:56:20–23:56:27 | 0 | `verify_plateau_first_contact_visit_count: PASS` | 263 |', 'T4', 'fcv: 263 lines; last: verify_plateau_first_contact_visit_count: PASS'),
    ('By the subagent\'s comparisons (2026-12-09 23:54:20 to 23:56:34 GMT)', 'CLK', 'Phase 3 step 3 run 1 comparisons: Wed Dec  9 23:54:20'),
    ('By the subagent\'s comparisons (2026-12-09 23:54:20 to 23:56:34 GMT)', 'CLK', 'run 6 notice received, comparisons: Wed Dec  9 23:56:34'),
    ('the 39 outputs are byte-identical', 'SF', '39 of 39 files identical to their blobs at 0a9680af'),
    ('(2026-12-09 23:47:21–23:47:31 GMT, item F6)', 'SF', 'run once (23:47:21-23:47:31)'),
    ('then byte copies of the eight new files', 'SF', 'byte copies of the eight new files'),
    ('(also by the subagent\'s check, 2026-12-09 23:49:57 GMT)', 'CLK', 'Phase 3 step 0 freshness: Wed Dec  9 23:49:57'),
    ('(also by the subagent\'s check, 2026-12-09 23:49:57 GMT)', 'FRESH', 'm2_all_gap_sharing_parity_outputs: No such file or directory'),
    ('(32 `Replayed` lines, no `Built` line; item F1)', 'SF', 'Lake\'s job lines in it: 32 "Replayed", none "Built"'),
    ('258 `Compiled` lines', 'SF', '258 `Compiled` lines'),
    ('only its fourteen outputs and the six tracked `scripts/*/TheoremStatements.lean`', 'SF',
     '20 files outside .git and .lake were written: the 14 outputs and the six tracked scripts/*/TheoremStatements.lean'),
    # section 8
    ('(2026-12-09 22:43:20–22:43:27 GMT, item A3)', 'SF', 'Baseline lists written 22:43:20 to 22:43:27'),
    ('the 10,354 tracked files of the 115 evidence and archive directories under `docs`; and the author\'s 1,514 untracked',
     'SF', '115 evidence and archive directories under docs with 10,354 tracked files; the author\'s 1,514 untracked files'),
    ('the 11,095 tracked files, 830 Lean sources and 1,321 paths under `docs/m6_*` among them', 'SF',
     '11,095 tracked paths at that commit, of them 830 ending in .lean and 1,321 under docs/m6_*'),
    ('on 2026-12-09 at 22:49:14, 23:22:36, 23:45:55 and 23:59:16 GMT', 'SF', 'before your launch (22:49:14) 18 entries'),
    ('on 2026-12-09 at 22:49:14, 23:22:36, 23:45:55 and 23:59:16 GMT', 'SF', 'after Phase 1 (23:22:36) 19'),
    ('on 2026-12-09 at 22:49:14, 23:22:36, 23:45:55 and 23:59:16 GMT', 'SF', 'after Phase 2 (23:45:55) 20; after Phase 3 (23:59:16) 20'),
    ('and on 2026-12-10 at 01:18:02 GMT', 'ADD', 'State check after Phase 4, 2026-12-10 01:18:02: 20 status entries'),
    ('with 18, 19, 20, 20 and 20 status entries (items G and G\')', 'SF', 'before your launch (22:49:14) 18 entries'),
    ('with 18, 19, 20, 20 and 20 status entries (items G and G\')', 'ADD', '01:18:02: 20 status entries'),
    ('at 2026-12-09 23:16:45–23:16:50 GMT', 'CLK', 'step 8 shasum -c start: Wed Dec  9 23:16:45'),
    ('at 2026-12-09 23:16:45–23:16:50 GMT', 'CLK', 'step 8 shasum -c end: Wed Dec  9 23:16:50'),
    ('begun at 2026-12-09 23:42:15 GMT', 'CLK', 'Phase 2 step 5 state check start: Wed Dec  9 23:42:15'),
    ('and 2026-12-09 23:57:20 GMT', 'CLK', 'step 9 state check: Wed Dec  9 23:57:20'),
    ('each printed 11,095 lines ending in `: OK` and no other line', 'T5', 'tracked_check_p3.txt: 11095 11095 0'),
    ('each printed 11,095 lines ending in `: OK` and no other line', 'T5', 'tracked_check.txt: 11095 11095 0'),
    ('each printed 11,095 lines ending in `: OK` and no other line', 'T5', 'tracked_check_p2.txt: 11095 11095 0'),
    ('its state checks of 2026-12-10 01:15:27 GMT and 01:33:06 GMT found the 20 status entries unchanged', 'CLK',
     'Phase 4 step 5 state check (read-only): Thu Dec 10 01:15:27'),
    ('its state checks of 2026-12-10 01:15:27 GMT and 01:33:06 GMT found the 20 status entries unchanged', 'CLK',
     'Phase 5 step 0 preflight (read-only): Thu Dec 10 01:33:06'),
    ('its state checks of 2026-12-10 01:15:27 GMT and 01:33:06 GMT found the 20 status entries unchanged', 'P5PRE',
     'status_p5_step0.txt): 20; identical'),
    # section 9
    ('(items A2 to A4; the record\'s header, line 9, records its reading of `AGENTS.md`)', 'REC',
     'In the same command it read `AGENTS.md` whole', 9),
    ('| logged 2026-12-09 23:01:02 | possible breach of the path rule: a step-log entry named fourteen files', 'CND',
     'clock reading of the step: 2026-12-09 23:01:02 UTC] My step-1 entry in steps_log.txt named fourteen files'),
    ('| 2026-12-09 23:02:47–23:02:55 |', 'CLK', 'step 2 probe_modules start: Wed Dec  9 23:02:47'),
    ('| 2026-12-09 23:02:47–23:02:55 |', 'CLK', 'step 2 probe_modules end: Wed Dec  9 23:02:55'),
    ('so the command ended with exit status 1; the probe exited 0', 'FAI', 'exited 0; the composite Bash command reported exit code 1'),
    ('(error-flagged in the session\'s audit, stamp 23:02:47)', 'SF', '(Bash commands, 23:02:47 and 23:15:16)'),
    ('| logged 2026-12-09 23:06:00 |', 'CLK', 'breach logged (rule 2): Wed Dec  9 23:06:00'),
    ('| 2026-12-09 23:14:40–23:14:43 | the first conformance run failed with five', 'FAI', '[2026-12-09 23:14:40-23:14:43 UTC, clock.txt] FAILED: conformance run 1'),
    ('| 2026-12-09 23:15:16–23:15:20 | the second conformance run', 'FAI', '[2026-12-09 23:15:16-23:15:20 UTC, clock.txt] Not a failure'),
    ("the second conformance run's command ended with exit status 1 from a final `grep -c` finding no line; Lean exited 0",
     'FAI', "Lean's own exit status, written into that output file, is 0"),
    ('(error-flagged, stamp 23:15:16)', 'SF', '(Bash commands, 23:02:47 and 23:15:16)'),
    ('| 2026-12-09 23:15:44–23:15:48 |', 'FAI', '[2026-12-09 23:15:44-23:15:48 UTC, clock.txt] FAILED: inventory run 1'),
    ('| logged 2026-12-09 23:17:54 |', 'CLK', 'final log entries: Wed Dec  9 23:17:54'),
    ('| logged 2026-12-09 23:21:05 | breach of the reading list: the step-0 command of 22:56:25', 'CLK', 'rule-8 breach logged: Wed Dec  9 23:21:05'),
    ('| logged 2026-12-09 23:21:05 | breach of the reading list: the step-0 command of 22:56:25', 'CND', 'My step-0 command of 22:56:25 UTC read'),
    ('| 2 | 2026-12-09 23:29:51; logged 2026-12-10 01:16:08 |', 'STP', 'python3 --version: Python 3.13.12'),
    ('| 2 | 2026-12-09 23:29:51; logged 2026-12-10 01:16:08 |', 'CLK', 'Phase 2 step 0 preflight: Wed Dec  9 23:29:51'),
    ('| 2 | 2026-12-09 23:29:51; logged 2026-12-10 01:16:08 |', 'CLK',
     'Possible rule-3 breach of Phase 2 logged (python3 without -I): Thu Dec 10 01:16:08'),
    ('| 2 | 2026-12-09 23:29:51; logged 2026-12-10 01:16:08 |', 'SF', '`python3 --version` (23:29:51)'),
    ('| 2026-12-09 23:35:20 | a loop of `diff` commands failed, zsh not splitting a parameter; its 8 lines are kept', 'FAI',
     'The 8 lines it wrote stay in'),
    ('| 2026-12-09 23:35:20 | a loop of `diff` commands failed, zsh not splitting a parameter; its 8 lines are kept', 'FAI',
     '[2026-12-09 23:35:20 UTC, clock.txt] FAILED (Phase 2, step 1)'),
    ('| logged as 2026-12-09 23:36:22 |', 'FAI', '[2026-12-09 23:36:22 UTC] Not a failure'),
    ('a summary command after the development run ended with exit status 1 from a final `grep -c`', 'FAI',
     'the summary command after development run 1 showed exit code 1'),
    ('the session\'s audit the command\'s stamp, 23:39:35', 'SF', 'ONE error-flagged result (a Bash command, 23:39:35)'),
    ('| logged 2026-12-09 23:43:26 |', 'CLK', 'Phase 2 end-of-phase log entries: Wed Dec  9 23:43:26'),
    ('| logged 2026-12-09 23:43:34 |', 'CLK', 'Phase 2 conduct correction logged: Wed Dec  9 23:43:34'),
    ('next clock 2026-12-09 23:54:05', 'CLK', 'rule-2 breaches of Phase 3 logged (both entries were written by Edit during the wait; this is the first command after the notice): Wed Dec  9 23:54:05'),
    ('(error-flagged, stamp 23:53:45)', 'SF', 'ONE error-flagged result (an Edit on your conduct file, 23:53:45)'),
    ('50 such Read calls by the session\'s count (item F5), about 50 by the subagent\'s log', 'SF',
     'the session\'s count from the record is 50'),
    ('50 such Read calls by the session\'s count (item F5), about 50 by the subagent\'s log', 'CND', 'about 50 Reads of my own file'),
    ('| logged 2026-12-09 23:57:54 |', 'CLK', 'Phase 3 conduct correction logged: Wed Dec  9 23:57:54'),
    ('| 2026-12-10 00:35:50 |', 'CLK', 'CONTEXT COMPACTED, logged at once (rule 14): Thu Dec 10 00:35:50'),
    ('(the session\'s record stamp 2026-12-10 00:35:02, item H\')', 'ADD', 'ONE compaction mark, stamped 2026-12-10T00:35:02.541Z'),
    ('re-read (2026-12-10 00:38:43)', 'CLK', 'the Phase 4 brief in full (362 lines), with the Read tool: Thu Dec 10 00:38:43'),
    ('| logged 2026-12-10 00:39:26 and 00:50:03 |', 'CLK', 'Possible rule-1 breaches found on review after the compaction, logged: Thu Dec 10 00:39:26'),
    ('| logged 2026-12-10 00:39:26 and 00:50:03 |', 'CLK', 'Possible rule-1 breach of 00:48:47 logged: Thu Dec 10 00:50:03'),
    ('five commands (2026-12-10 00:15:04, 00:15:16, 00:15:47, 00:18:58, 00:48:47)', 'CND', '(1) the command of 00:15:04 UTC 2026-12-10'),
    ('five commands (2026-12-10 00:15:04, 00:15:16, 00:15:47, 00:18:58, 00:48:47)', 'CND', '(3) the command of 00:15:47'),
    ('five commands (2026-12-10 00:15:04, 00:15:16, 00:15:47, 00:18:58, 00:48:47)', 'CND', '(4) the command of 00:18:58'),
    ('five commands (2026-12-10 00:15:04, 00:15:16, 00:15:47, 00:18:58, 00:48:47)', 'CND', 'the command of 00:48:47 UTC 2026-12-10'),
    ('the one of 00:15:16 also naming git objects', 'CND', '(2) the command of 00:15:16 named git objects'),
    ('| 4 | logged 2026-12-10 01:10:20 | breach of the one-call rule: one message held two Edit calls', 'CLK',
     'BREACH of rule 2 logged (two Edit calls in one message): Thu Dec 10 01:10:20'),
    ('| messages with more than one tool call, the subagent\'s review | 1 | 0 | 2 | 1 | 0 |', 'CND',
     'Counts at the end of Phase 1 (my own review of my calls): messages with more than one tool call: 1'),
    ('| messages with more than one tool call, the subagent\'s review | 1 | 0 | 2 | 1 | 0 |', 'CND',
     'Counts for Phase 2 (my own review of my calls, 33 tool calls before this entry): messages with more than one tool call: 0'),
    ('| messages with more than one tool call, the subagent\'s review | 1 | 0 | 2 | 1 | 0 |', 'CND',
     'Counts for Phase 3 (my own review of my calls, at the end of the phase): messages with more than one tool call: 2'),
    ('| messages with more than one tool call, the subagent\'s review | 1 | 0 | 2 | 1 | 0 |', 'CND',
     'Phase 4 count of messages with more than one tool call: 1'),
    ('| messages with more than one tool call, the subagent\'s review | 1 | 0 | 2 | 1 | 0 |', 'CND',
     'Phase 5 counts up to the generation of the second version (my own review of my calls): messages with more than '
     'one tool call 0'),
    ('| the same, the session\'s audits (items H and H\') | 1 | 0 | 2 | 1 | — |', 'SF', 'ONE message with two Edit calls'),
    ('| the same, the session\'s audits (items H and H\') | 1 | 0 | 2 | 1 | — |', 'SF', 'TWO messages with two Read calls each'),
    ('| the same, the session\'s audits (items H and H\') | 1 | 0 | 2 | 1 | — |', 'ADD', 'messages with more than one tool call 1'),
    ('| commands with a second `cd`, the subagent\'s review | 0 | 0 | 0 | 0 | 0 |', 'CND', 'Commands with a second cd: 0'),
    ('| commands with a second `cd`, the subagent\'s review | 0 | 0 | 0 | 0 | 0 |', 'CND', 'commands with a second cd 0'),
    ('| the same, the session\'s audits (items H and H\') | 0 | 0 | 0 | 0 | — |', 'SF', 'none with a second cd'),
    ('| the same, the session\'s audits (items H and H\') | 0 | 0 | 0 | 0 | — |', 'ADD', 'commands with a second cd 0'),
    ('| commands naming a repository path in relative form, the subagent\'s review | 0 | 0 | 13 | 2 | 0 |', 'CND',
     'Commands with a relative repository path: 0'),
    ('| commands naming a repository path in relative form, the subagent\'s review | 0 | 0 | 13 | 2 | 0 |', 'CND',
     'commands with a relative repository path 0'),
    ('| the same, the session\'s audits (items H and H\') | 0 | 0 | 13 | 2 | — |', 'SF', '13 commands name a repository path in relative form'),
    ('| the same, the session\'s audits (items H and H\') | 0 | 0 | 13 | 2 | — |', 'ADD', 'commands naming a repository path in relative form 2'),
    ('six comparison commands (2026-12-09 23:54:20 to 23:56:34)', 'SF', '(23:54:20, 23:55:19, 23:55:38, 23:55:56, 23:56:15, 23:56:34'),
    ('The two of Phase 4 are those of 2026-12-10 00:15:16 and 00:15:47 above', 'CND', '(2) the command of 00:15:16'),
    ('the same two by the session\'s audit (item H\')', 'ADD', 'those of 2026-12-10 00:15:16 and 00:15:47'),
    ('holds 19 items (items J and J\')', 'ADD', "The session's failures list has 19 items now"),
    ('lines 236 to 256 of `ShortestGap.lean`, the private lemma\'s proof (item K\')', 'ADD',
     'lines 236 to 256 of the accepted ShortestGap.lean'),
    ('the only `Built` lines are those of the new modules', 'P5F1', 'build_VisitCriterion.txt: lines with Built 1'),
    ('the only `Built` lines are those of the new modules', 'P5F1', 'build_NextLapSharing.txt: lines with Built 1'),
    ('the 185-module snapshot (item D1)', 'SF', 'Snapshot: 185 modules'),
    ('the export\'s 3,518 declarations (item D3)', 'SF', 'Checked 3518 declarations with'),
    ('(258 `Compiled` lines in run 1, item F1,', 'SF', '258 `Compiled` lines'),
    ('The subagent\'s scan of the two modules (2026-12-09 23:16:17 GMT)', 'CLK', 'step 7 scan start: Wed Dec  9 23:16:17'),
    ('five lines with a tactic word, `rfl` once in each module and `omega` once and twice', 'T2', 'line 116: rfl | exact hne rfl'),
    ('five lines with a tactic word, `rfl` once in each module and `omega` once and twice', 'T2', 'line 177: omega | exact ih (by omega)'),
    ('Its scratch Lean files hold no `#eval` or `#reduce` (its count, 2026-12-10 00:18:58 GMT)', 'T2',
     'conform_2.lean: lines with #eval or #reduce: 0'),
    ('three scratch copies of its checker sample', 'SF', 'Three scratch copies written by the run of its sample'),
    ('It audits only the 14 constants of the two new modules', 'RAGV',
     'Kernel dependency audit passed for 14 plateau all-gap-sharing declarations'),
    ('(GMT, 2026-12-09)', 'CLK', 'Wed Dec  9'),
    # section 10
    ('on 2026-12-10 at 01:34:19 GMT', 'CLK', 'Phase 5 step 1 displays for G7, G8, G17 and G19 (read-only): Thu Dec 10 01:34:19'),
    ('(line 21 of `scripts/verify_parity.sh`)', 'P5D1', '21:#     EVIDENCE=docs/<milestone>_evidence sh scripts/verify_parity.sh'),
]

NUM = re.compile(r'(?<![A-Za-z_\d])\d[\d,.:–\-]*\d(?![A-Za-z_\d])|(?<![A-Za-z_\d.,:–\-])\d(?![A-Za-z_\d])')
EXEMPT = re.compile(r'(?:sections?|Phases?|Phase|and|to|section) $')


def exempt_reason(seg, masked, a, b, token):
    """Numbers that are labels or constants of a mathematical expression, not figures."""
    if seg.startswith('#'):
        return 'heading number'
    if seg.startswith('|') and seg.split('|')[1].strip() == token:
        return 'table row label (phase, run or index)'
    before = masked[max(0, a - 9):a]
    if re.search(r'run $', before):
        return 'run label'
    if re.search(r'Addendum $', before):
        return 'name'
    if re.search(r'Section $', before):
        return 'section reference'
    if token == '1' and re.search(r'difference $', masked[max(0, a - 12):a]):
        return 'constant of a mathematical expression'
    if token in ('0', '1') and re.search(r'(?:[=≤≥<>+−]|count|row ≥) ?$', masked[max(0, a - 8):a]):
        return 'constant of a mathematical expression'
    return None


def read(path):
    with open(path, encoding='utf-8') as handle:
        return handle.read()


def squash(text):
    return ' '.join(text.split())


def joined_text(lines):
    out, para, fence = [], [], False
    for line in lines:
        if line.startswith('```'):
            fence = not fence
            out.append(' '.join(para))
            para = []
            continue
        if fence or line.startswith('>'):
            continue
        if not line.strip() or line.startswith('|') or line.startswith('#'):
            out.append(' '.join(para))
            para = []
            out.append(line.strip())
            continue
        para.append(line.strip())
    out.append(' '.join(para))
    return [squash(s) for s in out if s.strip()]


def main(text_path, out_path):
    segs = joined_text(read(text_path).split('\n'))
    whole = '\n'.join(segs)
    report, failures = [], 0
    cache = {}
    for entry in E:
        fragment, key, needle = entry[0], entry[1], entry[2]
        line_no = entry[3] if len(entry) > 3 else None
        frag_ok = squash(fragment) in whole
        if key not in cache:
            lines = read(SRC[key]).split('\n')
            if key in WINDOWS:
                lo, hi = WINDOWS[key]
                lines = [line if lo <= k <= hi else '' for k, line in enumerate(lines, 1)]
            cache[key] = lines
        lines = cache[key]
        if line_no is not None:
            src_line = lines[line_no - 1] if 0 < line_no <= len(lines) else ''
            ok = squash(needle) in squash(src_line)
            where = f'{SRC[key]} line {line_no}: {src_line.strip()[:110]}'
        else:
            flat = squash('\n'.join(lines))
            ok = squash(needle) in flat
            hit = next((k for k, line in enumerate(lines, 1) if squash(needle)[:40] in squash(line)), None)
            where = f'{SRC[key]}' + (f' line {hit}: {lines[hit - 1].strip()[:110]}' if hit else ' (needle spans lines)')
        good = frag_ok and ok
        failures += 0 if good else 1
        report.append(f'{"OK  " if good else "FAIL"} «{fragment[:100]}»\n     source {where}'
                      + ('' if frag_ok else '\n     FRAGMENT NOT IN TEXT') + ('' if ok else f'\n     NEEDLE NOT FOUND: {needle[:100]}'))
    covered_total, uncovered, exempt = 0, [], []
    frags = [squash(e[0]) for e in E]
    for seg in segs:
        masked = re.sub(r'`[^`]*`', lambda m: ' ' * len(m.group(0)), seg)
        masked = re.sub(r'«[^«»]*»\[[^\]]*\]', lambda m: ' ' * len(m.group(0)), masked)
        spans = []
        for frag in frags:
            start = seg.find(frag)
            while start >= 0:
                spans.append((start, start + len(frag)))
                start = seg.find(frag, start + 1)
        for match in NUM.finditer(masked):
            a, b = match.span()
            before = masked[max(0, a - 9):a]
            reason = exempt_reason(seg, masked, a, b, match.group(0))
            if any(s <= a and b <= e for s, e in spans):
                covered_total += 1
            elif EXEMPT.search(before) or re.search(r'(?:section|sections|Phase|Phases) [\d.]+(?: (?:to|and) )?$',
                                                    masked[max(0, a - 20):a]):
                exempt.append(f'section or phase reference: {masked[max(0, a - 20):b].strip()}')
            elif reason:
                exempt.append(f'{reason}: …{masked[max(0, a - 20):b + 3].strip()}')
            else:
                uncovered.append(f'{match.group(0)!r} in: …{seg[max(0, a - 50):b + 30]}…')
    with open(out_path, 'x', encoding='utf-8') as handle:
        handle.write(f'claims of {text_path}: every number, time and digest with the file it comes from\n')
        handle.write(f'entries: {len(E)}; failures: {failures}\n\n')
        handle.write('\n'.join(report) + '\n\n')
        handle.write(f'numbers outside code spans and tagged quotations: covered by an entry {covered_total}; exempt '
                     f'{len(exempt)} (section or phase references, heading numbers, table row labels, run labels, names '
                     f'and constants of mathematical expressions; each with its reason below); uncovered '
                     f'{len(uncovered)}\n')
        for item in uncovered:
            handle.write(f'UNCOVERED {item}\n')
        for item in exempt:
            handle.write(f'exempt, {item}\n')
    print(f'entries {len(E)}, failures {failures}; numbers covered {covered_total}, exempt {len(exempt)}, '
          f'uncovered {len(uncovered)}')
    for item in uncovered[:80]:
        print('UNCOVERED', item)
    for line in report:
        if line.startswith('FAIL'):
            print(line)


main(sys.argv[1], sys.argv[2])
