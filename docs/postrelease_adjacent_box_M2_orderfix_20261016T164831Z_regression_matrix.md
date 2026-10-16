# Foundation-membership isolated regression matrix

**PASS — all 14 cases executed before the fresh full driver.** Run `20261016T164831Z`. There are 3 accepted cases and 11 explicitly expected rejections. An invalid case must exit 1 with the intended assertion text; import/syntax failures or acceptance of invalid input would block O0 immediately.

| Case | Actual exit | Expected exit | Outcome |
| --- | --- | --- | --- |
| `additional_allowed_axiom` | 1 | 1 | EXPECTED_REJECTION |
| `additional_fourth_axiom` | 1 | 1 | EXPECTED_REJECTION |
| `duplicate_actual` | 1 | 1 | EXPECTED_REJECTION |
| `duplicate_both` | 1 | 1 | EXPECTED_REJECTION |
| `duplicate_expected` | 1 | 1 | EXPECTED_REJECTION |
| `empty_memberships` | 0 | 0 | PASS |
| `extra_declaration_key` | 1 | 1 | EXPECTED_REJECTION |
| `identical_memberships` | 0 | 0 | PASS |
| `incorrect_axiom_spelling` | 1 | 1 | EXPECTED_REJECTION |
| `missing_axiom` | 1 | 1 | EXPECTED_REJECTION |
| `missing_declaration_key` | 1 | 1 | EXPECTED_REJECTION |
| `nonstring_axiom` | 1 | 1 | EXPECTED_REJECTION |
| `permuted_memberships` | 0 | 0 | PASS |
| `true_baseline_candidate_difference` | 1 | 1 | EXPECTED_REJECTION |

`foundation_case.py` invokes the actual repaired driver's comparator in a separate Python process per case. `run_foundation_regressions.py` checks both exit code and expected rejection diagnostic. It stops on the first unexpected result. No expected result was changed after execution. Successful cases also require the original ordered dictionaries/lists to remain unchanged.

Full inputs, commands, timestamps and output hashes are preserved in `postrelease_adjacent_box_M2_orderfix_20261016T164831Z_evidence/foundation_test_cases.json` and `O0_regression_summary.json`. The eleven invalid fixtures are data tests of verifier logic; they introduce no Lean assumptions or axioms.
