# Commission — correction-only, paper-only milestone: four reviewed clarifications appended to the simultaneous-run-constraints report (recorded verbatim)

Received 2026-11-15 11:25:54 GMT (the session transcript's stamp on the author's pasted message: 11:25:54.545Z). Recorded 2026-11-15 11:30:02 GMT by the orchestrating session (Claude Fable 5.2) — this header's clock reading; the file was placed by one `cp` in the next command — before the report, any Lean source or any evidence file was read for this milestone (only the orchestrating session's own protocol notes and review tools of the previous milestone were looked at, for the format) and before any text of the milestone was written. Its clock (`date -u`): at 11:27:30 its first reading, taken in the command of its preflight, which read HEAD `1ae5c68d82cf4910cd03263e441067892c6d1b96` on `lean/m6-simultaneous-run-constraints-2026-11-14` (equal to the reviewed baseline named in the commission), repository root `/Users/liamwelsh/Claude/turmite-lean` and an unfiltered working tree of 17 untracked entries (the author's) with no tracked change and nothing staged; at 11:28:09 (the saved file's modification time) the commission was extracted by script from the session transcript's record of the pasted message into a scratch file (144 lines, 6,995 bytes, sha256 `4bbf6d25fcce9bcedfb44d473ddfd799753242734a7f429b44a66f85400c5b41`; the pasted text was the whole of the message, with no code fence and nothing outside it) and then read against the message; between 11:29:07 and 11:29:12 the baseline was hashed (4,909 tracked files; the 87 tracked archive directories under `docs` with 4,339 files; the author's 1,514 untracked files) and the baseline report saved as a byte copy without being read (557 lines, 48,595 bytes, sha256 `fc5204d19687f045ec14147ad12e929030ca32904e0d02f5e01bd60e8901cb5c`, identical to the blob committed at the baseline), and the state read: 73 local branches, 4 tags, no upstream, no branch matching `*corrections*`, the new path named in the commission's item 1 absent; at 11:29:24 (the reflog's time; its own reading just after the command: 11:29:30) the branch `lean/m6-simultaneous-run-constraints-corrections-2026-11-15` was created from that baseline, alone in its command. Everything below the rule is the commission exactly as pasted.

---

Carry out a correction-only, paper-only milestone for the simultaneous-run-constraints report.

Work in:
/Users/liamwelsh/Claude/turmite-lean

Reviewed baseline:
1ae5c68d82cf4910cd03263e441067892c6d1b96

The purpose is to append the four reviewed clarifications below. Do not begin another mathematical investigation or Lean milestone.

1. Preflight and preservation

Confirm the repository root, HEAD and unfiltered working tree. If HEAD differs from the reviewed baseline, report the discrepancy before changing anything. Preserve the author’s untracked material.

Create a dedicated local branch. Record this commission verbatim, with a clock reading, before substantive work.

Preserve all frozen M6 files, every Lean source and theorem statement, scripts, evidence archives and earlier records.

Keep these reference trees untouched:
/Users/liamwelsh/Claude/vant-hunts
/Users/liamwelsh/Claude/Turmites

Only two paths are authorised to change:

- Append only:
/Users/liamwelsh/Claude/turmite-lean/docs/m6_simultaneous_run_constraints_report.md

- Add:
/Users/liamwelsh/Claude/turmite-lean/docs/m6_simultaneous_run_constraints_corrections_instruction_verbatim.md

No compiler, verifier, solver, enumeration, empirical run, Golly run, trajectory evaluation, concrete assignment evaluation, hand-tracing, extraction or Addendum 4 work is authorised. Symbolic reading and checking of these clarifications is authorised.

Respect tool refusals. Do not route refused actions through another tool or filename. A subagent encountering a delegation-specific write restriction should return its text and the refusal to the orchestrating session.

2. Append one clearly labelled corrections section

Preserve every existing byte of the report. Identify the original passages by section and quotation, with line references verified against the baseline.

(a) Mixed quadratic terms: unordered pairs

Correct the ambiguous Σ_{K≠K′} notation in §3 and §4.

Choose an arbitrary total order on the finite variable set and write:

q_H(z)
  = Σ_K ℓ_K(H) z_K
    + Σ_{K<K′} μ_{KK′}(H) z_K z_K′.

Likewise:

B_H(z,z′)
  = Σ_{K<K′} μ_{KK′}(H)
      (z_K z′_K′ + z′_K z_K′).

Equivalently, explicitly sum over unordered two-element subsets, each once.

Explain that μ is symmetric by its incidence definition. An ordered-pair interpretation would count each mixed term twice and cancel it over F₂, so it is not the intended formula.

Keep the reviewed Boolean reduction z_K²=z_K in the linear coefficient. Explain that the elimination conditions and single-pair/interacting-pair arguments use this unordered convention.

Do not change the incidence definitions or invent a different polynomial system.

(b) Polarisation: separate the two hypothesis levels

Correct the “arbitrary label functions” wording in §4.

For arbitrary label functions δ and η, at a fixed σ and finite interval H, the cellwise identity is:

q_H(δ+η) + q_H(δ) + q_H(η)
  = Σ_{x∈H}(d₁e₂ + e₁d₂).

The further expression using adjacent values of the base-edge words,

Σ_{a<L}(δ_a η_{a+1} + η_a δ_{a+1}),

requires arc constancy and cross-consistency for BOTH label functions on the same tiling.

State those hypotheses explicitly. They hold for changes in A_r, hence also B_r and C_r.

Distinguish these conditions from the zero boundary conditions used for subsequent endpoint elimination or regrouping. Where those boundary conditions are used, derive them from admissibility and the unvisited bounding cells.

Explain that the intended applications remain valid; the unrestricted wording of the edge-word equality is withdrawn.

(c) Abstract systems: fixed changes versus fixed base labels

Clarify Appendix A.6, particularly Ax3 and Systems 1 and 2.

A fixed class has change value y=0. Its base certificate label ζ is a fixed symbolic parameter and is not thereby zero.

Thus:
- ζ supplies the base labels in π(x)=ζ(slot 1)+ζ(slot 2);
- y supplies the change values in the run polynomial;
- variable classes may change;
- fixed classes have y=0 while retaining their base ζ.

Explain that interpreting “fixed classes carry the value 0” as ζ=0 would not describe the intended examples.

Retain their level-(i) status. Do not infer a lattice realisation, an actual-return instance or a collision. Do not evaluate new concrete assignments to illustrate the correction.

(d) Provenance: qualify the blanket no-evaluation statement

Reconcile the report’s opening “nothing was compiled, run or evaluated” with its existing disclosure.

State precisely:
- no compiler, verifier, solver, enumeration or tool-executed empirical evaluation occurred, as recorded;
- the orchestrating session disclosed mentally checking one identity on three small abstract counter patterns;
- those checks were outside the commission’s prohibition on concrete assignment evaluation;
- the subagent’s account and the orchestrating session’s disclosure must remain separately attributed;
- no mathematical conclusion is justified by those checks; the report relies on its symbolic derivations.

Do not erase the disclosure, retrospectively authorise the checks, or repeat them. Do not amend the old commit.

3. Preserve the mathematical verdict

Conclude the appendix with a short scope statement:

These clarifications preserve the intended mixed, conditional verdict. The finite algebra, conditional zero-forcing arguments and counting argument remain paper deductions, not new Lean results.

Neither zero forcing nor a surviving nonzero class-C change has been established at an actual odd return by this milestone. OddBlankReturnDataInjective remains neither proved nor refuted.

No further formalisation or investigation is started.

If checking a clarification exposes a substantive additional problem, record its exact location and consequence and stop at that finding. Do not silently repair unrelated mathematics or broaden the commission.

4. Verification, commit and stop

Before editing, save the baseline report’s byte length and hash and inventory the existing tracked files, archives and author material.

After the append:
- verify the original report is an exact byte prefix;
- verify every other previously tracked file is unchanged;
- verify all existing archives and author material are unchanged;
- verify the commission was recorded verbatim;
- check the appendix’s quotations, references and formulas.

Use file and text checks only. Do not run Lean or a verifier.

Keep the appendix concise. Do not reproduce the whole report or add another lengthy process narrative.

Commit only the two authorised paths locally. Do not push, tag or amend.

The hand-back should give the commit, changed paths, the four corrections, preservation results and any actual failures or refusals. Distinguish checks personally reproduced from evidence merely read.

Stop after the verified hand-back. No new mathematical milestone, empirical execution or Addendum 4.
