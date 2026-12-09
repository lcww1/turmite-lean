#!/usr/bin/env python3
"""Orchestrator (fcv, first-contact visit counts and sharing at v = u + rho + 3): generate my own contract check from
my fixed-statement file. Text processing only; runs nothing.
usage: python3 -I make_conform_orch_fcv.py <targets_fixed.lean> <out.lean> real|precheck      (out must not exist)
The eight `#check (PROP : Prop)` commands of the targets file (names in the comment lines above them) become
  Part 1: `example : PROP := @name`, PROP copied verbatim;
then, written here from the COMMISSION'S notation (TopRight, t, F, sigma, T, delta, c_m(y), S and Shares as local
abbreviations of this file):
  Part 2: C1 the count law for a prescribed first-contact cell (positivity and both residue cases); C2 the "In
  particular" (an unexchanged contact has S >= 4); C3 and C4 the two consequences at v = r + 3 and v = r + 4; C5, C6,
  C7 the equivalence, the complementary statement and the exclusive alternatives for a prescribed top-right cell;
  C8 the binding example (the EXISTING cell of topRight_cell_ne_first_contact obtained once, everything applied to
  that very witness); C9 and C10 the consequence and the equivalence at rho = 3 (v = u + 6); C11 to C14 the count
  law and the equivalence with a successful and with a failed +2 slide among the hypotheses (unused); C15 and C16 S
  written out as the two or three later counts at the gaps 3 and 4; C17 S = 2 at the gap 3; C18 S = 4 at the gap 4
  for an unexchanged contact; C19 and C20 the parity of rho at the two gaps (index arithmetic: u and v are odd); C21 at the
  gap 3, Shares exactly when the south side is off the origin curve of the lap r + 2;
  Part 3: `#check (PROP : Prop)` and `#check @name`, with proof terms printed and plainly, and `#print axioms`.
Mode `real` imports the two new modules. Mode `precheck` imports only existing modules and states the Part 2
examples in a section whose eight hypotheses, named as the eight theorems, are the fixed propositions: it shows that
my examples elaborate, before the modules exist; it has no Part 1 and no Part 3 and proves nothing about the
theorems. The output proves nothing new. No stage is constructed or evaluated."""
import os, re, sys
src, out, mode = sys.argv[1:4]
assert mode in ('real', 'precheck')
assert not os.path.exists(out)
text = open(src, encoding='utf-8').read()
NS = 'TurmiteLean.Highways.PlateauFirstContactVisitCount'
OPEN = 'open TurmiteLean.Parity PlateauSeparation PlateauFirstContact'
TARGETS = [('TC1', 'firstContact_later_visits_pos'), ('TC2', 'firstContact_later_visits_mod_four'),
           ('TC3', 'firstContact_four_le_later_visits_of_not_exchanged'), ('TG3', 'firstContact_exchanged_of_gap_three'),
           ('TG4', 'firstContact_later_counts_of_gap_four_of_not_exchanged'), ('TE1', 'topRight_cell_shares_iff_onGamma_succ'),
           ('TE2', 'topRight_cell_not_shares_iff_onGamma_succ_succ'), ('TE3', 'topRight_cell_onGamma_succ_xor_succ_succ')]
assert text.count(OPEN + '\n') == 1
body = text[text.index('namespace ' + NS):text.index('end ' + NS)]
assert body.count('#check (') == len(TARGETS)
def prop(tag, name):
    head = '-- %s %s\n#check (' % (tag, name)
    assert body.count(head) == 1, head
    rest = body[body.index(head) + len(head):]
    m = re.search(r' : Prop\)\n', rest)
    return rest[:m.start()].rstrip()
P = {tag: prop(tag, name) for tag, name in TARGETS}
N = dict(TARGETS)
for tag in P:
    assert P[tag].startswith('∀ (u v ρ : Nat), u % 2 = 1 → v % 2 = 1 → u < v → BlankReturnDataEq u v → FirstSinglePass u v ρ →'), tag
HYP = ('(u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)\n'
       '    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ)')
HYP3 = ('(u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)\n'
        '    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v 3) (hgap : v = u + 6)')
ARGS = 'u v ρ hu hv huv h hρ'
Q = '⟨c, Side.south⟩'
XOR = ('(OnGamma (σ (u + ρ + 1)) %(q)s ∧ ¬ OnGamma (σ (u + ρ + 2)) %(q)s) ∨\n'
       '      (¬ OnGamma (σ (u + ρ + 1)) %(q)s ∧ OnGamma (σ (u + ρ + 2)) %(q)s)') % {'q': Q}
LAW = ('0 < S u v ρ y ∧ (Exchanged (σ (u + ρ)) y → S u v ρ y % 4 = 2) ∧\n'
       '      (¬ Exchanged (σ (u + ρ)) y → S u v ρ y % 4 = 0)')
part2 = [
    '/-- The commission: the membership, maximum-row and maximum-column-on-that-row conjunction of the public',
    'theorems at 45687bc3. -/',
    'abbrev TopRight (F : List Cell) (c : Cell) : Prop :=',
    '  c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧ (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1)', '',
    '/-- The commission\'s t(i). -/',
    'noncomputable abbrev t (i : Nat) : Nat := returnTime Parity.blank blank_blockAligned.finiteRotorSupport i', '',
    '/-- The commission\'s walk footprint of the times t u, …, t v − 1. -/',
    'noncomputable abbrev F (u v : Nat) : List Cell := walkFootprint Parity.blank (t u) (t v)', '',
    '/-- The commission\'s σₘ. -/',
    'noncomputable abbrev σ (m : Nat) : SymbolField := lapIter m Parity.blank', '',
    '/-- The commission\'s Tₘ. -/',
    'noncomputable abbrev T (m : Nat) : Configuration := tiling (σ m)', '',
    '/-- The commission\'s δ. -/',
    'noncomputable abbrev δ (u v : Nat) : Labels := labelDifference u v', '',
    '/-- The commission\'s cₘ(y). -/',
    'noncomputable abbrev cnt (m : Nat) (y : Cell) : Nat := visitCount (σ m) y', '',
    '/-- The commission\'s S(y): the sum of cₘ(y) over r < m < v with r = u + ρ, both endpoints excluded, written',
    'over the offsets in `List.range (v - (r + 1))`. -/',
    'noncomputable abbrev S (u v ρ : Nat) (y : Cell) : Nat :=',
    '  ((List.range (v - (u + ρ + 1))).map (fun k => cnt (u + ρ + 1 + k) y)).sum', '',
    '/-- The commission\'s Shares at the prescribed cell `c`, with q★ = ⟨c, Side.south⟩. -/',
    'abbrev Shares (u v ρ : Nat) (c : Cell) : Prop :=',
    '  ∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ δ u v ⟨y, b⟩ = 1 ∧',
    '    (T u).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩', '',
    '-- C1: the count law for a PRESCRIBED first-contact cell y: positivity and both residue cases',
    'example ' + HYP + ' (y : Cell) (hy : SinglePass u v ρ y) :',
    '    ' + LAW + ' :=',
    '  ⟨%s %s y hy, %s %s y hy⟩' % (N['TC1'], ARGS, N['TC2'], ARGS), '',
    '-- C2: the commission\'s "In particular": an unexchanged contact has at least four later visits',
    'example ' + HYP + ' (y : Cell) (hy : SinglePass u v ρ y)',
    '    (hne : ¬ Exchanged (σ (u + ρ)) y) : 4 ≤ S u v ρ y :=',
    '  %s %s y hy hne' % (N['TC3'], ARGS), '',
    '-- C3: at v = r + 3 every first-contact cell is exchanged by the lap r',
    'example ' + HYP + ' (hgap : v = u + ρ + 3) :',
    '    ∀ y : Cell, SinglePass u v ρ y → Exchanged (σ (u + ρ)) y :=',
    '  %s %s hgap' % (N['TG3'], ARGS), '',
    '-- C4: at v = r + 4 an unexchanged first-contact cell has the later counts 1, 2, 1',
    'example ' + HYP + ' (hgap : v = u + ρ + 4) (y : Cell) (hy : SinglePass u v ρ y)',
    '    (hne : ¬ Exchanged (σ (u + ρ)) y) :',
    '    cnt (u + ρ + 1) y = 1 ∧ cnt (u + ρ + 2) y = 2 ∧ cnt (u + ρ + 3) y = 1 :=',
    '  %s %s hgap y hy hne' % (N['TG4'], ARGS), '',
    '-- C5: at v = r + 3, Shares ↔ q★ on the origin curve of the lap r + 1, for a PRESCRIBED top-right cell',
    'example ' + HYP + ' (hgap : v = u + ρ + 3) (c : Cell) (hc : TopRight (F u v) c) :',
    '    Shares u v ρ c ↔ OnGamma (σ (u + ρ + 1)) %s :=' % Q,
    '  %s %s hgap c hc' % (N['TE1'], ARGS), '',
    '-- C6: the complementary statement, for the same prescribed cell',
    'example ' + HYP + ' (hgap : v = u + ρ + 3) (c : Cell) (hc : TopRight (F u v) c) :',
    '    ¬ Shares u v ρ c ↔ OnGamma (σ (u + ρ + 2)) %s :=' % Q,
    '  %s %s hgap c hc' % (N['TE2'], ARGS), '',
    '-- C7: the exclusive alternatives for q★',
    'example ' + HYP + ' (hgap : v = u + ρ + 3) (c : Cell) (hc : TopRight (F u v) c) :',
    '    ' + XOR + ' :=',
    '  %s %s hgap c hc' % (N['TE3'], ARGS), '',
    '-- C8: the binding example. The EXISTING cell of topRight_cell_ne_first_contact is obtained once; the label at its',
    '-- south side and the three statements of section 2 are all about that very witness.',
    'example ' + HYP + ' (hgap : v = u + ρ + 3) :',
    '    ∃ c : Cell, TopRight (F u v) c ∧',
    '      departureCount Parity.blank (t u) (t v - t u) c = 1 ∧',
    '      (∀ y : Cell, SinglePass u v ρ y → c ≠ y) ∧',
    '      δ u v %s = 1 ∧' % Q,
    '      (Shares u v ρ c ↔ OnGamma (σ (u + ρ + 1)) %s) ∧' % Q,
    '      (¬ Shares u v ρ c ↔ OnGamma (σ (u + ρ + 2)) %s) ∧' % Q,
    '      (' + XOR.replace('\n      ', '\n        ') + ') := by',
    '  obtain ⟨c, hc, hd, hne⟩ := topRight_cell_ne_first_contact u v ρ hu hv huv h hρ',
    '  exact ⟨c, hc, hd, hne, topRight_cell_south_support_side u v hu hv huv h c hc,',
    '    %s %s hgap c hc, %s %s hgap c hc,' % (N['TE1'], ARGS, N['TE2'], ARGS),
    '    %s %s hgap c hc⟩' % (N['TE3'], ARGS), '',
    '-- C9: the consequence at ρ = 3, where the gap equality reads v = u + 6 (no lower bound on ρ is a hypothesis)',
    'example ' + HYP3 + ' :',
    '    ∀ y : Cell, SinglePass u v 3 y → Exchanged (σ (u + 3)) y :=',
    '  %s u v 3 hu hv huv h hρ (by omega)' % N['TG3'], '',
    '-- C10: the equivalence at ρ = 3',
    'example ' + HYP3 + ' (c : Cell) (hc : TopRight (F u v) c) :',
    '    Shares u v 3 c ↔ OnGamma (σ (u + 3 + 1)) %s :=' % Q,
    '  %s u v 3 hu hv huv h hρ (by omega) c hc' % N['TE1'], '',
    '-- C11: the count law with a SUCCESSFUL +2 slide among the hypotheses (unused: no slide outcome is assumed)',
    'example ' + HYP + ' (_hslide : BlankReturnDataEq (u + 2) (v + 2))',
    '    (y : Cell) (hy : SinglePass u v ρ y) :',
    '    ' + LAW + ' :=',
    '  ⟨%s %s y hy, %s %s y hy⟩' % (N['TC1'], ARGS, N['TC2'], ARGS), '',
    '-- C12: the count law with a FAILED +2 slide among the hypotheses (unused)',
    'example ' + HYP + ' (_hfail : ¬ BlankReturnDataEq (u + 2) (v + 2))',
    '    (y : Cell) (hy : SinglePass u v ρ y) :',
    '    ' + LAW + ' :=',
    '  ⟨%s %s y hy, %s %s y hy⟩' % (N['TC1'], ARGS, N['TC2'], ARGS), '',
    '-- C13: the equivalence with a successful +2 slide among the hypotheses (unused)',
    'example ' + HYP + ' (hgap : v = u + ρ + 3)',
    '    (_hslide : BlankReturnDataEq (u + 2) (v + 2)) (c : Cell) (hc : TopRight (F u v) c) :',
    '    Shares u v ρ c ↔ OnGamma (σ (u + ρ + 1)) %s :=' % Q,
    '  %s %s hgap c hc' % (N['TE1'], ARGS), '',
    '-- C14: the equivalence with a failed +2 slide among the hypotheses (unused)',
    'example ' + HYP + ' (hgap : v = u + ρ + 3)',
    '    (_hfail : ¬ BlankReturnDataEq (u + 2) (v + 2)) (c : Cell) (hc : TopRight (F u v) c) :',
    '    Shares u v ρ c ↔ OnGamma (σ (u + ρ + 1)) %s :=' % Q,
    '  %s %s hgap c hc' % (N['TE1'], ARGS), '',
    '-- C15 (the meaning of S, no theorem of the milestone): at the gap 3, S is the sum of the counts of the laps',
    '-- r + 1 and r + 2. List arithmetic at variable indices; no count is evaluated.',
    'theorem S_gap_three (u v ρ : Nat) (hgap : v = u + ρ + 3) (y : Cell) :',
    '    S u v ρ y = cnt (u + ρ + 1) y + cnt (u + ρ + 2) y := by',
    '  have hk : v - (u + ρ + 1) = 2 := by omega',
    '  show ((List.range (v - (u + ρ + 1))).map (fun k => cnt (u + ρ + 1 + k) y)).sum = _',
    '  rw [hk]',
    '  show cnt (u + ρ + 1 + 0) y + (cnt (u + ρ + 1 + 1) y + 0) = _',
    '  rfl', '',
    '-- C16: at the gap 4, S is the sum of the counts of the laps r + 1, r + 2 and r + 3',
    'theorem S_gap_four (u v ρ : Nat) (hgap : v = u + ρ + 4) (y : Cell) :',
    '    S u v ρ y = cnt (u + ρ + 1) y + cnt (u + ρ + 2) y + cnt (u + ρ + 3) y := by',
    '  have hk : v - (u + ρ + 1) = 3 := by omega',
    '  show ((List.range (v - (u + ρ + 1))).map (fun k => cnt (u + ρ + 1 + k) y)).sum = _',
    '  rw [hk]',
    '  show cnt (u + ρ + 1 + 0) y + (cnt (u + ρ + 1 + 1) y + (cnt (u + ρ + 1 + 2) y + 0)) = _',
    '  show cnt (u + ρ + 1) y + (cnt (u + ρ + 2) y + (cnt (u + ρ + 3) y + 0)) = _',
    '  omega', '',
    '-- C17: at the gap 3 every first-contact cell has exactly two later visits (the residue 2, at most 2 + 2)',
    'example ' + HYP + ' (hgap : v = u + ρ + 3) (y : Cell) (hy : SinglePass u v ρ y) :',
    '    S u v ρ y = 2 := by',
    '  have hx := %s %s hgap y hy' % (N['TG3'], ARGS),
    '  have hm : S u v ρ y %% 4 = 2 := (%s %s y hy).1 hx' % (N['TC2'], ARGS),
    '  have hs := S_gap_three u v ρ hgap y',
    '  have h1 := visitCount_le_two (σ (u + ρ + 1)) y',
    '  have h2 := visitCount_le_two (σ (u + ρ + 2)) y',
    '  have h1\' : cnt (u + ρ + 1) y ≤ 2 := h1',
    '  have h2\' : cnt (u + ρ + 2) y ≤ 2 := h2',
    '  omega', '',
    '-- C18: at the gap 4 an unexchanged first-contact cell has exactly four later visits (1 + 2 + 1)',
    'example ' + HYP + ' (hgap : v = u + ρ + 4) (y : Cell) (hy : SinglePass u v ρ y)',
    '    (hne : ¬ Exchanged (σ (u + ρ)) y) : S u v ρ y = 4 := by',
    '  obtain ⟨c1, c2, c3⟩ := %s %s hgap y hy hne' % (N['TG4'], ARGS),
    '  have c1\' : cnt (u + ρ + 1) y = 1 := c1',
    '  have c2\' : cnt (u + ρ + 2) y = 2 := c2',
    '  have c3\' : cnt (u + ρ + 3) y = 1 := c3',
    '  have hs := S_gap_four u v ρ hgap y',
    '  omega', '',
    '-- C19 (scope, index arithmetic only): with u and v odd, the gap equality v = r + 3 forces an odd ρ',
    'example (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (hgap : v = u + ρ + 3) : ρ % 2 = 1 := by',
    '  omega', '',
    '-- C20 (scope, index arithmetic only): with u and v odd, the gap equality v = r + 4 forces an even ρ',
    'example (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (hgap : v = u + ρ + 4) : ρ % 2 = 0 := by',
    '  omega', '',
    '-- C21: at the gap 3, Shares exactly when q★ is OFF the origin curve of the lap r + 2 (from C5 and C7)',
    'example ' + HYP + ' (hgap : v = u + ρ + 3) (c : Cell) (hc : TopRight (F u v) c) :',
    '    Shares u v ρ c ↔ ¬ OnGamma (σ (u + ρ + 2)) %s := by' % Q,
    '  have e1 := %s %s hgap c hc' % (N['TE1'], ARGS),
    '  rcases %s %s hgap c hc with ⟨a, b⟩ | ⟨a, b⟩' % (N['TE3'], ARGS),
    '  · exact ⟨fun _ => b, fun _ => e1.mpr a⟩',
    '  · exact ⟨fun hs => absurd (e1.mp hs) a, fun hn => absurd b hn⟩', '']
OPENS = ['open TurmiteLean TurmiteLean.Parity TurmiteLean.Highways.PlateauSeparation',
         '  TurmiteLean.Highways.PlateauFirstContact TurmiteLean.Highways.PlateauTopRightCell',
         '  TurmiteLean.Highways.PlateauSouthSupportSide']
n_ex = sum(1 for l in part2 if l.startswith('example ') or l.startswith('theorem '))
if mode == 'real':
    o = ['import ' + NS + '.VisitCount', 'import ' + NS + '.ShortestGap',
         'import TurmiteLean.Highways.PlateauTopRightCell.FirstContact', '',
         '/-! Orchestrator contract check (first-contact visit counts and sharing at v = u + ρ + 3).',
         'Part 1: the eight fixed propositions of `targets_fixed.lean`, verbatim, are closed by the theorems of the agreed',
         'names. Part 2: the commission\'s contracts, written in the commission\'s notation with nine local',
         'abbreviations, are closed by the eight new theorems; the binding example obtains the existing cell of',
         '`topRight_cell_ne_first_contact` and applies the statements of section 2 to that very witness. Part 3 prints',
         'the targets and the theorems. Nothing here is evaluated; no stage, visit count, return time, walk, footprint,',
         'tiling or curve is computed. -/', '',
         'namespace ' + NS, OPEN, '',
         '-- Part 1']
    for tag, name in TARGETS:
        o += ['example : %s := @%s' % (P[tag], name), '']
    o += ['end ' + NS, '',
          'namespace FcvContract'] + OPENS + ['  ' + NS, ''] + part2 + ['end FcvContract', '',
          'namespace ' + NS, OPEN, '']
    for tag, name in TARGETS:
        o += ['-- Part 3: target, then theorem, proof terms printed (%s %s)' % (tag, name),
              'set_option pp.proofs true in', '#check (%s : Prop)' % P[tag],
              'set_option pp.proofs true in', '#check @%s' % name,
              '-- Part 3: target, then theorem, plain (%s %s)' % (tag, name),
              '#check (%s : Prop)' % P[tag], '#check @%s' % name, '#print axioms %s' % name, '']
    o += ['end ' + NS]
else:
    o = ['import TurmiteLean.Highways.PlateauSouthSupportSide.SharedBaseCurve',
         'import TurmiteLean.Highways.PlateauTopRightCell.FirstContact', '',
         '/-! Orchestrator PRE-CHECK of the contract examples, made before the new modules exist. The eight fixed',
         'propositions are HYPOTHESES of the section (named as the eight theorems will be); nothing is proved about them.',
         'It only shows that the Part 2 examples elaborate against the existing modules. Nothing is evaluated. -/', '',
         'namespace FcvContractPrecheck'] + OPENS + ['', 'section']
    for tag, name in TARGETS:
        o += ['variable (%s : %s)' % (name, P[tag])]
    o += ['include ' + ' '.join(name for _, name in TARGETS), ''] + part2 + ['end', '', 'end FcvContractPrecheck']
open(out, 'w', encoding='utf-8').write('\n'.join(o) + '\n')
print('written %s (%s): %d lines; Part 2 has %d examples and helper theorems; %d targets' % (
    out, mode, '\n'.join(o).count('\n') + 1, n_ex, len(TARGETS)))
