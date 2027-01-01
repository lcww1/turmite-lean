import Discount
import SharpFollow

/- Derived from SharpFollow and Josh Miller's SepFollow under the MIT licence.
   Discount only R reads whose opposite room is certified outside. -/

namespace WordAnt.Discount
open Sharp RoomBound Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {n : ℕ} [NeZero n]

/-- What the test says at a corner. -/
theorem test_ok {look : ℕ → Option Row} {known : List ℕ} {fuel c : ℕ} {k : Pos} {m m1 : Corners}
    {next : List ℕ} (h : test look known fuel k m c next = true) (hc : close m = some m1) :
    (∃ x y, turnL look known k m1 1 2 c x = some y) ∧ (∃ x y, turnL look known k m1 2 3 c x = some y) ∧
      ∀ m2, m1.get k ≠ 2 → close (m1.set 1 k) = some m2 →
        debit known k ≤ c ∧ ∃ fuel' x, test look known fuel' k.next m2 (c - debit known k) x = true := by
  cases fuel with
  | zero => simp [test] at h
  | succ fuel =>
    unfold test at h
    rw [hc] at h
    simp only at h
    cases e1 : turnL look known k m1 1 2 c next with
    | none => rw [e1] at h; simp at h
    | some n1 =>
      rw [e1] at h
      simp only at h
      cases e2 : turnL look known k m1 2 3 c n1 with
      | none => rw [e2] at h; simp at h
      | some n2 =>
        rw [e2] at h
        refine ⟨⟨_, _, e1⟩, ⟨_, _, e2⟩, fun m2 g hc2 => ?_⟩
        have g' : (m1.get k).beq 2 = false := by
          rw [Bool.eq_false_iff]; exact fun c => g (Nat.eq_of_beq_eq_true c)
        simp only [g', Bool.cond_false, hc2] at h
        rw [cond_eq_ite] at h
        split_ifs at h with a
        exact ⟨Nat.le_of_ble_eq_true a, _, _, h⟩

/- An R brings the ant to the next corner, with the debit subtracted. -/
variable {look : ℕ → Option Row}

theorem right {W : Word n} (he : Even (lefts W n)) (hW : Separate W) {s : State n} {S : Set Site}
    {known : List ℕ} {y : Site} {f : Dir} {k : Pos} {m : Corners} {fuel c : ℕ} {next : List ℕ}
    (h : At W s S known y f k m) (hu : Uncharged W s (rightRoom s.site s.dir))
    (hg : test look known fuel k m c next = true) (a : W (s.phase s.site) = .R) :
    debit known k ≤ c ∧ ∃ fuel' m' x, At W (step W s) S known y f k.next m' ∧
      test look known fuel' k.next m' (c - debit known k) x = true := by
  have o := h.odd hu
  obtain ⟨m1, e1, k1⟩ := close_ok h.marks o
  have h1 : At W s S known y f k m1 := ⟨h.site, h.dir, h.home, k1, h.list⟩
  have shut : ajar W s s.site = false := by
    rw [Bool.eq_false_iff]; intro c; rw [(hW.at_ajar c).1] at a; exact absurd a (by simp)
  have mk := k1 k
  rw [← h.site] at mk
  have not2 : m1.get k ≠ 2 := by
    intro e; rw [e] at mk; simp [On, Mark, shut] at mk
  have k2 : Knows W s y f (m1.set 1 k) := by
    intro l; rw [get_set]; split_ifs with e
    · rw [e, ← h.site]; exact Or.inr (Or.inl ⟨rfl, shut⟩)
    · exact k1 l
  obtain ⟨m2, e2, k3⟩ := close_ok k2 o
  obtain ⟨c9, fuel', x, g⟩ := (test_ok hg e1).2.2 m2 not2 e2
  obtain ⟨n1, n2⟩ := corner_next y f k
  have shut' : ajar W (step W s) s.site = false := by rw [ajar_step W he]; simp [shut, a]
  refine ⟨c9, fuel', m2, x, ⟨?_, ?_, h.home, ?_, h1.list_step he⟩, g⟩
  · rw [step_site, a, h.site, h.dir, n1]
  · rw [step_dir, a, h.dir, n2]
  · -- the site just read is not ajar, and that is all that `m2` says of it
    intro l
    by_cases e : l = k
    · have at0 := k3 k
      rw [← h.site] at at0
      have free : m2.get k = 1 := by
        unfold close at e2
        simp only [cond_eq_ite] at e2
        split_ifs at e2 <;> simp only [Option.some.injEq] at e2 <;> subst e2 <;>
          cases k <;> simp_all [Corners.set, Corners.get]
      rw [e, free, ← h.site]; exact Or.inr (Or.inl ⟨rfl, shut'⟩)
    · exact on_step he (by rw [h.site]; exact fun c => e (corner_inj c)) (k3 l)

/-- An L takes the ant across the corner. If it leaves `S` there, enough was left to gain. If not, a row of
the table is true in the new state. -/
theorem left {W : Word n} (he : Even (lefts W n)) (hW : Separate W) {s : State n} {S : Set Site}
    {known : List ℕ} {y : Site} {f : Dir} {k : Pos} {m : Corners} {fuel c : ℕ} {next : List ℕ}
    (h : At W s S known y f k m) (hu : Uncharged W s (rightRoom s.site s.dir))
    (hg : test look known fuel k m c next = true) (a : W (s.phase s.site) = .L) :
    (rightRoom (step W s).site (step W s).dir ∉ S → 78 ≤ c + 18) ∧
      (rightRoom (step W s).site (step W s).dir ∈ S → ∃ i r, look i = some r ∧ r.c ≤ c + 18 ∧
        ∀ w ∈ r.known, Says W (step W s) S (step W s).site (step W s).dir w) := by
  have o := h.odd hu
  obtain ⟨m1, e1, k1⟩ := close_ok h.marks o
  have mk := k1 k
  rw [← h.site] at mk
  have hs : (step W s).site = ahead (corner y f k) (turn .L (facing f k)) := by
    rw [step_site, a, h.site, h.dir]
  have hd : (step W s).dir = turn .L (facing f k) := by rw [step_dir, a, h.dir]
  -- the kind of L, and the mark of the site before and after
  obtain ⟨want, new, hx, hwant, before', after'⟩ : ∃ want new, (∃ x y, turnL look known k m1 want new c x = some y) ∧
      (m1.get k = 0 ∨ m1.get k = want) ∧ On W s s.site want ∧ On W (step W s) s.site new := by
    obtain ⟨g1, g2, -⟩ := test_ok hg e1
    cases v : ajar W s s.site with
    | false =>
      refine ⟨1, 2, g1, ?_, Or.inr (Or.inl ⟨rfl, v⟩), Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
      · rcases mk with e | ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, -, e⟩
        · exact Or.inl e
        · exact Or.inr e
        · rw [v] at e; exact absurd e (by simp)
        · rw [a] at e; exact absurd e (by simp)
      · rw [ajar_step W he]; simp [v, a]
    | true =>
      refine ⟨2, 3, g2, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, v⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_⟩))⟩
      · rcases mk with e | ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
        · exact Or.inl e
        · rw [v] at e; exact absurd e (by simp)
        · exact Or.inr e
        · rw [v] at e; exact absurd e (by simp)
      · rw [ajar_step W he]; simp [v, a]
      · rw [step_phase, ite_eq_left rfl]; exact (hW.at_ajar v).2
  obtain ⟨x, x', hx⟩ := hx
  have k2 : Knows W s y f (m1.set want k) := by
    intro l; rw [get_set]; split_ifs with e
    · rw [e, ← h.site]; exact before'
    · exact k1 l
  obtain ⟨m2, e2, k3⟩ := close_ok k2 o
  obtain ⟨t1, t2⟩ := turnL_ok hx hwant e2
  have list' := h.list_step he
  obtain ⟨r1, r2⟩ := across_ok list' k
  have rm : rightRoom (step W s).site (step W s).dir = slot y f (acrossSlot k).1 (acrossSlot k).2 := by
    rw [hs, hd, slot_across]
  rw [rm]
  refine ⟨fun no => t1.resolve_left fun c => no (r1 c), fun yes => ?_⟩
  obtain ⟨i, r, e, cr, al⟩ := t2.resolve_left fun c => r2 c yes
  refine ⟨i, r, e, cr, ?_⟩
  rw [hs, hd]
  exact allHold_ok (h.marks_step he k3 after') h.home list' al



theorem debit_ok {W : Word n} {s : State n} {S : Set Site} {known : List ℕ}
    {y : Site} {f : Dir} {k : Pos} {m : Corners} (h : At W s S known y f k m)
    (ho : opp s.site (rightRoom s.site s.dir) ∈ S) : debit known k = 13 := by
  have eq : opp s.site (rightRoom s.site s.dir) = slot y f (acrossSlot k).1 (acrossSlot k).2 := by
    rw [h.site,h.dir]
    cases f <;> cases k <;>
      simp only [slot, corner, facing, acrossSlot, loc, along, turn, rightRoom, opp, Prod.ext_iff] <;> omega
  rw [eq] at ho
  have hx := (across_ok h.list k).2
  unfold debit
  rw [cond_eq_ite,ite_eq_right (fun u => hx u ho)]

def Safe (look : ℕ → Option Row) : Prop :=
  ∀ {i : ℕ} {r : Row}, look i = some r → valid look r = true

theorem start (look_good : Safe look) {W : Word n} {s : State n} {S : Set Site} {i : ℕ} {r : Row} (hr : look i = some r)
    (h : ∀ w ∈ r.known, Says W s S s.site s.dir w) (h0 : rightRoom s.site s.dir ∈ S) :
    At W s S r.known s.site s.dir .a (corners r.known) ∧
      test look r.known 4 .a (corners r.known) r.c r.next = true := by
  refine ⟨⟨by simp [corner, loc], rfl, h0, ?_, fun w hw => Or.inl (h w hw)⟩, look_good hr⟩
  intro k
  cases k
  · exact first_ok h 2080
  · exact first_ok h 2144
  · exact first_ok h 2145
  · exact first_ok h 2081


end WordAnt.Discount
