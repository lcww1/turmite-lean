import PairTest
open Finset
namespace WordAnt.Paired
open Interior (FullWall fitsFull completeWall)
open Discount Frontier
open Sharp RoomBound AtlasBridge.Boundary
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n : ℕ} [NeZero n]
open Classical


def Pair (W : Word n) (s : State n) : Prop :=
  ajar W s (loc s.site s.dir (-1) 2) = true ∧
    (ajar W s (loc s.site s.dir (-1) 3) = true ∨ ajar W s (loc s.site s.dir (-1) 5) = true)

def Detail (W : Word n) (s : State n) (S : Set Site) : Prop :=
  W (s.phase (loc s.site s.dir 0 2)) = .L ∧
  ajar W s (loc s.site s.dir 2 3) = false ∧
  slot s.site s.dir (-2) 2 ∈ S ∧
  ajar W s (loc s.site s.dir 0 5) = false

theorem boost {W : Word n} {s : State n} {r : Row} {S : Set Site}
    (tested : strong r = true)
    (h : ∀ w ∈ r.known, Says W s S s.site s.dir w)
    (fresh : Fresh W s) (deep : Deep S s) (clear : Clear W s)
    (aheadRoom : slot s.site s.dir 4 4 ∈ S) (detail : Detail W s S) (single : ¬ Pair W s) : 106 ≤ r.c := by
  rcases fresh with ⟨d,a,b,c⟩
  simp only [strong,Bool.or_eq_true] at tested
  rcases tested with (((((((((((((((((t|t)|t)|t)|t)|t)|t)|t)|t)|t)|t)|t)|t)|t)|t)|t)|t)|t)|t
  · exact Nat.le_of_ble_eq_true t
  · have m : On W s (loc s.site s.dir 0 1) 1 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,d] at m
  · have m : On W s (loc s.site s.dir 0 1) 3 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,d] at m
  · have m : On W s (loc s.site s.dir 0 0) 2 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,a] at m
  · have m : On W s (loc s.site s.dir 1 0) 2 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,b] at m
  · have m : On W s (loc s.site s.dir 1 1) 2 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,c] at m
  · exact absurd (deep .a) ((h _ (has_mem t)).2.2 rfl)
  · exact absurd (deep .b) ((h _ (has_mem t)).2.2 rfl)
  · exact absurd (deep .c) ((h _ (has_mem t)).2.2 rfl)
  · exact absurd (deep .d) ((h _ (has_mem t)).2.2 rfl)
  · have m : On W s (loc s.site s.dir 0 2) 2 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,clear.1] at m
  · have m : On W s (loc s.site s.dir 0 3) 2 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,clear.2.1] at m
  · have m : On W s (loc s.site s.dir 0 4) 2 := (h _ (has_mem t)).1 (by decide)
    simp [On,Mark,clear.2.2] at m
  · exact absurd aheadRoom ((h _ (has_mem t)).2.2 rfl)


  · have m : On W s (loc s.site s.dir 0 2) 3 := (h _ (has_mem t)).1 (by decide)
    simp [On, Mark, detail.1] at m
  · have m : On W s (loc s.site s.dir 2 3) 2 := (h _ (has_mem t)).1 (by decide)
    simp [On, Mark, detail.2.1] at m
  · exact absurd detail.2.2.1 ((h _ (has_mem t)).2.2 rfl)
  · have m : On W s (loc s.site s.dir 0 5) 2 := (h _ (has_mem t)).1 (by decide)
    simp [On, Mark, detail.2.2.2] at m
  · obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp t
    exfalso
    apply single
    constructor
    · have m : On W s (loc s.site s.dir (-1) 2) 2 := (h _ (has_mem u)).1 (by decide)
      simpa [On,Mark] using m
    rcases Bool.or_eq_true_iff.mp v with v|v
    · left
      have m : On W s (loc s.site s.dir (-1) 3) 2 := (h _ (has_mem v)).1 (by decide)
      simpa [On,Mark] using m
    · right
      have m : On W s (loc s.site s.dir (-1) 5) 2 := (h _ (has_mem v)).1 (by decide)
      simpa [On,Mark] using m

theorem improved {l : ℕ → Option Row} (book : Frontier.Verified l)
    (testAll : ∀ {i r}, l i = some r → strong r = true)
    (W : Word n) (he : Even (lefts W n)) (hW : Separate W) (s : State n) (T : ℕ) (endL : AfterL W s T)
    (S : Set Site)
    (boundary : ∀ t, W ((run W s t).phase (run W s t).site) = .L →
      roomAt W s t ∉ S → roomAt W s (t+1) ∈ S →
      ∃ side, FullWall S (run W s (t+1)).site (run W s (t+1)).dir side)
    (out : rightRoom s.site s.dir ∉ S) (hS : ∀ r ∈ S, Uncharged W s r)
    (fresh : Fresh W (run W s T)) (deep : Deep S (run W s T))
    (clear : Clear W (run W s T)) (aheadRoom : slot (run W s T).site (run W s T).dir 4 4 ∈ S)
    (details : Detail W (run W s T) S) (single : ¬ Pair W (run W s T))
    (inside : roomAt W s T ∈ S) :
    13 * both W s T S + 35 * entries W s T S + 15 ≤ 31 * switches W s T S := by
  have time_succ : ∀ t, both W s (t + 1) S = both W s t S +
      if roomAt W s t ∈ S ∧ opp (run W s t).site (roomAt W s t) ∈ S then 1 else 0 := by
    intro t; unfold both; convert card_filter_succ _ t
  have sw : ∀ t, switches W s (t + 1) S = switches W s t S +
      if (roomAt W s t ∈ S ∨ roomAt W s (t + 1) ∈ S) ∧ W ((run W s t).phase (run W s t).site) = .L
      then 1 else 0 := by intro t; unfold switches; rw [sum_range_succ]; rfl
  have en : ∀ t, entries W s (t + 1) S = entries W s t S +
      if roomAt W s t ∉ S ∧ roomAt W s (t + 1) ∈ S then 1 else 0 := by
    intro t; unfold entries; rw [sum_range_succ]
  have main : ∀ t, (roomAt W s t ∈ S → ∃ known y f k m fuel, ∃ c : ℕ, ∃ next,
        At W (run W s t) S known y f k m ∧ test l known fuel k m c next = true ∧
        (AfterL W s t → Fresh W (run W s t) → Deep S (run W s t) → Clear W (run W s t) →
          slot (run W s t).site (run W s t).dir 4 4 ∈ S → Detail W (run W s t) S → ¬ Pair W (run W s t) → 106 ≤ c) ∧
        13 * both W s t S + 35 * entries W s t S + c ≤ 31 * switches W s t S + 91) ∧
      (roomAt W s t ∉ S → 13 * both W s t S + 35 * entries W s t S ≤ 31 * switches W s t S) := by
    intro t
    induction t with
    | zero =>
      have r0 : roomAt W s 0 = rightRoom s.site s.dir := rfl
      rw [r0]
      simp [out, both, switches, entries]
    | succ t ih =>
      have rs : roomAt W s (t + 1) = rightRoom (step W (run W s t)).site (step W (run W s t)).dir := rfl
      have ru : run W s (t + 1) = step W (run W s t) := rfl
      have stay := room_step W (run W s t)
      rw [time_succ,sw,en]
      by_cases inS : roomAt W s t ∈ S
      · obtain ⟨known, y, f, k, m, fuel, c, next, h, hg, -, le⟩ := ih.1 inS
        have hu := uncharged_run W he s _ (hS _ inS) t
        by_cases a : W ((run W s t).phase (run W s t).site) = .L
        · obtain ⟨l1,l2⟩ := left he hW h hu hg a
          simp only [inS, a, ite_true, true_or, true_and, not_true_eq_false, false_and, ite_false]
          refine ⟨fun yes => ?_, fun no => ?_⟩
          · have hnext : opp (run W s t).site (roomAt W s t) ∈ S := by
              rwa [roomAt_succ, ite_eq_left (show letterAt W s t = .L from a)] at yes
            rw [ite_eq_left hnext]
            obtain ⟨i,r,e,cr,tr⟩ := l2 (rs ▸ yes)
            obtain ⟨g1,g2⟩ := start book.safe e tr (rs ▸ yes)
            refine ⟨_, _, _, _, _, _, r.c, _, ru ▸ g1, g2, fun _ => boost (testAll e) tr, ?_⟩
            omega
          · have hnext : opp (run W s t).site (roomAt W s t) ∉ S := by
              rwa [roomAt_succ, ite_eq_left (show letterAt W s t = .L from a)] at no
            rw [ite_eq_right hnext]
            have := l1 (rs ▸ no)
            omega
        · obtain ⟨c9, fuel', m', x, g1, g2⟩ := right he hW h hu hg (not_L.mp a)
          have same : roomAt W s (t + 1) = roomAt W s t := by rw [rs, stay, ite_eq_right a]; rfl
          rw [same]
          simp only [inS,a,ite_false,or_self,true_and,not_true_eq_false,false_and]
          refine ⟨fun _ => ⟨_, _, _, _, _, _, c - debit known k, _, ru ▸ g1, g2, ?_, ?_⟩,
            fun no => no.elim⟩
          · rintro ⟨v,eq,l⟩
            have : v = t := by omega
            subst v
            exact absurd l a
          split
          · rename_i hn
            have := debit_ok h hn
            omega
          · omega
      · have le := ih.2 inS
        by_cases a : W ((run W s t).phase (run W s t).site) = .L
        · simp only [inS,a,ite_false,false_or,false_and,not_false_eq_true,true_and,and_true]
          refine ⟨fun yes => ?_, fun no => ?_⟩
          · simp only [yes,ite_true]
            obtain ⟨i,r,e,c,tr⟩ := opening he hW (run W s t) S a book.gates (boundary t a inS yes)
            obtain ⟨g1,g2⟩ := start book.safe e tr (rs ▸ yes)
            refine ⟨_, _, _, _, _, _, r.c, _, ru ▸ g1, g2, fun _ => boost (testAll e) tr, ?_⟩
            omega
          · simp only [no,ite_false]; omega
        · have same : roomAt W s (t + 1) = roomAt W s t := by rw [rs, stay, ite_eq_right a]; rfl
          rw [same]
          simp only [inS,ite_false,false_or,false_and,and_false]
          exact ⟨fun h => h.elim, fun _ => by omega⟩
  by_cases h : roomAt W s T ∈ S
  · obtain ⟨_, _, _, _, _, _, c, _, _, _, reserve, le⟩ := (main T).1 h
    have := reserve endL fresh deep clear aheadRoom details single
    omega
  · exact absurd inside h
end WordAnt.Paired
