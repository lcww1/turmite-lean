import TurmiteLean.Highways.FourLeftFourRight
import TurmiteLean.Parity.Returns
import TurmiteLean.Parity.ConfinedDuration
import TurmiteLean.Parity.PrefixReconstruction

/-! Physical discovery clocks for the blank four-colour walk and its doubled word. -/
namespace TurmiteLean.Highways.GrowthClock
open TurmiteLean.Parity
open FourLeftFourRight (word)

noncomputable abbrev T (i : Nat) := returnTime Parity.blank blank_blockAligned.finiteRotorSupport i
noncomputable abbrev field (i : Nat) := lapIter i Parity.blank
noncomputable abbrev circuit (i : Nat) := stageLap Parity.blank blank_blockAligned.finiteRotorSupport i
noncomputable abbrev L (i : Nat) := (circuit i).length
noncomputable abbrev model (i n : Nat) := run n (initial (field i) emptyVisited zeroCounters)
abbrev slow (t : Nat) := orbit word t
abbrev fast (t : Nat) := orbit llrr t

private theorem digit_turn :
    ∀ (a : Symbol) (m v : Fin 3) (pass : Fin 2),
      v.val < m.val → (m.val = 2 → parity a = 0) →
      word.turns[(2*a.val + pass.val*m.val + v.val) % 8]?.getD .left = rotorOf a := by decide

/-- State throughout either traversal of the same base contour. `pass` counts
already completed copies; the eight-symbol board stays literal throughout. -/
structure Follows (i : Nat) (pass : Fin 2) (start n : Nat) : Prop where
  cell : (slow (start+n)).cell = (model i n).cell
  heading : (slow (start+n)).heading = (model i n).heading
  colours : ∀ x, (slow (start+n)).symbols x =
    (2*((field i) x).val + pass.val*visitCount (field i) x + visitsBefore (field i) n x) % 8

private theorem traverse (i : Nat) (pass : Fin 2) (start : Nat) (base : Follows i pass start 0)
    (n : Nat) (hn : n ≤ L i) : Follows i pass start n := by
  induction n with
  | zero => exact base
  | succ n ih =>
    have prev := ih (by omega)
    let x := (model i n).cell
    have safe := stageH1 Parity.blank blank_blockAligned i
    have ordinary := prefix_invariant (field i) emptyVisited zeroCounters (circuit i) safe n (Nat.le_trans (Nat.le_succ n) hn)
    have site : (itinerary (field i) n).cell = x := (congrArg HalfEdge.cell ordinary.head).symm
    have bound : visitsBefore (field i) n x + 1 ≤ visitCount (field i) x := by
      rw [← (circuit i).occurrences_eq_visitCount]
      have eqn := visitsBefore_succ (field i) n x
      rw [site, ite_eq_left rfl] at eqn
      exact eqn ▸ visitsBefore_mono (field i) hn x
    have two := visitCount_le_two (field i) x
    have agree : word.turns[(slow (start+n)).read]?.getD .left = rotorOf ((model i n).symbols x) := by
      rw [State.read, prev.cell, prev.colours, ordinary.symbols, rotorOf_visits _ safe x _ bound]
      exact digit_turn ((field i) x) ⟨visitCount (field i) x,by omega⟩
        ⟨visitsBefore (field i) n x,by omega⟩ pass bound (safe x)
    have exit : turn (word.turns[(slow (start+n)).read]?.getD .left) (slow (start+n)).heading =
        exitSide (model i n) := by rw [agree, prev.heading]; rfl
    refine ⟨congr (congrArg neighbour prev.cell) exit,exit,?_⟩
    intro y
    change (if y = (slow (start+n)).cell then ((slow (start+n)).read+1)%8
            else (slow (start+n)).symbols y) = _
    rw [State.read,prev.cell,prev.colours,prev.colours,visitsBefore_succ,site]
    change (if y=x then _ else _) = _
    by_cases eqn : y=x
    · subst y; simp [Nat.add_assoc, x]
    · simp [eqn, Ne.symm eqn]

private theorem base_home (i : Nat) : AtOrigin (model i (L i)) := by
  rw [atOrigin_iff, (prefix_invariant (field i) emptyVisited zeroCounters (circuit i)
      (stageH1 Parity.blank blank_blockAligned i) _ (Nat.le_refl _)).head]
  exact (circuit i).period

private theorem second_start (i : Nat) (h : Follows i 0 (2*T i) (L i)) :
    Follows i 1 (2*T i+L i) 0 := by
  have home := base_home i
  refine ⟨h.cell.trans home.1,h.heading.trans home.2,?_⟩
  intro x
  have full : visitsBefore (field i) (L i) x = visitCount (field i) x := (circuit i).occurrences_eq_visitCount x
  simpa only [Nat.add_zero,visitsBefore_zero,Fin.val_zero,Fin.val_one, Nat.zero_mul,
    Nat.one_mul, full] using h.colours x

private theorem visits_full (i : Nat) (x : Cell) :
    visitsBefore (field i) (L i) x = visitCount (field i) x :=
  (circuit i).occurrences_eq_visitCount x

theorem aligned (i : Nat) : Follows i 0 (2*T i) 0 := by
  induction i with
  | zero => exact ⟨rfl,rfl, fun x => by simp [field,visitCount, visitsBefore_zero, T]; rfl⟩
  | succ i ih =>
    have one := traverse i 0 _ ih _ (Nat.le_refl _)
    have two := traverse i 1 _ (second_start i one) _ (Nat.le_refl _)
    have clock : 2*T (i+1) = (2*T i+L i)+L i := by
      rw [show T (i+1) = T i + L i from rfl]; omega
    have home := base_home i
    rw [clock]
    refine ⟨two.cell.trans home.1,two.heading.trans home.2,?_⟩
    intro x
    rw [Nat.add_zero,two.colours,visits_full,visitsBefore_zero,
      show field (i+1) = lapSymbols (field i) from lapIter_succ' _ _]
    simp only [Fin.val_one,Fin.val_zero,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
    change _ = (2*((((field i) x).val + visitCount (field i) x % 4)%4))%8
    omega

theorem both_passes (i n : Nat) (hn : n ≤ L i) :
    Follows i 0 (2*T i) n ∧ Follows i 1 (2*T i+L i) n := by
  have first := traverse i 0 _ (aligned i)
  exact ⟨first n hn,traverse i 1 _ (second_start i (first _ (Nat.le_refl _))) n hn⟩

theorem fast_parity (t : Nat) : fast t = ofParity (W Parity.blank t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step llrr (fast t) = ofParity (Parity.step (W Parity.blank t))
    rw [ih,ofParity_step]

private theorem fast_cell (i n : Nat) (hn : n ≤ L i) :
    (fast (T i+n)).cell = (model i n).cell := by
  rw [fast_parity]
  change (W Parity.blank (T i+n)).cell = _
  rw [W_returnTime_add Parity.blank blank_blockAligned]
  have a := prefix_invariant (field i) (visitedIter i Parity.blank emptyVisited)
    (countersIter i Parity.blank zeroCounters) (circuit i) (stageH1 _ blank_blockAligned i) n hn
  have b := prefix_invariant (field i) emptyVisited zeroCounters (circuit i)
    (stageH1 _ blank_blockAligned i) n hn
  exact congrArg HalfEdge.cell (a.head.trans b.head.symm)

theorem repeated_trace (i n : Nat) (hn : n ≤ L i) :
    (slow (2*T i+n)).cell = (fast (T i+n)).cell ∧
    (slow (2*T i+L i+n)).cell = (fast (T i+n)).cell := by
  have h := both_passes i n hn
  exact ⟨h.1.cell.trans (fast_cell i n hn).symm,h.2.cell.trans (fast_cell i n hn).symm⟩

private theorem prior_laps (i u : Nat) (hu : u < 2*T i) :
    ∃ v, v < T i ∧ (fast v).cell = (slow u).cell := by
  induction i generalizing u with
  | zero => change u < 0 at hu; omega
  | succ i ih =>
    change u < 2*(T i+L i) at hu
    change ∃ v, v < T i+L i ∧ _
    by_cases old : u < 2*T i
    · obtain ⟨v,hv,eqn⟩ := ih u old
      exact ⟨v,by omega,eqn⟩
    · by_cases first : u < 2*T i+L i
      · let k := u-2*T i
        have hk : k<L i := by dsimp [k]; omega
        exact ⟨T i+k,by omega,by simpa only [show 2*T i+k=u by dsimp [k]; omega] using
          (repeated_trace i k (by omega)).1.symm⟩
      · let k := u-(2*T i+L i)
        have hk : k<L i := by dsimp [k]; omega
        exact ⟨T i+k,by omega,by simpa only [show 2*T i+L i+k=u by dsimp [k]; omega] using
          (repeated_trace i k (by omega)).2.symm⟩

def FirstAt (w : Word) (x : Cell) (t : Nat) : Prop :=
  (orbit w t).cell=x ∧ ∀ u, u<t → (orbit w u).cell≠x

/-- Every first arrival, including the initial head, has an exact physical timestamp.
The second traversal contributes no previously unvisited cell. -/
theorem first_clock (i n : Nat) (hn : n < L i) (x : Cell) (first : FirstAt llrr x (T i+n)) :
    FirstAt word x (2*T i+n) := by
  refine ⟨(repeated_trace i n (by omega)).1.trans first.1,?_⟩
  intro u hu eqn
  by_cases old : u<2*T i
  · obtain ⟨v,hv,hcell⟩ := prior_laps i u old
    exact first.2 v (by omega) (hcell.trans eqn)
  · let k := u-2*T i
    have hk : k<n := by dsimp [k]; omega
    have clock : 2*T i+k=u := by dsimp [k]; omega
    exact first.2 (T i+k) (by omega) ((repeated_trace i k (by omega)).1.symm.trans (clock ▸ eqn))

theorem tour_at (t : Nat) : ∃ i n, t=T i+n ∧ n<L i := by
  obtain ⟨k,gt,least⟩ := exists_least_nat (fun k => t < T k)
    ⟨t+1, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (returnTime_ge _ _ _)⟩
  cases k with
  | zero => change t<0 at gt; omega
  | succ i =>
    have lower := least i (Nat.lt_succ_self i)
    change t<T i+L i at gt
    exact ⟨i,t-T i,by omega,by omega⟩

def Seen (w : Word) (t : Nat) (x : Cell) : Prop := ∃ u, u≤t ∧ (orbit w u).cell=x

/-- Cellwise inclusions for inclusive, actual physical time. -/
theorem footprint_sandwich (s : Nat) (x : Cell) :
    (Seen llrr (s/2) x → Seen word s x) ∧ (Seen word s x → Seen llrr s x) := by
  constructor
  · rintro ⟨v,hv,eqn⟩
    obtain ⟨i,n,rfl,hn⟩ := tour_at v
    exact ⟨2*T i+n,by omega,(repeated_trace i n (by omega)).1.trans eqn⟩
  · rintro ⟨u,hu,eqn⟩
    obtain ⟨i,n,half,hn⟩ := tour_at (u/2)
    have upper : u<2*(T i+L i) := by omega
    by_cases early : u<2*T i+L i
    · let k := u-2*T i
      have hk : k<L i := by dsimp [k]; omega
      have clock : 2*T i+k=u := by dsimp [k]; omega
      refine ⟨T i+k,by dsimp [k]; omega,?_⟩
      simpa only [clock] using (repeated_trace i k (by omega)).1.symm.trans (show (slow (2*T i+k)).cell=x by rw [clock]; exact eqn)
    · let k := u-(2*T i+L i)
      have hk : k<L i := by dsimp [k]; omega
      have clock : 2*T i+L i+k=u := by dsimp [k]; omega
      exact ⟨T i+k,by dsimp [k]; omega,(repeated_trace i k (by omega)).2.symm.trans (by rw [clock]; exact eqn)⟩

/-- A literal eight-colour blank prefix confined to m cells obeys a four-colour counting bound. -/
theorem confined_prefix (s : Nat) (carrier : List Cell) (nd : carrier.Nodup)
    (confined : ∀ u, u≤s → (slow u).cell ∈ carrier) :
    s < 4*carrier.length*4^carrier.length := by
  have small := confined_interval_duration_lt Parity.blank 0 (s/2) carrier (Nat.zero_le _) nd
    (by
      intro n _ hn
      have h := (footprint_sandwich s (fast n).cell).1 ⟨n,hn,rfl⟩
      obtain ⟨u,hu,eqn⟩ := h
      have mem := confined u hu
      rw [eqn] at mem
      simpa only [fast_parity,ofParity] using mem)
  simp only [Nat.sub_zero] at small
  have eqn : 4*carrier.length*4^carrier.length = 2*(2*carrier.length*4^carrier.length) := by
    simp only [Nat.mul_assoc]; omega
  omega

/-- The first-discovery lag below twice the base clock is at most twice the
number of distinct earlier cells. The carrier may be any list covering them. -/
theorem first_clock_error (t : Nat) (x : Cell) (first : FirstAt llrr x t)
    (earlier : List Cell) (covers : ∀ u, u<t → (fast u).cell ∈ earlier) :
    ∃ s, FirstAt word x s ∧ t≤s ∧ s≤2*t ∧ 2*t-s≤2*earlier.length := by
  obtain ⟨i,n,rfl,hn⟩ := tour_at t
  let sites := (List.range n).map (fun k => (itinerary (field i) k).cell)
  have mem : ∀ c ∈ sites, c ∈ earlier := by
    intro c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    have lt := List.mem_range.mp hk
    have p := prefix_invariant (field i) emptyVisited zeroCounters (circuit i)
      (stageH1 _ blank_blockAligned i) k (Nat.le_trans (Nat.le_of_lt lt) (Nat.le_of_lt hn))
    have here := (fast_cell i k (by omega)).trans (congrArg HalfEdge.cell p.head)
    exact here ▸ covers (T i+k) (by omega)
  have cnt : ∀ c, sites.countP (fun y => decide (y=c)) ≤ 2 := by
    intro c
    simp only [sites,List.countP_map]
    change visitsBefore (field i) n c ≤ 2
    exact Nat.le_trans (visitsBefore_mono _ (Nat.le_of_lt hn) c)
      ((visits_full i c).symm ▸ visitCount_le_two (field i) c)
  have cap := length_le_two_mul earlier sites mem cnt
  simp only [sites,List.length_map,List.length_range] at cap
  exact ⟨2*T i+n,first_clock i n hn x first,by omega,by omega,by omega⟩

/-- At any physical offset in a doubled tour the visited set is exactly one
base prefix. During the second traversal this prefix is the entire tour. -/
theorem footprint_at_offset (i k : Nat) (hk : k ≤ 2*L i) (x : Cell) :
    Seen word (2*T i+k) x ↔ Seen llrr (T i + min k (L i)) x := by
  constructor
  · rintro ⟨u,hu,eqn⟩
    by_cases old : u < 2*T i
    · obtain ⟨v,hv,here⟩ := prior_laps i u old
      exact ⟨v,by omega,here.trans eqn⟩
    · by_cases early : u ≤ 2*T i+L i
      · let n := u-2*T i
        have hn : n ≤ L i := by dsimp [n]; omega
        have clock : 2*T i+n=u := by dsimp [n]; omega
        exact ⟨T i+n,by dsimp [n]; omega,(repeated_trace i n hn).1.symm.trans (clock ▸ eqn)⟩
      · let n := u-(2*T i+L i)
        have hn : n ≤ L i := by dsimp [n]; omega
        have clock : 2*T i+L i+n=u := by dsimp [n]; omega
        exact ⟨T i+n,by dsimp [n]; omega,(repeated_trace i n hn).2.symm.trans (clock ▸ eqn)⟩
  · rintro ⟨v,hv,eqn⟩
    by_cases old : v < T i
    · have past := (footprint_sandwich (2*T i) x).1 ⟨v,by omega,eqn⟩
      obtain ⟨u,hu,here⟩ := past
      exact ⟨u,by omega,here⟩
    · let n := v-T i
      have hn : n ≤ L i := by dsimp [n]; omega
      have clock : T i+n=v := by dsimp [n]; omega
      exact ⟨2*T i+n,by dsimp [n]; omega,(repeated_trace i n hn).1.trans (clock ▸ eqn)⟩

end TurmiteLean.Highways.GrowthClock
