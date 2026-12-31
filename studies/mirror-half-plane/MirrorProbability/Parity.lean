import MirrorProbability.Ports
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Ports
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section
open Classical

def mark (x : Tiles) (n : ℕ) := if Cross x (-(n:ℤ)) then 1 else (0:ℕ)
def crosses (x : Tiles) : ℕ → ℕ
  | 0 => 0
  | n+1 => crosses x n + mark x n

def EVEN : Set Tiles := {x | ∀ᶠ n in atTop, crosses x n % 2 = 0}

theorem crosses_meas (n : ℕ) : Measurable (fun x => crosses x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable (fun x => mark x n) := Measurable.ite (cross_meas _)
      measurable_const measurable_const
    exact (measurable_of_countable (fun p : ℕ × ℕ => p.1+p.2)).comp (ih.prodMk h)

theorem even_meas : MeasurableSet EVEN := by
  have E : EVEN = ⋃ m : ℕ, ⋂ n : ℕ, {x | crosses x (m+n)%2 = 0} := by
    ext x
    simp only [EVEN,mem_ofPred_eq,eventually_atTop,mem_iUnion,mem_iInter]
    constructor
    · rintro ⟨m,h⟩; exact ⟨m,fun n => h _ (by omega)⟩
    · rintro ⟨m,h⟩
      exact ⟨m,fun n hn => by simpa [Nat.add_sub_of_le hn] using h (n-m)⟩
  rw [E]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n =>
    (crosses_meas (m+n)) (Set.to_countable {a : ℕ | a%2 = 0}).measurableSet

theorem shifted_cross (x : Tiles) (n : ℕ) :
    Cross (shift 1 x) (-((n+1:ℕ):ℤ)) ↔ ∃ j, 1 < j ∧ Arc x (-(n:ℤ)) j := by
  constructor
  · rintro ⟨j,h,p⟩
    exact ⟨j+1,by omega,by simpa using p.slide⟩
  · rintro ⟨j,h,p⟩
    exact ⟨j-1,by omega,(arc_move _ _ _ _).mpr (by simpa using p)⟩

theorem first_mark {x : Tiles} {j : ℤ} (a : Arc x 1 j) :
    mark (shift 1 x) 0 = if 1 < j then 1 else 0 := by
  have e : Cross (shift 1 x) 0 ↔ 1 < j := by
    constructor
    · rintro ⟨k,h,p⟩
      have l := (arc_move x 0 k 1).mp p
      rw [zero_add] at l
      have := a.unique l
      omega
    · intro h
      exact ⟨j-1,by omega,(arc_move _ _ _ _).mpr (by simpa using a)⟩
  simp [mark,e]

theorem mark_rule {x : Tiles} {j : ℤ} (a : Arc x 1 j) (n : ℕ) :
    mark x n = mark (shift 1 x) (n+1) + (if -(n:ℤ) = j then 1 else 0) := by
  by_cases eq : -(n:ℤ) = j
  · have b : Arc x (-(n:ℤ)) 1 := by rw [eq];exact a.symm
    have p : Cross x (-(n:ℤ)) := ⟨1,by decide,b⟩
    have q : ¬ Cross (shift 1 x) (-((n+1:ℕ):ℤ)) := by
      rw [shifted_cross]
      rintro ⟨k,h,w⟩
      have := b.unique w
      omega
    unfold mark
    rw [ite_eq_left p,ite_eq_right q,ite_eq_left eq]
  · have e : Cross x (-(n:ℤ)) ↔ Cross (shift 1 x) (-((n+1:ℕ):ℤ)) := by
      rw [shifted_cross]
      constructor
      · rintro ⟨k,h,w⟩
        have ne : k ≠ 1 := by rintro rfl;exact eq (w.symm.unique a)
        exact ⟨k,by omega,w⟩
      · rintro ⟨k,h,w⟩;exact ⟨k,by omega,w⟩
    unfold mark
    rw [ite_eq_right eq,Nat.add_zero,propext e]

theorem crosses_rule {x : Tiles} {j : ℤ} (a : Arc x 1 j) (n : ℕ) :
    crosses x n + (if 1 < j then 1 else 0) =
    crosses (shift 1 x) (n+1) + (if -(n:ℤ) < j ∧ j ≤ 0 then 1 else 0) := by
  induction n with
  | zero => simp [crosses,first_mark a]
  | succ n ih =>
    rw [crosses.eq_2 x n, crosses.eq_2 (shift 1 x) (n+1), mark_rule a]
    split_ifs at * <;> omega

def Normal (x : Tiles) : Prop :=
  (∃ j, Arc x 1 j) ∧ ∀ᶠ n : ℕ in atTop, ¬Cross x (-(n:ℤ))

theorem stabilizes {x : Tiles} (good : Normal x) :
    ∃ c, ∀ᶠ n in atTop, crosses x n = c := by
  obtain ⟨m,h⟩ := eventually_atTop.mp good.2
  refine ⟨crosses x m,eventually_atTop.mpr ⟨m,?_⟩⟩
  intro n l
  induction n,l using Nat.le_induction with
  | base => rfl
  | succ k l ih => simp [crosses,ih,mark,h k l]

theorem flips {x : Tiles} (g : Normal x) (g' : Normal (shift 1 x)) :
    shift 1 x ∈ EVEN ↔ x ∉ EVEN := by
  obtain ⟨c,hc⟩ := stabilizes g
  obtain ⟨d,hd⟩ := stabilizes g'
  have member {z : Tiles} (b : ℕ) (e : ∀ᶠ i in atTop, crosses z i = b) :
      z ∈ EVEN ↔ b%2 = 0 := by
    constructor
    · intro he
      obtain ⟨n,hn,h⟩ := (e.and (show ∀ᶠ i in atTop, crosses z i%2 = 0 from he)).exists
      rwa [← hn]
    · intro h
      exact e.mono fun i hi => by rw [hi,h]
  obtain ⟨j,a⟩ := g.1
  obtain ⟨m,h⟩ := eventually_atTop.mp hd
  obtain ⟨n,p,q⟩ := (hc.and (eventually_ge_atTop (m+j.natAbs+1))).exists
  have rel := crosses_rule a n
  rw [p,h (n+1) (by omega)] at rel
  have ne := a.ne
  rw [member d hd]
  change d%2 = 0 ↔ ¬x ∈ EVEN
  rw [member c hc]
  split_ifs at rel <;> omega

theorem shift_add (x : Tiles) (i j : ℤ) : shift i (shift j x) = shift (i+j) x := by
  funext c
  simp [shift,move,add_assoc]

theorem contradiction_normal (v : Word) (h : ∀ᵐ x ∂plane v, Normal x) : False := by
  have all : ∀ᵐ x ∂plane v, ∀ i : ℤ, Normal (shift i x) :=
    ae_all_iff.mpr fun i => (shift_preserves v i).quasiMeasurePreserving.ae h
  apply no_stripes v EVEN even_meas
  intro k odd
  filter_upwards [all] with x hx
  have step (i : ℤ) : shift (i+1) x ∈ EVEN ↔ shift i x ∉ EVEN := by
    rw [add_comm i 1,← shift_add]
    exact flips (hx i) (by rw [shift_add];exact hx _)
  have two (i : ℤ) : shift (i+2) x ∈ EVEN ↔ shift i x ∈ EVEN := by
    rw [show i+2 = i+1+1 by omega,step,step,not_not]
  have pair (j : ℤ) : shift (2*j) x ∈ EVEN ↔ x ∈ EVEN := by
    induction j using Int.induction_on with
    | zero =>
      have z : shift 0 x = x := by funext c; simp [shift,move]
      rw [mul_zero,z]
    | succ i ih => rw [show 2*((i:ℤ)+1) = 2*i+2 by omega,two,ih]
    | pred i ih =>
      rw [← two (2*(-(i:ℤ)-1)),show 2*(-(i:ℤ)-1)+2 = 2*(-(i:ℤ)) by omega,ih]
  apply propext
  change shift k x ∈ EVEN ↔ x ∉ EVEN
  rw [show k = 2*(k/2)+1 by omega, step, pair]

end
end TurmiteLean.Redraw.Probability.Ports
