import Board
import Thin

/-! Shells about a landing and cuts about the origin, on the same literal prefix. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror
open Ant hiding norm step run face
open Window hiding walk

def gap (a b : P) := max (a.1-b.1).natAbs (a.2-b.2).natAbs

def offset (x y : ℤ) := max (y-x).toNat (x-y-1).toNat

private theorem oneAxis (x y : ℤ) :
    max (offset x y) (offset x (y-1)) = (x-y).natAbs ∧
    offset x y ≤ offset x (y-1) + 1 ∧ offset x (y-1) ≤ offset x y + 1 := by
  unfold offset; omega

/-- The distance of a face from the four faces touching the landing. -/
def ringAt (p f : P) : ℕ := max (offset p.1 f.1) (offset p.2 f.2)

def borderSite (p z : P) := ringAt p (ends z).1 ≠ ringAt p (ends z).2

theorem radial (p z : P) :
    max (ringAt p (ends z).1) (ringAt p (ends z).2) = gap p z ∧
    (ringAt p (ends z).1 ≤ ringAt p (ends z).2 + 1) ∧
    (ringAt p (ends z).2 ≤ ringAt p (ends z).1 + 1) := by
  obtain ⟨a,b,c⟩ := oneAxis p.1 z.1
  obtain ⟨e,f,g⟩ := oneAxis p.2 z.2
  unfold ends
  split <;> simp only [nw, ringAt, gap, ← a, ← e] <;> omega

def patch (p : P) (m T : ℕ) := (sitesRead world T).filter (fun z => gap p z ≤ m)

/-- The subset of reads which are crossings of one of the first m borders. -/
noncomputable def A (p : P) (m T : ℕ) := by
  classical
  exact ∑ z ∈ (patch p m T).filter (borderSite p), turnsOf world T z

theorem cut_inclusion {p : P} {m d T : ℕ} (far : d+m < Ant.norm p) :
    patch p m T ⊆ band d T := by
  intro z hz
  obtain ⟨mem,h⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨mem, ?_⟩
  by_contra! a
  have hj := (box_iff z d).mpr a
  simp only [box,Finset.mem_product,Finset.mem_Icc] at hj
  unfold Ant.norm at far
  unfold gap at h
  omega

theorem shell_le_cut {p : P} {m d T : ℕ} (far : d+m < Ant.norm p) :
    A p m T ≤ C d T := by
  classical
  unfold A C total
  apply Finset.sum_le_sum_of_subset
  exact Finset.Subset.trans (Finset.filter_subset _ _) (cut_inclusion far)

/-- The actual landing, expressed in the reflected frame. -/
def landing (T : ℕ) := (Window.walk world T).p

theorem landing_radius {T : ℕ} (ht : First T) : Ant.norm (landing T) = R T := by
  have l (t : ℕ) : Ant.norm (landing t) = RRRLL.dist (RRRLL.run start t).site start.site := by
    have e : landing t = ((RRRLL.run start t).site.1 + 0,
        (RRRLL.run start t).site.2) := ((RRRLL.rel_shifted 0 start).run t).site
    rw [e]
    simp [Ant.norm,RRRLL.dist,start]
  have le (t : ℕ) : Ant.norm (landing t) ≤ R t := by
    rw [l,sameRadius]
    exact Finset.le_sup (f := fun u => RRRLL.dist (RRRLL.run start u).site start.site)
      (Finset.mem_range.mpr (Nat.lt_succ_self t))
  refine le_antisymm (le T) ?_
  by_contra! h
  obtain ⟨u,mem,mx⟩ := Finset.exists_mem_eq_sup (Finset.range (T+1))
    (Finset.nonempty_range_iff.mpr (by omega)) (fun t => RRRLL.dist (RRRLL.run start t).site start.site)
  have e : R T = Ant.norm (landing u) := by rw [l,sameRadius]; exact mx
  have lt := Finset.mem_range.mp mem
  have hn : u ≠ T := by intro a; rw [a] at e; omega
  by_cases z : u = 0
  · subst u
    have : Ant.norm (landing 0) = 0 := by decide +kernel
    omega
  have := ht.2 u (by omega) (by omega)
  have := le u
  omega

theorem record_shell {T d m : ℕ} (ht : First T) (hm : d+m < R T) :
    A (landing T) m T ≤ C d T := shell_le_cut (by rwa [landing_radius ht])

theorem score_price (d T : ℕ) :
    4 * snapshot d T = (C d T:ℤ) - (8*(I d T:ℤ) - 19*(C d T:ℤ)) := by
  rw [snapshot_eq]; ring

theorem price_test (d T : ℕ) : Good d T ↔
    4*(C d T:ℤ) ≤ 5*(8*(I d T:ℤ) - 19*(C d T:ℤ)) + 40*((H d T:ℤ) - I d T) := by
  unfold Good; omega

end TurmiteLean.Highways.PhaseOne
