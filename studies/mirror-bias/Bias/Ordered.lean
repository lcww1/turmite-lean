import Bias.Confinement
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

abbrev path (f : Tiles) := follow f home

structure Ended (f : Tiles) (n : ℕ) : Prop where
  top : ∀ j < n, 0 ≤ (path f j).1.2
  stop : (path f n).1.2 < 0

def reads (f : Tiles) (n : ℕ) (c : Cell) :=
  ∑ j ∈ Finset.range n, ind ((path f j).1 = c)

theorem finish {z} (h : Walk f home z) :
    ∃ n, Ended f n ∧ ∀ c, (c,f c) ∈ z ↔ reads f n c % 2 = 1 := by
  suffices ∀ {p z}, Walk f p z → ∃ n, (∀ j < n, 0 ≤ (follow f p j).1.2) ∧
      (follow f p n).1.2 < 0 ∧ ∀ c, (c,f c) ∈ z ↔
        (∑ j ∈ Finset.range n, ind ((follow f p j).1 = c)) % 2 = 1 by
    obtain ⟨n,a,b,d⟩ := this h
    exact ⟨n,⟨a,b⟩,d⟩
  intro p z u
  induction u with
  | stop t => exact ⟨0,by simp,t,by simp⟩
  | @step p z t _ ih =>
    obtain ⟨n,a,b,d⟩ := ih
    have g (k : ℕ) : follow f p (k+1) = follow f (next f p) k := by
      rw [Nat.add_comm,follow_add];rfl
    refine ⟨n+1,?_,by rw [g];exact b,?_⟩
    · rintro (_|j) hj
      · exact t
      · rw [g];exact a j (by omega)
    intro c
    rw [Finset.mem_symmDiff,Finset.mem_singleton,d,Finset.sum_range_succ']
    simp only [g,show follow f p 0 = p from rfl,Prod.mk.injEq]
    by_cases e : p.1 = c
    · subst c
      simp [ind]
      omega
    · simp [e,Ne.symm e,ind]

theorem different {n a b} (h : Ended f n) (u : a < b) (l : b ≤ n) :
    path f a ≠ path f b := by
  intro e
  have eq : path f (a+(n-b)) = path f n := by
    rw [show path f (a+(n-b)) = follow f (path f a) (n-b) from follow_add ..,e,
      ← follow_add, Nat.add_sub_of_le l]
  have t := h.top (a+(n-b)) (by omega)
  rw [eq] at t
  exact (not_lt_of_ge t) h.stop

theorem readCard (f : Tiles) (n : ℕ) (c : Cell) :
    reads f n c = ((Finset.range n).filter fun j => (path f j).1 = c).card := by
  classical
  symm
  calc
    _ = ∑ _j ∈ (Finset.range n).filter (fun j => (path f j).1 = c), 1 := by simp
    _ = _ := by
      rw [Finset.sum_filter]
      unfold reads
      exact Finset.sum_congr rfl fun j _ => by
        by_cases e : (path f j).1 = c <;> simp [ind,e]

theorem atMostTwo {n} (h : Ended f n) (c : Cell) : reads f n c ≤ 2 := by
  let s := (Finset.range n).filter fun j => (path f j).1 = c
  have e : reads f n c = s.card := by
    exact readCard ..
  rw [e]
  let b (j : ℕ) := decide ((path f j).2 = .north ∨ (path f j).2 = .east)
  have a : Set.InjOn b (s : Set ℕ) := by
    intro i hi j hj same
    obtain ⟨x,r⟩ := Finset.mem_filter.mp hi
    obtain ⟨y,t⟩ := Finset.mem_filter.mp hj
    have m : path f i = path f j := by
      have p : Proper (path f i) := proper_follow f i
      have q : Proper (path f j) := proper_follow f j
      unfold Proper at p q
      rw [r] at p
      rw [t] at q
      refine Prod.ext (r.trans t.symm) ?_
      unfold b at same
      cases u : (path f i).2 <;> cases v : (path f j).2 <;>
        simp [u,v] at p q same ⊢ <;> omega
    simp only [Finset.mem_range] at x y
    rcases lt_trichotomy i j with l|l|l
    · exact (different h l y.le m).elim
    · exact l
    · exact (different h l x.le m.symm).elim
  rw [← Finset.card_image_of_injOn a]
  simpa using (Finset.card_le_univ (s.image b))

theorem hitReads {n} (h : Ended f n) (c : Cell) : Hit f c ↔ 0 < reads f n c := by
  simp only [readCard,Finset.card_pos,Finset.Nonempty,Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨j,e,t⟩
    exact ⟨j,lt_of_not_ge fun l => (not_lt_of_ge (t n l)) h.stop,e⟩
  · rintro ⟨j,l,e⟩
    exact ⟨j,e,fun k hk => h.top k (by omega)⟩

end
end TurmiteLean.Redraw.Probability.Bias
