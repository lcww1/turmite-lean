import TapeProof
import Compute
namespace Sweeper.Memory

def S (i : Nat) := tsum 0 0 i

theorem seedCap (i : Nat) :
    S i + 24*i + 922 ≤ S (i+1) ∧ S (i+1) ≤ S i + 24*i + 1082 := by
  unfold S
  rw [stepTime i 0 0 (by decide)]
  have h : (0+i)%3=0 ∨ (0+i)%3=1 ∨ (0+i)%3=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> simp only [clockQ] <;> omega

theorem seedBracket (t : Nat) : ∃ i, S i ≤ t ∧ t < S (i+1) := by
  induction t with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ t ih =>
    obtain ⟨i,h₁,h₂⟩ := ih
    by_cases r : t+1 < S (i+1)
    · exact ⟨i,by omega,r⟩
    · have := seedCap (i+1)
      exact ⟨i+1,by omega,by omega⟩

theorem seedMono {i j : Nat} (h : i ≤ j) : S i ≤ S j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih => change S i ≤ S (k+1); have := seedCap k; omega

theorem seedSpan
    {i t : Nat} (l : S i ≤ t) (u : t < S (i+1)) :
    let r := runP t (prepared)
    (0:Int) - 3*i - 2 ≤ r.x ∧ r.x ≤ (0:Int) - 3*i + 47 := by
  have a := forever i 0 0 (0:Int) (-14:Int) _ (by decide) (good_ideal _ _ _)
  let v := runP (S i) (prepared)
  let w := initQ ((0+i)%3) (0+i)
  have b : v.x = (0:Int)-3*i+w.x ∧ v.y = (-14:Int)-↑(asum 0 i)+w.y ∧ v.h=w.h ∧
      Good ((0:Int)-3*i) ((-14:Int)-↑(asum 0 i)) w.g v.p := by
    simp only [show (initQ 0 0).x=0 by rfl,Int.add_zero] at a
    exact a
  have h : t-S i < clockQ ((0+i)%3) (0+i) := by
    have ht : S (i+1) = S i + clockQ ((0+i)%3) (0+i) := stepTime i 0 0 (by decide)
    omega
  have c := cycle_prefix ((0+i)%3) (0+i) (t-S i) (by omega) h
    ((0:Int)-3*i) ((-14:Int)-↑(asum 0 i)) v.p b.2.2.2
  have e : (⟨v.p,(0:Int)-3*i+w.x,(-14:Int)-↑(asum 0 i)+w.y,w.h⟩ : PSt) = v := by
    rw [← b.1,← b.2.1,← b.2.2.1]
  have rt : runP t (prepared) = runP (t-S i) v := by
    unfold v
    rw [← runP_add, Nat.add_sub_of_le l]
  dsimp only
  rw [rt,← e]
  exact c

theorem plantedCleared {i : Nat} (h : 20114 ≤ i) (nz : colour prepared i ≠ 0) : Prior i := by
  obtain ⟨k,l,u⟩ := seedBracket i
  have ge : 17 ≤ k := by
    by_cases e : k+1 ≤ 17
    · have b := seedMono e
      have c : S 17 = 20114 := by decide +kernel
      omega
    omega
  have bound := (seedSpan l u).2
  have r : Due prepared i 0 := ⟨nz,fun j hj => by omega⟩
  have z : prepared.p (runP (i+0) prepared).x (runP (i+0) prepared).y = 0 := by
    rw [Nat.add_zero]
    apply (good_ideal (initial0 0).g 0 (-14)).2.1
    omega
  exact (due_write _ r z).2

theorem seedEnd : SeedEnd := by
  obtain ⟨ok,last⟩ := Prod.mk.inj computed
  have v := valid _ ok
  constructor
  · have w := v.witness
    rw [last] at w
    rcases w with h|⟨i,r,p⟩
    · omega
    · rw [show 1863=i by omega]
      exact p
  · intro i le _ nz
    by_cases k : 20114 ≤ i
    · exact plantedCleared k nz
    apply Classical.byContradiction
    intro m
    have := v.past i (by omega) ⟨nz,m⟩
    omega

/- A single statement of exact onset for agreement of all live sites.
   Time is the number of completed moves, immediately before the next read. -/
def SameFrom (t : Nat) := ∀ u, t ≤ u → ∀ d, Live real (D+u) d ↔ Live prepared u d

theorem sharp (e : Entry) (p : Prefix) (t : Nat) : SameFrom t ↔ 1864 ≤ t := by
  have o := observations e p
  constructor
  · intro h
    by_cases b : t ≤ 1863
    · have m := lastFailure o seedEnd
      exact False.elim (m.2 ((h 1863 b 0).mp m.1))
    omega
  · intro h u k d
    exact earlyLive o seedEnd u d (by omega)

theorem transfer (e : Entry) (p : Prefix) (t d b : Nat) (h : 1864 ≤ t) :
    (Live real (D+t) d ↔ Live prepared t d) ∧
    (Link real (D+t) d b ↔ Link prepared t d b) ∧ dist real (D+t) d = dist prepared t d := by
  have o := observations e p
  exact ⟨earlyLive o seedEnd t d (by omega),earlyLink o seedEnd t d b (by omega),earlyDistance o t d⟩

end Sweeper.Memory
#print axioms Sweeper.Memory.seedEnd
#print axioms Sweeper.Memory.sharp
#print axioms Sweeper.Memory.transfer
