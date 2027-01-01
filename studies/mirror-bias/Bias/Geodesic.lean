import Bias.Triples
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {s : Rotor} {x y : Cell} {ds : List Cell} {d : Cell}

def tileBetween (u v : Cell) : Cell := (min u.1 v.1,min u.2 v.2)

theorem bondData {c : Cell} (h : link s c x y) :
    y-x ∈ diagonals ∧ tileBetween x y = c := by
  obtain ⟨i,j⟩ := c
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    by_cases e : rising s (i,j) <;>
    simp [lo,hi,e,diagonals,tileBetween,Prod.ext_iff]

inductive Via (s : Rotor) (f : Tiles) (x : Cell) : Cell → ℕ → Prop where
  | nil : Via s f x x 0
  | step {u v c n} : Via s f x u n → f c = s → link s c u v → Via s f x v (n+1)

def tip (x : Cell) : List Cell → Cell
  | [] => x
  | d::l => tip x l + d

inductive Short (s : Rotor) (f : Tiles) (x : Cell) : List Cell → Prop where
  | nil : Short s f x []
  | cons {l d c} : Short s f x l → f c = s → link s c (tip x l) (tip x (d::l)) →
      (∀ n, Via s f x (tip x (d::l)) n → l.length + 1 ≤ n) → Short s f x (d::l)

theorem viaShort {n : ℕ} (h : Via s f x y n)
    (m : ∀ j, Via s f x y j → n ≤ j) :
    ∃ ds, Short s f x ds ∧ tip x ds = y ∧ ds.length = n := by
  induction h with
  | nil => exact ⟨[],.nil,rfl,rfl⟩
  | @step u y c n h e l ih =>
    obtain ⟨ds,t,b,a⟩ := ih fun j w => Nat.le_of_succ_le_succ (m _ (.step w e l))
    have r : tip x ((y-u)::ds) = y := by rw [tip,b,add_comm,sub_add_cancel]
    refine ⟨_,.cons t e ?_ ?_,r,by simp [a]⟩
    · rw [b,r];exact l
    · rw [a,r];exact m

theorem findShort (h : Joined s f x y) : ∃ ds, Short s f x ds ∧ tip x ds = y := by
  have a : ∃ n, Via s f x y n := by
    induction h with
    | here => exact ⟨0,.nil⟩
    | step _ e l ih =>
      obtain ⟨n,z⟩ := ih
      exact ⟨n+1,.step z e l⟩
  obtain ⟨ds,t,r,_⟩ := viaShort (Nat.find_spec a) (fun _ => Nat.find_min' a)
  exact ⟨ds,t,r⟩

theorem shortVia (h : Short s f x ds) : Via s f x (tip x ds) ds.length := by
  induction h with
  | nil => exact .nil
  | cons _ e l _ ih => exact .step ih e l

theorem shortTail (h : Short s f x (d::ds)) : Short s f x ds := by
  cases h;assumption

theorem shortMin (h : Short s f x (d::ds)) :
    ∀ n, Via s f x (tip x (d::ds)) n → ds.length + 1 ≤ n := by
  cases h;assumption

theorem shortDir (h : Short s f x (d::ds)) : d ∈ diagonals := by
  cases h with
  | cons _ _ l _ => simpa [tip] using (bondData l).1

theorem shortFar (h : Short s f x ds) : taxicab (tip x ds-x) ≤ 2*ds.length := by
  induction h with
  | nil => simp [tip,taxicab]
  | @cons l d c t e b m ih =>
    have z := shortDir (Short.cons t e b m)
    simp only [diagonals,Finset.mem_insert,Finset.mem_singleton] at z
    rcases z with rfl|rfl|rfl|rfl <;>
      simp only [tip,taxicab,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
        List.length_cons] at * <;> omega

end
end TurmiteLean.Redraw.Probability.Bias
