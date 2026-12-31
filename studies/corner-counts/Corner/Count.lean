import Corner.Coverage
import Corner.SeedRun
import Corner.ShortRun
namespace TurmiteLean.EvenDilation.Corner
open TurmiteLean.Highways
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem sixAll : Exhaustive seed 14840 :=
  certify (by decide) (by decide) SeedRun.run14840 (by decide +kernel) (by decide +kernel)
theorem fourAll : Exhaustive short 14512 :=
  certify (by decide) (by decide) ShortRun.run14512 (by decide +kernel) (by decide +kernel)

def dedup : List Row → List Row
  | [] => []
  | z::zs =>
    let rest := dedup zs
    if z ∈ rest then rest else z::rest

theorem dedup_mem (z : Row) (zs : List Row) : z ∈ dedup zs ↔ z ∈ zs := by
  induction zs generalizing z with
  | nil => simp [dedup]
  | cons x xs ih =>
    rw [dedup]
    split
    · rename_i h
      rw [List.mem_cons,ih z]
      exact ⟨Or.inr,fun v => v.elim (fun e => e.symm ▸ (ih x).mp h) id⟩
    · simp [ih]

theorem dedup_ok (zs : List Row) : (dedup zs).Nodup := by
  induction zs with
  | nil => exact List.nodup_nil
  | cons z zs ih =>
    rw [dedup]; split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

def support (w : Word) (k : Nat) := dedup (catalogue w k)
def counts (xs : List Row) : Nat × Nat × Nat × Nat × Nat :=
  let n := fun s => (xs.filter (fun z => decide (z.dir = s))).length
  (n .north,n .east,n .south,n .west,xs.length)

theorem size296 : counts (support seed 2) = (88,73,62,73,296) := by decide +kernel
theorem size130 : counts (support short 2) = (42,31,26,31,130) := by decide +kernel
theorem size201 : counts (support short 3) = (68,47,39,47,201) := by decide +kernel

def ExactCount (v : Word) (limit n e s w total : Nat) : Prop :=
  ∃ zs : List Row, zs.Nodup ∧ counts zs = (n,e,s,w,total) ∧
    (∀ z, Appears v z ↔ z ∈ zs) ∧
    (∀ z ∈ zs, ∃ u, u < limit ∧ Records (orbit v u) z)

theorem exactOf {v : Word} {t k n e s w total : Nat} (hk : 0 < k)
    (H : Exhaustive v t) (hc : counts (support v k) = (n,e,s,w,total)) :
    ExactCount (dilate v (2*k) (by omega)) (k*t) n e s w total :=
  ⟨support v k,dedup_ok _,hc,fun z => ((H k hk z).1).trans (dedup_mem z _).symm,
    fun z h => (H k hk z).2 ((dedup_mem z _).mp h)⟩

/-- All and only the 296 rows, each witnessed before 29,680 moves. -/
theorem exactly296 : ExactCount rule 29680 88 73 62 73 296 :=
  exactOf (k:=2) (by decide) sixAll size296

theorem exactly130 : ExactCount (dilate short 4 (by decide)) 29024 42 31 26 31 130 :=
  exactOf (k:=2) (by decide) fourAll size130

theorem exactly201 : ExactCount (dilate short 6 (by decide)) 43536 68 47 39 47 201 :=
  exactOf (k:=3) (by decide) fourAll size201

end TurmiteLean.EvenDilation.Corner

