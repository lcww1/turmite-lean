import TurmiteLean.Highways.ClockSquares.Detours

namespace TurmiteLean.Highways.ClockSquares
open SquareCircuit SquareAtlas GrowingStrips

def originCourse (l : Layout) : Course := ⟨l.early++l.late,0,l.linear,64⟩

theorem measured_new {l : Layout} (v : l.Valid) {d : Entry} (ok : ready l d=true)
    {w : Word} (a : Agrees d.opening w) {q : Cursor} {s : Law} (h : measure (originCourse l) q=some s) (n : Nat) :
    (⟨(orbit w (d.start+s.time n)).cell,(orbit w (d.start+s.time n)).heading⟩ : Pose)=s.pose n := by
  cases hq : resolve (originCourse l) q with
  | none => simp [measure,hq] at h
  | some b =>
    simp [measure,hq] at h
    subst s
    have same : resolve (course l d) q=some b := hq
    have m := measured (follows v ok a) (show measure (course l d) q=some (formula (course l d) q b) by simp [measure,same]) n
    simpa [formula,course,originCourse,Law.time,Law.pose,Course.time,Nat.add_assoc] using m

/-- Each patch includes the last common pose before the split and the first
common pose after it. All intermediate poses differ. -/
structure Patch where
  target : Nat
  reference : Nat
  slope : Nat
  sites : List (Cursor × Cursor)

def Patch.targetTime (p : Patch) (n : Nat) := p.target+p.slope*n+64*n*n
def Patch.refTime (p : Patch) (n : Nat) := p.reference+p.slope*n+64*n*n
def Patch.edge (p : Patch) (i : Nat) := i==0 || i+1==p.sites.length

def paired (l : Layout) (r : Circuit) (p : Patch) (i : Nat) (v : Cursor × Cursor) : Bool :=
  match measure (originCourse l) v.1,measure (oldCourse r) v.2 with
  | some a,some b =>
    decide (a.start=p.target+i ∧ b.start=p.reference+i ∧ a.linear=p.slope ∧ b.linear=p.slope ∧
      a.quadratic=64 ∧ b.quadratic=64 ∧ a.drift=b.drift ∧ (decide (a.base=b.base))=p.edge i)
  | _,_ => false

def patchOK (l : Layout) (r : Circuit) (p : Patch) : Bool :=
  decide (2<p.sites.length) && (List.range p.sites.length).all (fun i => p.sites[i]?.any (paired l r p i))

theorem patch_exact {l : Layout} (v : l.Valid) {d : Entry} (ok : ready l d=true)
    {w : Word} (a : Agrees d.opening w) {r : Circuit} (ref : Certified r) {p : Patch} (h : patchOK l r p=true)
    (n i : Nat) (hi : i<p.sites.length) :
    let t := d.start+p.targetTime n+i
    let s := p.refTime n+i
    ((orbit w t).cell=(orbit r.opening s).cell ∧ (orbit w t).heading=(orbit r.opening s).heading) ↔
      i=0 ∨ i+1=p.sites.length := by
  simp only [patchOK,Bool.and_eq_true] at h
  obtain ⟨_,hs⟩ := h
  have one := List.all_eq_true.mp hs i (List.mem_range.mpr hi)
  rw [List.getElem?_eq_getElem hi] at one
  change paired l r p i p.sites[i]=true at one
  cases left : measure (originCourse l) p.sites[i].1 with
  | none => simp [paired,left] at one
  | some u =>
    cases right : measure (oldCourse r) p.sites[i].2 with
    | none => simp [paired,left,right] at one
    | some j =>
      simp only [paired,left,right,decide_eq_true_eq] at one
      obtain ⟨ut,jt,us,js,uq,jq,drift,edge⟩ := one
      have pu := measured_new v ok a left n
      have pj := measured (follows_old ref) right n
      rw [show u.time n=p.targetTime n+i by simp [Law.time,Patch.targetTime,ut,us,uq]; omega] at pu
      rw [show j.time n=p.refTime n+i by simp [Law.time,Patch.refTime,jt,js,jq]; omega] at pj
      dsimp only
      rw [Nat.add_assoc d.start]
      change (_ ∧ _) ↔ _
      rw [← Pose.mk.injEq,pu,pj]
      have eqbase : u.pose n=j.pose n ↔ u.base=j.base := by
        have inj (x y : Pose) (v : Cell) : moved x v=moved y v ↔ x=y := by
          cases x; cases y; simp [moved,Prod.ext_iff]
        simp only [Law.pose,drift,inj]
      rw [eqbase]
      simpa [Patch.edge] using congrArg (·=true) edge |>.to_iff

end TurmiteLean.Highways.ClockSquares
