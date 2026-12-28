import Ports
/-! A cut-independent two-port return restriction for the actual blank walk. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Frame
open Ant Window
variable {g : Frame} {T t : ℕ}

/-- A and B are consecutive input ports, C and D have not switched.
One of C and D has not even been read. The walk is not stopped on f. -/
structure Exposed (g : Frame) (T : ℕ) : Prop where
  away : Off g.f T
  cQuiet : Quiet g.c T
  dQuiet : Quiet g.e T
  thin : Blank g.c T ∨ Blank g.e T

theorem noC (h : g.Exposed T) (lt : t ≤ T) : ¬g.AtC t := by
  intro u
  have l : t < T := lt.lt_of_ne (by rintro rfl; exact h.away u.1)
  have z : point t = g.c := at_port u
  have a : g.AtD (t+1) := stay u (h.cQuiet _ l z)
  have k : t+1 < T := by
    by_contra! b
    have eq : t+1=T := by omega
    rw [eq] at a
    exact h.away a.1
  exact h.thin.elim (fun b => b _ l z) (fun b => b _ k (at_port a))

theorem noD (h : g.Exposed T) (lt : t ≤ T) : ¬g.AtD t := by
  intro u
  cases t with
  | zero => exact g.start u.1
  | succ t =>
    obtain ⟨z,k⟩ := prior u
    exact noC h (by omega : t ≤ T) (k (h.cQuiet _ (by omega) z))

theorem noA (h : g.Exposed T) (lt : t ≤ T) : ¬g.AtA t := by
  intro u
  cases t with
  | zero => exact g.start u.1
  | succ t =>
    have e : right (right (right (right g.i))) = g.i := by cases g.i <;> rfl
    unfold AtA at u
    rw [← e] at u
    obtain ⟨z,k⟩ := prior u
    exact noD h (by omega : t ≤ T) (k (h.dQuiet _ (by omega) z))

theorem active (h : g.Exposed T) (lt : t ≤ T) (v : g.AtB t) : t < T ∧ switch t := by
  have m := lt.lt_of_ne (by rintro rfl; exact h.away v.1)
  exact ⟨m, by by_contra k;exact noC h (by omega : t+1 ≤ T) (stay v k)⟩

theorem fromB (h : g.Exposed T) (lt : t < T) (v : point t = g.b) (away : ¬g.AtB t) :
    ¬ switch t := fun s => noC h lt (enter g.even v away s)

theorem fromA (h : g.Exposed T) (lt : t < T) (v : point t = g.a) (jump : switch t) :
    g.AtB (t+1) ∧ t+1 < T ∧ switch (t+1) := by
  have k := enter g.even v (noA h lt.le) jump
  exact ⟨k,active h lt k⟩

/-- A direct passage on unwrapped clocks k = 3 or k = 4, corresponding
to literal colours 2 and 3. The second read is forced one move later. -/
structure Pass (g : Frame) (k t : ℕ) : Prop where
  atA : point t = g.a
  intoFace : ¬g.AtA t
  onB : g.AtB (t+1)
  oldA : pixel t g.a = k
  oldB : pixel (t+1) g.b = k
  switchA : switch t
  switchB : switch (t+1)

def Twin (g : Frame) (T : ℕ) := ∃ i j, i+1 < j ∧ j+1 < T ∧ g.Pass 3 i ∧ g.Pass 4 j

/-- Inductive states at times away from port B until a double passage. -/
def Stage (g : Frame) (t : ℕ) :=
    (pixel t g.a ≤ 3 ∧ pixel t g.b ≤ 3) ∨
    (pixel t g.a = 4 ∧ pixel t g.b = 4 ∧ ∃ i, i+1 < t ∧ g.Pass 3 i)

theorem advance (h : g.Exposed T) (lt : t < T) (v : point t = g.a) (jump : switch t)
    (u : g.Stage t) :
    t+2 ≤ T ∧ ¬g.AtB (t+2) ∧ (g.Stage (t+2) ∨ g.Twin T) := by
  obtain ⟨b,mt,y⟩ := fromA h lt v jump
  have p : point (t+1) = g.b := at_port b
  have u1 : pixel (t+1) g.b = pixel t g.b := by rw [tick,v,ite_eq_right g.diff.symm,add_zero]
  have u2 : pixel (t+2) g.a = pixel t g.a + 1 := by
    rw [tick,p,ite_eq_right g.diff,add_zero,tick,v,ite_eq_left rfl]
  have u3 : pixel (t+2) g.b = pixel t g.b + 1 := by rw [tick,p,ite_eq_left rfl,u1]
  refine ⟨mt,fun z => leaves b y z.1,?_⟩
  have r := (phase_at v).mp jump
  have s := (phase_at p).mp y
  rcases u with ⟨i,j⟩|⟨i,j,k,w,a⟩
  · exact .inl (.inr ⟨by omega,by omega,t,by omega,
        ⟨v,noA h lt.le,b,by omega,by omega,jump,y⟩⟩)
  · exact .inr ⟨k,t,w,mt,a,⟨v,noA h lt.le,b,i,u1.trans j,jump,y⟩⟩

theorem skip (h : g.Exposed T) (lt : t < T) (off : ¬g.AtB t)
    (k : point t = g.a → ¬switch t) (u : g.Stage t) :
    ¬g.AtB (t+1) ∧ g.Stage (t+1) := by
  refine ⟨fun b => noA h lt.le ((prior b).2 (k (prior b).1)),?_⟩
  have c : g.a = point t → pixel t g.a % 5 < 3 :=
    fun e => Nat.lt_of_not_ge (fun a => k e.symm ((phase_at e.symm).mpr a))
  have d : g.b = point t → pixel t g.b % 5 < 3 :=
    fun e => Nat.lt_of_not_ge (fun a => fromB h lt e.symm off ((phase_at e.symm).mpr a))
  unfold Stage
  rw [tick,tick]
  rcases u with ⟨x,y⟩|⟨x,y,i,j,p⟩
  · left
    constructor
    · split
      · next k => have := c k;omega
      · omega
    · split
      · next k => have := d k;omega
      · omega
  · right
    have m : g.a ≠ point t := fun e => by have := c e;omega
    have n : g.b ≠ point t := fun e => by have := d e;omega
    rw [ite_eq_right m,ite_eq_right n]
    exact ⟨by omega,by omega,i,by omega,p⟩

theorem scan {t : ℕ} (h : g.Exposed T) (le : t ≤ T) (away : ¬g.AtB t) (u : g.Stage t) :
    g.Stage T ∨ g.Twin T := by
  by_cases eq : t=T
  · exact .inl (eq ▸ u)
  have l : t<T := by omega
  by_cases z : point t = g.a ∧ switch t
  · obtain ⟨k,p,r⟩ := advance h l z.1 z.2 u
    rcases r with a|a
    · exact scan h k p a
    · exact .inr a
  · obtain ⟨p,r⟩ := skip h l away (fun m n => z ⟨m,n⟩) u
    exact scan h (by omega : t+1 ≤ T) p r
termination_by T-t
decreasing_by all_goals omega

theorem classify (h : g.Exposed T) : g.Stage T ∨ g.Twin T :=
  scan h (Nat.zero_le _) (fun b => g.start b.1) (.inl ⟨by change 1 ≤ 3;decide,by change 1 ≤ 3;decide⟩)

end TurmiteLean.Highways.PhaseOne.Returns.Frame
