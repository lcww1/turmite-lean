import Corner.Visits
namespace TurmiteLean.EvenDilation.Corner
open TurmiteLean.Highways
set_option maxHeartbeats 2000000

open HalfLap

/-- Extra entry at A, eastward and westward entries at B. -/
structure Flags where
  extra : Bool
  east : Bool
  west : Bool
  deriving DecidableEq, Repr

def legal (u v : Rotor) (i j : Nat) (f : Flags) : Prop :=
  (u = .right → f.east = true) ∧
  (u = .left → f.east = f.extra) ∧
  (u = .right → v = .right → f.extra = false ∧ f.west = false) ∧
  (v = .right → f.west = true → f.east = true) ∧
  (f.extra = true → i % 2 = 0) ∧
  (f.east = true → f.west = true → j % 2 = 0) ∧
  (f.east = false → f.west = true → i % 2 = j % 2)

instance (u v : Rotor) (i j : Nat) (f : Flags) : Decidable (legal u v i j f) := by
  unfold legal; infer_instance

def Flags.x (f : Flags) := 1 + f.extra.toNat
def Flags.y (f : Flags) := f.east.toNat + f.west.toNat
def Flags.u (_f : Flags) (t : Rotor) := if t = .right then 1 else 2
def Flags.v (f : Flags) (t : Rotor) := if t = .right then f.west.toNat else 0
def Flags.south (f : Flags) (t : Rotor) := if t = .right then f.east else f.west

open Classical in
noncomputable def mark (r : Cell → Rotor) (p : Position) : Bool :=
  if OnContour r p then true else false
noncomputable def flags (r : Cell → Rotor) : Flags := ⟨mark r da, mark r ea, mark r wb⟩

variable {r : Cell → Rotor} {L : Nat}
@[simp] theorem marking (p : Position) : mark r p = true ↔ OnContour r p := by simp [mark]
theorem value (p : Position) : (mark r p).toNat = ind (OnContour r p) := by
  by_cases h : OnContour r p <;> simp [ind,mark,h]
theorem onHome : OnContour r home := ⟨0,rfl⟩
theorem countA (r : Cell → Rotor) : passes r a = (flags r).x := by
  have H : passes r a = ind (OnContour r home) + ind (OnContour r da) :=
    passes_two r proper_home
  rw [H,ind_true onHome,Flags.x,flags]; simp only [value]
theorem countB (r : Cell → Rotor) : passes r b = (flags r).y := by
  have H : passes r b = ind (OnContour r ea) + ind (OnContour r wb) :=
    passes_two r (p:=ea) (by simp [Proper,ea,b])
  rw [H,Flags.y,flags]; simp only [value]

theorem atSouth (C : Closed r L) (h : OnContour r so) :
    (flags r).south (r b) = true := by
  cases hb : r b with
  | right =>
    have he := C.on_next (p:=ea)
    rw [southFromE hb] at he
    exact (marking ea).mpr (he.mp h)
  | left =>
    have he := C.on_next (p:=wb)
    rw [southFromW hb] at he
    exact (marking wb).mpr (he.mp h)

theorem parityAB {w : Word} {σ : Cell → Nat} {l : Position → Nat}
    (K : IsCertificate w σ l) (hl : letters w σ a = .left)
    (h : OnContour (letters w σ) wb) : σ a % 2 = σ b % 2 := by
  have A : σ a % 2 = (l home + l da) % 2 := K.cell _ proper_home
  have B : σ b % 2 = (l ea + l wb) % 2 := K.cell ea (by simp [Proper,ea,b])
  have D := K.along da (by simp [Proper,da,a])
  rw [eastFromDA hl] at D
  have := K.on_contour h
  omega

theorem allowed {w : Word} {σ : Cell → Nat} (A : Admissible w σ)
    (sym : ∀ x, letters w σ (mirror x) = letters w σ x) :
    legal (letters w σ a) (letters w σ b) (σ a) (σ b) (flags (letters w σ)) := by
  let r := letters w σ
  have C := A.closed
  obtain ⟨l,K⟩ := A.certified
  have right : r a = .right → OnContour r ea := fun h =>
    ⟨1,eastFromA h⟩
  refine ⟨fun h => (marking ea).mpr (right h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have e := C.on_next (p:=da)
    rw [eastFromDA h] at e
    change mark (letters w σ) ea = mark (letters w σ) da
    apply Bool.eq_iff_iff.mpr
    simp only [marking]; exact e
  · intro h g
    have E := RRonly C sym h g
    simp [flags,mark,E.1,E.2]
  · intro h g
    have E := westForcesSouth C ((marking wb).mp g)
    have he := C.on_next (p:=ea)
    rw [southFromE h] at he
    exact (marking ea).mpr (he.mp E)
  · intro h; apply even_of_two_passes K; rw [countA,Flags.x,h]; rfl
  · intro h g; apply even_of_two_passes K; rw [countB,Flags.y,h,g]; rfl
  · intro h g
    have hl : r a = .left := by
      cases e : r a with
      | left => rfl
      | right =>
        have H : (flags (letters w σ)).east = true := (marking ea).mpr (right e)
        simp [h] at H
    exact parityAB K hl ((marking wb).mp g)

/-- The upper counts strictly before the eastward entry. -/
theorem eastPrefix (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j < L) (e : follow r home j = ea) :
    visits r j a = (flags r).u (r a) ∧ visits r j b = (flags r).v (r b) := by
  have pos : 0 < j := by
    cases j with
    | zero => exact absurd e (by simp [follow,home,ea,b])
    | succ => omega
  have A : visits r j a = ind (Seen r j home) + ind (Seen r j da) :=
    visits_two r j proper_home
  have B : visits r j b = ind (Seen r j ea) + ind (Seen r j wb) :=
    visits_two r j (p:=ea) (by simp [Proper,ea,b])
  have fresh : ¬ Seen r j ea := by
    rintro ⟨i,hi,g⟩
    have := C.distinct (by omega) hj (g.trans e.symm)
    omega
  rw [A,B,ind_true (show Seen r j home from ⟨0,pos,rfl⟩),ind_false fresh]
  constructor
  · cases ha : r a with
    | right =>
      have lt : 1 < L := by omega
      have eq : j = 1 := C.distinct hj lt (e.trans (eastFromA ha).symm)
      have no : ¬ Seen r j da := by
        rintro ⟨i,hi,g⟩
        rw [show i=0 by omega] at g; exact absurd g (by simp [follow,home,da,a])
      rw [ind_false no]; rfl
    | left =>
      have yes : Seen r j da := by
        cases j with
        | zero => omega
        | succ i => exact ⟨i,by omega,next_injective r (e.trans (eastFromDA ha).symm)⟩
      rw [ind_true yes]; rfl
  · cases hb : r b with
    | right =>
      rw [ind_congr (wbFirst C sym hj e hb),Nat.zero_add]
      exact (value wb).symm
    | left => rw [ind_false (wbLast C sym hj e hb)]; rfl

end TurmiteLean.EvenDilation.Corner

