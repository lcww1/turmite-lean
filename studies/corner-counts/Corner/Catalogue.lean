import Corner.Profile
namespace TurmiteLean.EvenDilation.Corner
open TurmiteLean.Highways
set_option maxHeartbeats 2000000

open HalfLap

structure Row where
  dir : Side
  A : Nat
  B : Nat
  C : Nat
  D : Nat
  deriving Repr, DecidableEq

def target : Side → Position
  | .north => home
  | .east => ea
  | .south => so
  | .west => we

def readRow (s : State) (h : Side) : Row :=
  ⟨h, s.symbols a, s.symbols b, s.symbols c, s.symbols d⟩

def Records (s : State) (z : Row) : Prop :=
  pose s = target z.dir ∧ readRow s z.dir = z

def enabled (f : Flags) (t : Rotor) : Side → Bool
  | .north => true
  | .east | .west => f.east
  | .south => f.south t

def row (k n i j m : Nat) (f : Flags) (s t : Rotor) (h : Side) : Row :=
  let M := 2*k*n
  let p := k*i+m*f.x
  let q := k*j+m*f.y
  let u := f.u s
  let v := f.v t
  match h with
  | .north => ⟨h,p%M,q%M,q%M,p%M⟩
  | .east => ⟨h,(p+u)%M,(q+v)%M,q%M,p%M⟩
  | .south => ⟨h,(p+f.x)%M,(q+f.y)%M,q%M,p%M⟩
  | .west => ⟨h,(p+f.x)%M,(q+f.y)%M,(q+(f.y-v))%M,(p+(f.x-u))%M⟩

variable {r : Cell → Rotor} {L : Nat}

theorem westPrefix (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {j : Nat} (hj : j < L) (e : follow r home j = we) :
    (flags r).east = true ∧ visits r j a = (flags r).x ∧ visits r j b = (flags r).y ∧
    visits r j c = (flags r).y - (flags r).v (r b) ∧
    visits r j d = (flags r).x - (flags r).u (r a) := by
  obtain ⟨hp,ee⟩ := eastWest C sym hj e
  have hh : L-j < L := by omega
  have pre := eastPrefix C sym hh ee
  have late : L/2 ≤ j := by have := atEast C sym hh ee; omega
  have X := suffix C sym (j:=L-j) (by omega) a
  have Y := suffix C sym (j:=L-j) (by omega) b
  rw [show L-(L-j) = j by omega,pre.1,countA] at X
  rw [show L-(L-j) = j by omega,pre.2,countB] at Y
  change visits r j d + _ = _ at X
  change visits r j c + _ = _ at Y
  refine ⟨(marking ea).mpr ⟨L-j,ee⟩,?_,?_,by omega,by omega⟩
  · rw [upperDone C sym (by decide : 0 ≤ a.2) late (by omega),countA]
  · rw [upperDone C sym (by decide : 0 ≤ b.2) late (by omega),countB]

theorem rowFormula (C : Closed r L) (sym : ∀ x, r (mirror x) = r x)
    {σ : Cell → Nat} (mir : ∀ x, σ (mirror x) = σ x) (k n m j : Nat) (hj : j < L)
    (h : Side) (e : follow r home j = target h) :
    enabled (flags r) (r b) h = true ∧
    readRow ⟨(follow r home j).1,(follow r home j).2,fun x =>
      (k*σ x + m*passes r x + visits r j x) % (2*k*n)⟩ h =
      row k n (σ a) (σ b) m (flags r) (r a) (r b) h := by
  have mc : σ c = σ b := mir b
  have md : σ d = σ a := mir a
  have pc : passes r c = passes r b := passes_mirror C sym b
  have pd : passes r d = passes r a := passes_mirror C sym a
  simp only [readRow,mc,md,pc,pd,countA,countB]
  cases h with
  | north =>
    have eq : j = 0 := C.distinct hj C.positive e
    rw [eq]; simp [enabled,visits_zero,row]
  | east =>
    have lt := atEast C sym hj e
    have pr := eastPrefix C sym hj e
    refine ⟨(marking ea).mpr ⟨j,e⟩,?_⟩
    rw [pr.1,pr.2,below C sym (by omega) (show c.2 < 0 by decide),
        below C sym (by omega) (show d.2 < 0 by decide)]
    simp [row]
  | south =>
    have eq := atMid C sym hj e
    refine ⟨atSouth C ⟨j,e⟩,?_⟩
    rw [upperDone C sym (by decide : 0 ≤ a.2) (by omega) (by omega),
        upperDone C sym (by decide : 0 ≤ b.2) (by omega) (by omega),countA,countB,
        below C sym (by omega) (show c.2 < 0 by decide),
        below C sym (by omega) (show d.2 < 0 by decide)]
    simp [row]
  | west =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := westPrefix C sym hj e
    exact ⟨h1,by rw [h2,h3,h4,h5]; rfl⟩

def allFlags : List Flags :=
  [⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,⟨false,true,true⟩,
   ⟨true,false,false⟩,⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,true⟩]
def dirs : List Side := [.north,.east,.south,.west]
theorem memFlags (f : Flags) : f ∈ allFlags := by
  obtain ⟨u,v,w⟩ := f; cases u <;> cases v <;> cases w <;> decide
theorem memDirs (s : Side) : s ∈ dirs := by cases s <;> decide

def catalogue (w : Word) (k : Nat) : List Row :=
  let n := w.turns.length
  let idx := List.range (2*n)
  idx.flatMap fun i => idx.flatMap fun j =>
    let s := letter w (i/2)
    let t := letter w (j/2)
    (allFlags.filter (fun f => decide (legal s t i j f))).flatMap fun f =>
      (List.range k).flatMap fun m =>
        (dirs.filter (enabled f t)).map (row k n i j m f s t)

theorem upperStart (w : Word) {σ : Cell → Nat} (A : Admissible w σ)
    (M : ∀ x, σ (mirror x) = σ x) (k : Nat) (hk : 0 < k) (t : Nat) (z : Row)
    (H : Records (ant w σ k hk t) z) : z ∈ catalogue w k := by
  obtain ⟨i,m,q,hm,hq,rfl⟩ := exists_round A k hk t
  rw [ant_state A k hk i m q hm (by omega)] at H
  let τ := board w σ i
  let f := flags (letters w τ)
  have B : Admissible w τ := A.board i
  have mir : ∀ x, τ (mirror x) = τ x := board_mirror A M i
  have sym : ∀ x, letters w τ (mirror x) = letters w τ x := by
    intro x; simp only [letters,mir]
  obtain ⟨en,eq⟩ := rowFormula B.closed sym mir k w.turns.length m q hq z.dir H.1
  unfold catalogue
  refine List.mem_flatMap.mpr ⟨τ a,List.mem_range.mpr (B.valid a),?_⟩
  refine List.mem_flatMap.mpr ⟨τ b,List.mem_range.mpr (B.valid b),?_⟩
  refine List.mem_flatMap.mpr ⟨f,List.mem_filter.mpr ⟨memFlags f,decide_eq_true (allowed B sym)⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨m,List.mem_range.mpr hm,?_⟩
  exact List.mem_map.mpr ⟨z.dir,List.mem_filter.mpr ⟨memDirs _,en⟩,eq.symm.trans H.2⟩

/-- No time bound. Every record of a paired blank rule lies in the finite list. -/
theorem upper (w : Word) (k : Nat) (hk : 0 < k) (t : Nat) (z : Row)
    (H : Records (orbit (dilate w (2*k) (by omega)) t) z) :
    z ∈ catalogue w k := by
  rw [← ant_blank w k hk] at H
  exact upperStart w (σ:=fun _ => 0) (uniform_start w 0 (by have := length_pos w; omega))
    (fun _ => rfl) k hk t z H

def seed : Word := ⟨[.right,.right,.left],by decide⟩
def rule : Word := ⟨[.right,.right,.right,.right,.right,.right,.right,.right,
                    .left,.left,.left,.left],by decide⟩
theorem spelling : rule = dilate seed (2*2) (by decide) := rfl
theorem bound (t : Nat) (z : Row) (H : Records (orbit rule t) z) :
    z ∈ catalogue seed 2 := upper seed 2 (by decide) t z H

end TurmiteLean.EvenDilation.Corner

