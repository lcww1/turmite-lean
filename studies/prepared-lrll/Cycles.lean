import Transfer
import Frames

/-!
Physical head times and bounding rectangles for Henrique Balieiro's Start05
under reflection. Side witnesses may occur at different offsets. The next
entrance is the landing of this cycle, outside its half-open box.
-/
namespace TurmiteLean.Highways.PreparedLRLL

def tick (k : Nat) := 5515 + 1228*k + 64*k*(k-1)
def duration (k : Nat) := 1228 + 128*k
def site (k i : Nat) := (path (tick k + i)).cell

theorem next_tick (k : Nat) : tick (k+1) = tick k + duration k := by
  have prev : 64*k*(k-1) + 64*k = 64*k*k := by
    cases k with
    | zero => decide
    | succ k => rw [Nat.succ_sub_one, ← Nat.mul_succ]
  unfold tick duration
  rw [Nat.add_sub_cancel, Nat.mul_add 64 k 1, Nat.add_mul, Nat.mul_add 1228 k 1]
  omega

theorem length_eq (k : Nat) :
    (FourColourAnt.word Start05.cert.bs k).length = duration k := by
  rw [Start05.proved.cycle_len, Start05.numbers.2.1, Start05.numbers.2.2, Nat.mul_comm k]
  rfl

theorem clock_eq (k : Nat) :
    FourColourAnt.total Start05.cert.steps + FourColourAnt.lapStart Start05.cert.bs k = tick k := by
  induction k with
  | zero => rw [Start05.numbers.1]; rfl
  | succ k ih => rw [FourColourAnt.lapStart, ← Nat.add_assoc, ih, length_eq, next_tick]

theorem entrance (k : Nat) :
    (path (tick k)).cell = (-22 - 2*(k:Int), -13 - 2*(k:Int)) ∧
    (path (tick k)).heading = .west := by
  have h := entrances _ Start05.cert_ok _ _ poses k
  rw [clock_eq] at h
  change (source (tick k)).pose = _ at h
  constructor
  · rw [position, h]
    simp only [FourColourAnt.Pose.shift, Prod.mk.injEq]
    constructor <;> omega
  · have hd := congrArg FourColourAnt.Pose.dx h
    rw [← all_times] at hd
    simp only [encode, flipState, FourColourAnt.Pose.shift] at hd
    cases he : (path (tick k)).heading <;> rw [he] at hd <;>
      first | rfl | simp [flipSide, pose] at hd

theorem landing (k : Nat) :
    site k (duration k) = (-24 - 2*(k:Int), -15 - 2*(k:Int)) ∧
    (path (tick k + duration k)).heading = .west := by
  unfold site
  rw [← next_tick, (entrance (k+1)).1]
  refine ⟨?_, (entrance (k+1)).2⟩
  apply Prod.ext <;> simp only <;> omega

structure ExactBox (k n : Nat) (w e s u : Int) : Prop where
  inside : ∀ i < n, w ≤ (site k i).1 ∧ (site k i).1 ≤ e ∧
    s ≤ (site k i).2 ∧ (site k i).2 ≤ u
  west : ∃ i < n, (site k i).1 = w
  east : ∃ i < n, (site k i).1 = e
  south : ∃ i < n, (site k i).2 = s
  north : ∃ i < n, (site k i).2 = u

private theorem reflected (k i : Nat) :
    let z := FourColourAnt.pos Start05.cert.rule
      (FourColourAnt.start Start05.cert.initColor Start05.cert.px Start05.cert.py) (tick k + i)
    site k i = (-z.1,z.2) := position _

theorem half_open (k : Nat) :
    ExactBox k (duration k) (-23-2*(k:Int)) (20+2*(k:Int)) (-20-2*(k:Int)) (21+2*(k:Int)) := by
  constructor
  · intro i hi
    have h := Start05.proved.cycle_in_box k i (by rwa [length_eq])
    rw [clock_eq] at h
    rw [reflected]
    change -20 + (k:Int)*(-2) ≤ _ ∧ _ ≤ 23 + (k:Int)*2 ∧
      -20 + (k:Int)*(-2) ≤ _ ∧ _ ≤ 21 + (k:Int)*2 at h
    simp only
    omega
  · obtain ⟨i,hi,h⟩ := Start05.proved.cycle_hits_east k
    rw [length_eq] at hi
    rw [clock_eq] at h
    refine ⟨i,hi,?_⟩
    rw [reflected]
    change _ = 23 + (k:Int)*2 at h
    simp only
    omega
  · obtain ⟨i,hi,h⟩ := Start05.proved.cycle_hits_west k
    rw [length_eq] at hi
    rw [clock_eq] at h
    refine ⟨i,hi,?_⟩
    rw [reflected]
    change _ = -20 + (k:Int)*(-2) at h
    simp only
    omega
  · obtain ⟨i,hi,h⟩ := Start05.proved.cycle_hits_south k
    rw [length_eq] at hi
    rw [clock_eq] at h
    refine ⟨i,hi,?_⟩
    rw [reflected]
    change _ = -20 + (k:Int)*(-2) at h
    simp only
    omega
  · obtain ⟨i,hi,h⟩ := Start05.proved.cycle_hits_north k
    rw [length_eq] at hi
    rw [clock_eq] at h
    refine ⟨i,hi,?_⟩
    rw [reflected]
    change _ = 21 + (k:Int)*2 at h
    simp only
    omega

theorem inclusive (k : Nat) :
    ExactBox k (duration k + 1) (-24-2*(k:Int)) (20+2*(k:Int)) (-20-2*(k:Int)) (21+2*(k:Int)) := by
  have b := half_open k
  constructor
  · intro i hi
    by_cases h : i = duration k
    · rw [h, (landing k).1]
      simp only
      omega
    · have := b.inside i (by omega)
      omega
  · exact ⟨duration k, Nat.lt_succ_self _, congrArg Prod.fst (landing k).1⟩
  · obtain ⟨i,hi,h⟩ := b.east
    exact ⟨i, by omega, h⟩
  · obtain ⟨i,hi,h⟩ := b.south
    exact ⟨i, by omega, h⟩
  · obtain ⟨i,hi,h⟩ := b.north
    exact ⟨i, by omega, h⟩

def Size (k n : Nat) (width height : Int) : Prop :=
  ∃ w e s u, ExactBox k n w e s u ∧ e-w+1 = width ∧ u-s+1 = height

theorem regular (k : Nat) :
    tick (k+1) = tick k + (1228+128*k) ∧
    Size k (1228+128*k) (44+4*(k:Int)) (42+4*(k:Int)) ∧
    Size k (1228+128*k+1) (45+4*(k:Int)) (42+4*(k:Int)) :=
  ⟨next_tick k, ⟨_,_,_,_,half_open k, by omega, by omega⟩,
    ⟨_,_,_,_,inclusive k, by omega, by omega⟩⟩

end TurmiteLean.Highways.PreparedLRLL
