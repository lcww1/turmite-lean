import TurmiteLean.Highways.Memory.Remote

/-! A positive literal power keeps the starting phase. Colour comparison is
by projection, so a nonzero root read is also nonzero on every power. -/
namespace TurmiteLean.Highways.Short
open Memory

def blocks (w : Word) (k : Nat) := (List.replicate k w.turns).flatten

theorem length_blocks (w : Word) (k : Nat) : (blocks w k).length=k*w.turns.length := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    have eq : blocks w (k+1) = w.turns ++ blocks w k := by simp [blocks,List.replicate_succ]
    rw [eq,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

def power (w : Word) (k : Nat) (hk : 0<k) : Word :=
  ⟨blocks w k, List.length_pos_iff.mp (by rw [length_blocks]; exact Nat.mul_pos hk (List.length_pos_iff.mpr w.nonempty))⟩

theorem read_block (w : Word) (k i : Nat) (hi : i<(blocks w k).length) :
    (blocks w k)[i]?=w.turns[i%w.turns.length]? := by
  induction k generalizing i with
  | zero => simp [blocks] at hi
  | succ k ih =>
    have eq : blocks w (k+1) = w.turns ++ blocks w k := by simp [blocks,List.replicate_succ]
    rw [eq,List.length_append] at hi
    rw [eq]
    by_cases h : i<w.turns.length
    · rw [List.getElem?_append_left h,Nat.mod_eq_of_lt h]
    · rw [List.getElem?_append_right (Nat.le_of_not_gt h),ih _ (by omega),
          ← Nat.mod_eq_sub_mod (Nat.le_of_not_gt h)]

variable (w : Word) (k : Nat) (hk : 0<k)

structure Projects (m : Nat) (big small : State) : Prop where
  cell : big.cell=small.cell
  heading : big.heading=small.heading
  ink : ∀ z, big.symbols z % m=small.symbols z

theorem projected (t : Nat) : Projects w.turns.length
    (walk (power w k hk) blank t) (walk w blank t) := by
  induction t with
  | zero => exact ⟨rfl,rfl,fun _ => Nat.zero_mod _⟩
  | succ t ih =>
    have idx : old (power w k hk) blank t % w.turns.length=old w blank t := by
      unfold old State.read
      rw [ih.ink,ih.cell]
    have l := read_block w k _ (read_valid (valid_blank (power w k hk)) t)
    rw [idx] at l
    have h : dir (power w k hk) blank (t+1)=dir w blank (t+1) := by
      rw [next_dir,next_dir]
      unfold letter
      rw [show (power w k hk).turns=blocks w k from rfl,l,show dir (power w k hk) blank t=dir w blank t from ih.heading]
    have p : pos (power w k hk) blank t=pos w blank t := ih.cell
    refine ⟨?_,h,?_⟩
    · change pos _ _ (t+1)=pos _ _ (t+1)
      rw [next_pos,next_pos,p,h]
    · intro z
      change ink _ _ (t+1) z % _=ink _ _ (t+1) z
      rw [next_ink,next_ink,p]
      split
      · have dvd : w.turns.length ∣ (power w k hk).turns.length := by
          change _ ∣ (blocks w k).length
          rw [length_blocks]
          exact Nat.dvd_mul_left _ _
        rw [Nat.mod_mod_of_dvd _ dvd,← Nat.mod_add_mod,idx]
      · exact ih.ink _

theorem same_path : pos (power w k hk) blank = pos w blank :=
  funext fun t => (projected w k hk t).cell

theorem same_translation (a p : Nat) (v : Cell) :
    Translates (power w k hk) blank a p v ↔ Translates w blank a p v := by
  unfold Translates
  rw [same_path]

theorem same_highway : Highway (power w k hk) blank ↔ Highway w blank := by
  simp only [Highway,same_translation]

theorem carries_long_read (D t : Nat) (h : LongRead w blank D t) :
    LongRead (power w k hk) blank D t := by
  obtain ⟨ne,away⟩ := h
  refine ⟨?_,?_⟩
  · intro zero
    apply ne
    have proj := projected w k hk t
    have ink := proj.ink (walk (power w k hk) blank t).cell
    rw [proj.cell] at ink
    unfold old State.read at *
    rw [proj.cell] at zero
    rw [zero,Nat.zero_mod] at ink
    exact ink.symm
  · rw [same_path]
    exact away

theorem same_bounded_memory (both : Mixed w) :
    BoundedMemory (power w k hk) blank ↔ BoundedMemory w blank := by
  have mixed : Mixed (power w k hk) := by
    constructor
    · exact List.mem_flatten.mpr ⟨_,List.mem_replicate.mpr ⟨Nat.ne_of_gt hk,rfl⟩,both.1⟩
    · exact List.mem_flatten.mpr ⟨_,List.mem_replicate.mpr ⟨Nat.ne_of_gt hk,rfl⟩,both.2⟩
  rw [← highway_iff_memory mixed (valid_blank _) paint_blank,
      ← highway_iff_memory both (valid_blank _) paint_blank,same_highway]

def LRL : Word := ⟨[.left,.right,.left],by decide⟩
def LRR : Word := ⟨[.left,.right,.right],by decide⟩
def LRLL : Word := ⟨[.left,.right,.left,.left],by decide⟩
def LRRR : Word := ⟨[.left,.right,.right,.right],by decide⟩

theorem four_pairs : ∀ w ∈ [LRL,LRR,LRLL,LRRR],
    (Highway (power w 2 (by decide)) blank ↔ Highway w blank) ∧
    (BoundedMemory (power w 2 (by decide)) blank ↔ BoundedMemory w blank) := by
  intro w hw
  refine ⟨same_highway _ _ _,same_bounded_memory _ _ _ ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> unfold Mixed <;> decide

end TurmiteLean.Highways.Short
