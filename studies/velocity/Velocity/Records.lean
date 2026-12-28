import Velocity.Replay
import Velocity.FiniteImports

/-! First hits and finite histories above the initial paint. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Memory

/-- Use actual first hits through index N, padding with the last hit
thereafter so that the clock is monotone and bounded on all inputs. -/
structure Records (x : ℕ → ℤ) (B : ℤ) (T N : ℕ) (a : ℕ → ℕ) : Prop where
  bound : ∀ i, a i ≤ T
  mono : ∀ i j, i ≤ j → a i ≤ a j
  hit : ∀ i ≤ N, x (a i) = B + i
  before : ∀ i ≤ N, ∀ u < a i, x u < B + i

variable {x : ℕ → ℤ} {B : ℤ} {T N : ℕ} {a : ℕ → ℕ}

theorem make_records (init : x 0 < B) (up : ∀ t, x (t+1) ≤ x t + 1)
    (reach : B + N ≤ x T) : ∃ a, Records x B T N a := by
  have ex (i : ℕ) : ∃ t, B + (min i N : ℕ) ≤ x t := ⟨T,by omega⟩
  let a (i : ℕ) := Nat.find (ex i)
  have first (i : ℕ) (le : i ≤ N) (t : ℕ) (ht : t < a i) : x t < B + i := by
    have := Nat.find_min (ex i) ht
    omega
  refine ⟨a,fun i => Nat.find_min' (ex i) (m:=T) (by omega),?_,?_,first⟩
  · intro i j le
    have h := Nat.find_spec (ex j)
    apply Nat.find_min' (ex i)
    change B + (min i N : ℕ) ≤ x (Nat.find (ex j))
    omega
  · intro i le
    have h : B + (min i N : ℕ) ≤ x (a i) := Nat.find_spec (ex i)
    have pos : 0 < a i := by
      by_contra k
      rw [show a i = 0 by omega] at h
      omega
    have l := first i le (a i - 1) (by omega)
    have r := up (a i - 1)
    rw [Nat.sub_add_cancel pos] at r
    omega

theorem Records.strict (r : Records x B T N a) {i j : ℕ} (ij : i < j) (top : j ≤ N) :
    a i < a j := by
  have le := r.mono i j (Nat.le_of_lt ij)
  have h := r.hit i (by omega)
  have g := r.hit j top
  by_contra no
  rw [show a i = a j by omega] at h
  omega

variable {w : Word} {s : State} {e : Side}

def height (w : Word) (s : State) (e : Side) (t : ℕ) := coord e (pos w s t)

def Clear (s : State) (e : Side) (B : ℤ) := ∀ z, B ≤ coord e z → s.symbols z = 0

theorem record_blank (clean : Clear s e B) (r : Records (height w s e) B T N a)
    {i : ℕ} (hi : i ≤ N) {z : Cell} (hz : B + i ≤ coord e z) :
    ink w s (a i) z = 0 := by
  have h : ∀ u, 0 ≤ u → u < a i → pos w s u ≠ z := by
    intro u _ early eq
    have k := r.before i hi u early
    unfold height at k
    rw [eq] at k
    omega
  rw [untouched (Nat.zero_le _) h]
  exact clean z (by omega)

/-- An initial heading and a fixed length word of reads. The earlier of
the two first hits forces equality of elapsed lengths, so these lengths
need no extra field. A short history is padded by its own subsequent reads. -/
def kinds (w : Word) (D : ℕ) := 4 * w.turns.length ^ D

theorem kinds_pos (w : Word) (D : ℕ) : 0 < kinds w D :=
  Nat.mul_pos (by decide) (Nat.pow_pos (List.length_pos_iff.mpr w.nonempty))

def cost (a : ℕ → ℕ) (b i : ℕ) := a (i+b) - a i

/-- Equality of two cheap histories reconstructs the complete forward
tapes at their ends. In the absence of translation there must then be
a read strictly behind the earlier cut. -/
theorem history_codes (valid : Valid w s) (clean : Clear s e B)
    (r : Records (height w s e) B T N a) (b D : ℕ) :
    ∃ code : ℕ → Fin (kinds w D), ∀ i j, i < j → j+b ≤ N →
      cost a b i ≤ D → cost a b j ≤ D → code i = code j →
      (∀ t, a (i+b) ≤ t → t < a (j+b) → B+i ≤ height w s e t) →
      ∃ A p v, 0 < p ∧ 0 < coord e v ∧ Repeats w s A p v := by
  obtain ⟨f,hf⟩ := window_codes valid D
  refine ⟨fun i => f (a i),?_⟩
  intro i j ij top low low' eq stay
  obtain ⟨hd,hr⟩ := hf (a i) (a j) eq
  let v := delta (pos w s (a i)) (pos w s (a j))
  have loc : pos w s (a j) = shift v (pos w s (a i)) := shifted _ _
  have advanceX : coord e v = (j:ℤ)-i := by
    have u := r.hit i (by omega)
    have u' := r.hit j (by omega)
    unfold height at u u'
    rw [loc,coord_shift] at u'
    omega
  have start : Match w s e (B+i) v (a i) (a j) := by
    refine ⟨loc,hd.symm,fun p hp => ?_⟩
    have out : B+j ≤ coord e (shift v p) := by rw [coord_shift];omega
    rw [record_blank clean r (i:=j) (by omega) out,
        record_blank clean r (i:=i) (by omega) hp]
  have sync (l : ℕ) (hl : l ≤ D) :=
    start.history l (fun u hu => (hr u (by omega)).symm)
  have ends (k : ℕ) : a k + cost a b k = a (k+b) :=
    Nat.add_sub_of_le (r.mono _ _ (by omega))
  have same (u : ℕ) (le : u ≤ D) :
      height w s e (a j + u) = height w s e (a i + u) + ((j:ℤ)-i) := by
    unfold height
    rw [(sync u le).site,coord_shift,advanceX]
  have finish := sync (cost a b i) low
  have len : cost a b i = cost a b j := by
    have left := ends i
    have right := ends j
    have hit1 := r.hit (i+b) (by omega)
    have hit2 := r.hit (j+b) top
    rcases Nat.lt_trichotomy (cost a b i) (cost a b j) with h|h|h
    · have y := r.before (j+b) top (a j+cost a b i) (by omega)
      rw [same _ low,left] at y
      omega
    · exact h
    · have y := r.before (i+b) (by omega) (a i+cost a b j) (by omega)
      have q := same _ low'
      rw [right] at q
      omega
  rw [ends i,len,ends j] at finish
  have t := r.strict (i:=i+b) (j:=j+b) (by omega) top
  have posv : 0 < coord e v := by omega
  refine ⟨a (i+b),a (j+b)-a (i+b),v,by omega,posv,?_⟩
  apply replay (e:=e) (h:=B+i) (by omega) posv
  · rwa [Nat.add_sub_of_le (Nat.le_of_lt t)]
  · rwa [Nat.add_sub_of_le (Nat.le_of_lt t)]

end TurmiteLean.Highways.Velocity
