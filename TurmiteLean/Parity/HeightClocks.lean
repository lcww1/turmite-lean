import TurmiteLean.Parity.HeightCut

/-! The two adjacent cut counts on a line must be sampled together.
Two neighbouring lines can have different clocks. The shared cut
then contributes exactly its one-way traffic between those clocks,
with sign determined by their order and the outward direction. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights

variable (σ : SymbolField) (a : Nat) (S : List Cell)
local notation "path" => trace σ a

/-- A clock attaining this line's final initial height. -/
def Attains (n : Nat) (k : LineKey) (v : Nat) : Prop :=
  v ≤ n ∧ Peak.score (W σ a).symbols S k (path v) = price (W σ a).symbols S k (path v) +
    ((swing (W σ a).symbols S k (path n)).height : Int)

theorem attaining_clock (n : Nat) (k : LineKey)
    (pos : 0 < (swing (W σ a).symbols S k (path n)).height) :
    ∃ v, Attains σ a S n k v ∧ ∃ u e, path v = u++[e] ∧ landing e < 512 ∧
      (swing (W σ a).symbols S k u).height < (swing (W σ a).symbols S k (path n)).height := by
  obtain ⟨u,t,e,eq,near,_,lt,_,peak⟩ := last_record (W σ a).symbols S k (path n) pos
  have len : (u++[e]).length + t.length = n := by rw [← List.length_append,eq,trace_length]
  have he : u++[e] = path (u++[e]).length := by
    have parts : (u++[e])++t = path (u++[e]).length ++ trace σ (a+(u++[e]).length) t.length := by
      rw [← trace_append,len]; exact eq
    simpa [trace_length,-List.append_assoc] using congrArg (List.take (u++[e]).length) parts
  refine ⟨(u++[e]).length,⟨by omega,?_⟩,u,e,he.symm,near,lt⟩
  rw [← he,peak]

def adjustment (k : LineKey) (v : Nat) : Int :=
  residualSign (W σ a).symbols S k (path v) -
    orient k (endpoint k (W σ a).cell (W σ (a+v)).cell) - 2*price (W σ a).symbols S k (path v)

private theorem one_line (n : Nat) (k : LineKey) (v : Nat) (hit : Attains σ a S n k v) :
    2*((swing (W σ a).symbols S k (path n)).height : Int) =
      -orient k (gradient k (path v)) + adjustment σ a S k v := by
  have eq := Peak.raw_tail (W σ a).symbols S k (path v)
  rw [hit.2,Peak.raw,trace_net] at eq
  unfold adjustment
  cases pol : toward k <;> simp [orient,pol] at eq ⊢ <;> omega

/-- Signed extra term after cancellation of the shared cut. -/
def shift (i : Axis) (z : Int) (v w : Nat) :=
  -orient (i,z) ((crossings i z (path v) : Int) - crossings i z (path w))

/-- Only the exterior cuts, the correction on each line and the
traffic between the two clocks remain. At a common clock shift is zero. -/
theorem adjacent (n : Nat) (i : Axis) (z : Int) (v w : Nat)
    (same : toward (i,z) = toward (i,z+1))
    (left : Attains σ a S n (i,z) v) (right : Attains σ a S n (i,z+1) w) :
    2*(((swing (W σ a).symbols S (i,z) (path n)).height : Int) + (swing (W σ a).symbols S (i,z+1) (path n)).height) =
      -orient (i,z) ((crossings i (z+1) (path w) : Int) - crossings i (z-1) (path v)) +
      shift σ a i z v w + adjustment σ a S (i,z) v + adjustment σ a S (i,z+1) w := by
  have l := one_line σ a S n _ v left
  have r := one_line σ a S n _ w right
  cases pol : toward (i,z+1) <;>
    simp [gradient,shift,orient,same,pol] at l r ⊢ <;> omega

theorem shift_later (i : Axis) (z : Int) (v d : Nat) :
    shift σ a i z v (v+d) =
      orient (i,z) (crossings i z (trace σ (a+v) d)) := by
  rw [shift,trace_append]
  unfold crossings orient
  rw [List.countP_append]
  split <;> omega

theorem shift_earlier (i : Axis) (z : Int) (v d : Nat) :
    shift σ a i z (v+d) v =
      -orient (i,z) (crossings i z (trace σ (a+v) d)) := by
  rw [shift,trace_append]
  unfold crossings orient
  rw [List.countP_append]
  split <;> omega

theorem shift_size (i : Axis) (z : Int) (v w : Nat) :
    (shift σ a i z v w).natAbs =
      crossings i z (trace σ (a+min v w) (max v w - min v w)) := by
  rcases Nat.le_total v w with le|le
  · rw [Nat.min_eq_left le,Nat.max_eq_right le]
    have h := shift_later σ a i z v (w-v)
    rw [Nat.add_sub_of_le le] at h
    rw [h]; unfold orient; split <;> simp
  · rw [Nat.min_eq_right le,Nat.max_eq_left le]
    have h := shift_earlier σ a i z w (v-w)
    rw [Nat.add_sub_of_le le] at h
    rw [h]; unfold orient; split <;> simp

/-- Any large change of sampling clock on a single lap requires a
large number of distinct sites specifically in the two-line strip. -/
theorem shift_exposure (hb : BlockAligned σ) (i : Axis) (z : Int) (v w : Nat)
    (piece : LapPiece σ hb (trace σ (a+min v w) (max v w - min v w))) :
    4*(shift σ a i z v w).natAbs ≤
      (strip i z (touched (trace σ (a+min v w) (max v w-min v w)))).length + 3 := by
  rw [shift_size]
  exact strip_sites σ hb i z _ piece _ (fun _ h => h)

theorem shift_many (hb : BlockAligned σ) (i : Axis) (z : Int) (v w : Nat)
    (bs : List (List Event)) (pieces : ∀ t ∈ bs, LapPiece σ hb t)
    (eq : trace σ (a+min v w) (max v w - min v w) = bs.flatten)
    (sub : ∀ t ∈ bs, touched t ⊆ S) :
    4*(shift σ a i z v w).natAbs ≤ bs.length*((strip i z S).length+3) := by
  rw [shift_size,eq]
  exact strip_pieces σ hb i z bs pieces S sub

/-- At the later clock n, missing height is controlled by reverse
net traffic since this line's own attaining clock, after restoring
the unmatched terms and the change in the low-water threshold. -/
theorem missing_at (n : Nat) (k : LineKey) (v : Nat) (hit : Attains σ a S n k v) :
    let y := trace σ (a+v) (n-v)
    let bias := orient k (gradient k y + endpoint k (W σ (a+v)).cell (W σ (a+n)).cell)
    let corr := residualSign (W σ a).symbols S k (path v) - residualSign (W σ a).symbols S k (path n)
    let saving := price (W σ a).symbols S k (path v) - price (W σ a).symbols S k (path n)
    2*lost (W σ a).symbols S k (path n) =
      min (2*(swing (W σ a).symbols S k (path n)).height) (bias+corr-2*saving).toNat := by
  intro y bias corr saving
  have eq : path v ++ y = path n := by
    unfold y
    rw [← trace_append,Nat.add_sub_of_le hit.1]
  have h := withdrawal (W σ a).symbols S k (path v) y (by rw [eq]; exact hit.2)
  rw [eq] at h
  have flux : net k (path n) = net k (path v) + net k y := by
    rw [← eq]
    simp [net]
  have move : net k y = gradient k y + endpoint k (W σ (a+v)).cell (W σ (a+n)).cell := by
    have add := trace_net σ (a+v) (n-v) k
    rw [Nat.add_assoc,Nat.add_sub_of_le hit.1] at add
    exact add
  have first := Peak.raw_tail (W σ a).symbols S k (path v)
  have last := Peak.raw_tail (W σ a).symbols S k (path n)
  unfold bias corr saving
  rw [← move]
  cases pol : toward k <;> simp [Peak.raw,orient,pol] at first last ⊢ <;> omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights
