import TurmiteLean.Parity.AggregateHeights

/-! Exposure to a shared cut between clocks. In a piece of one lap,
the crossing edges on one cut have pairwise disjoint endpoints. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights

def coord : Axis → Cell → Int
  | .horizontal, x => x.1
  | .vertical, x => x.2

def land (e : Event) := neighbour e.1 e.2

def strip (i : Axis) (z : Int) (xs : List Cell) :=
  xs.filter fun x => decide (coord i x = z ∨ coord i x = z+1)

private def positive : Axis → Side
  | .horizontal => .east
  | .vertical => .north

private def goes (i : Axis) (z : Int) (e : Event) :=
  coord i e.1 == z && e.2 == positive i

private def across (i : Axis) (z : Int) (e : Event) :=
  decide ((coord i e.1 = z ∧ coord i (land e) = z+1) ∨
          (coord i e.1 = z+1 ∧ coord i (land e) = z))

private def flag (i : Axis) (z : Int) (x : Cell) : Int := if z < coord i x then 1 else 0

private theorem flag_step (i : Axis) (z : Int) (x : Cell) (d : Side) :
    2*(if goes i z (x,d) then (1:Int) else 0) + flag i z x =
    (if across i z (x,d) then 1 else 0) + flag i z (neighbour x d) := by
  simp only [across,decide_eq_true_eq]
  cases i <;> cases d <;> simp [goes,positive,land,coord,flag,neighbour] <;>
    (repeat' split) <;> omega

private theorem forward_count (i : Axis) (z : Int) (t : List Event) :
    crossings i z t = t.countP (goes i z) := by
  rfl

private theorem twice_forward (σ : SymbolField) (a n : Nat) (i : Axis) (z : Int) :
    let t := trace σ a n
    2*(t.countP (goes i z) : Int) + flag i z (W σ a).cell =
      (t.countP (across i z) : Int) + flag i z (W σ (a+n)).cell := by
  induction n generalizing a with
  | zero => simp [trace]
  | succ n ih =>
    have step := flag_step i z (W σ a).cell (exitSide (W σ a))
    have tail := ih (a+1)
    have moved : (W σ (a+1)).cell = neighbour (W σ a).cell (exitSide (W σ a)) := rfl
    rw [moved,show a+1+n = a+(n+1) by omega] at tail
    simp only [trace,List.countP_cons]
    dsimp only at tail
    by_cases x : goes i z ((W σ a).cell, exitSide (W σ a)) = true <;>
      by_cases y : across i z ((W σ a).cell, exitSide (W σ a)) = true <;>
        simp only [x,y,Bool.false_eq_true,ite_true,ite_false] at step ⊢ <;> omega

private theorem unique_map {xs : List Event} (nd : xs.Nodup) (f : Event → Cell)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail (fun u a v b => inj u (List.mem_cons_of_mem _ a)
      v (List.mem_cons_of_mem _ b))⟩
    intro yes
    obtain ⟨y,m,h⟩ := List.mem_map.mp yes
    exact no ((inj y (List.mem_cons_of_mem _ m) x (by simp) h) ▸ m)

private theorem geometry (i : Axis) (z : Int) (x : Event) (hx : across i z x = true) :
    (axisKey x).1 = i ∧
    (coord i x.1 = z ∨ coord i x.1 = z+1) ∧
    (coord i (land x) = z ∨ coord i (land x) = z+1) := by
  obtain ⟨c,d⟩ := x
  simp only [across,decide_eq_true_eq] at hx
  cases i <;> cases d <;> simp [coord,land,neighbour,axisKey] at * <;> omega

private theorem recover_edge (i : Axis) (z : Int) (x y : Event)
    (hx : across i z x = true) (hy : across i z y = true)
    (same : x.1 = y.1 ∨ land x = land y) : x = y := by
  obtain ⟨⟨a,b⟩,d⟩ := x
  obtain ⟨⟨c,f⟩,s⟩ := y
  simp only [across,decide_eq_true_eq] at hx hy
  cases i <;> cases d <;> cases s <;>
    simp [coord,land,neighbour] at * <;> omega

private theorem disjoint_ends (i : Axis) (z : Int) (t : List Event)
    (nd : t.Nodup) (phys : ∀ e ∈ t, siteLine e.1 = axisKey e) :
    let xs := t.filter (across i z)
    (xs.map Prod.fst ++ xs.map land).Nodup := by
  intro xs
  have cut (x : Event) (h : x ∈ xs) := (List.mem_filter.mp h).2
  have dir (x : Event) (h : x ∈ xs) : (siteLine x.1).1 = i := by
    rw [phys _ (List.mem_filter.mp h).1]
    exact (geometry i z _ (cut _ h)).1
  refine List.nodup_append.mpr ⟨unique_map (nd.filter _) _ ?_,unique_map (nd.filter _) _ ?_,?_⟩
  · exact fun x a y b he => recover_edge i z x y (cut x a) (cut y b) (.inl he)
  · exact fun x a y b he => recover_edge i z x y (cut x a) (cut y b) (.inr he)
  · intro u a v b eq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp b
    have conflict := (dir x hx).trans (dir y hy).symm
    rw [eq,land] at conflict
    cases h : oddColour y.1 <;> simp [siteLine,oddColour_neighbour,h] at conflict

private theorem after_step (σ : SymbolField) (a n : Nat) (e : Event)
    (m : e ∈ trace σ a n) :
    land e = (W σ (a+n)).cell ∨ land e ∈ touched (trace σ a n) := by
  induction n generalizing a with
  | zero => simp [trace] at m
  | succ n ih =>
    rw [trace] at m
    rcases List.mem_cons.mp m with rfl|h
    · cases n with
      | zero => exact Or.inl rfl
      | succ n =>
        right
        exact touched_mem _ ((W σ (a+1)).cell,exitSide (W σ (a+1))) (by
          rw [trace,trace]; simp)
    · rcases ih (a+1) h with eq|seen
      · left; rwa [show a+(n+1) = a+1+n by omega]
      · obtain ⟨d,u,eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp seen)
        right; rw [← eq]
        exact touched_mem _ d (by rw [trace]; exact List.mem_cons_of_mem _ u)

/-- Each edge crossing has two different endpoints and no endpoint
is reused in this strip during a lap piece. At most the final landing
fails to be a departure. Reverse traffic is at least forward minus one. -/
theorem strip_sites (σ : SymbolField) (hb : BlockAligned σ) (i : Axis) (z : Int)
    (t : List Event) (piece : LapPiece σ hb t) (S : List Cell) (sub : touched t ⊆ S) :
    4 * crossings i z t ≤ (strip i z S).length + 3 := by
  have nd := lap_piece_nodup σ hb t piece
  obtain ⟨l,j,n,_,rfl⟩ := piece
  generalize returnTime σ hb.finiteRotorSupport l + j = a at *
  let t := trace σ a n
  let xs := t.filter (across i z)
  have clean : (xs.map Prod.fst ++ xs.map land).Nodup :=
    disjoint_ends i z t nd (physical_key σ a n)
  have mem : xs.map Prod.fst ++ xs.map land ⊆ (W σ (a+n)).cell :: strip i z S := by
    intro c h
    rcases List.mem_append.mp h with src | dest
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp src
      have ⟨used,cross⟩ := List.mem_filter.mp hx
      exact List.mem_cons_of_mem _ (List.mem_filter.mpr
        ⟨sub (touched_mem _ x used),decide_eq_true ((geometry i z x cross).2.1)⟩)
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp dest
      have ⟨used,cross⟩ := List.mem_filter.mp hx
      rcases after_step σ a n x used with eq | seen
      · exact List.mem_cons.mpr (Or.inl eq)
      exact List.mem_cons_of_mem _ (List.mem_filter.mpr
        ⟨sub seen,decide_eq_true ((geometry i z x cross).2.2)⟩)
  have size := clean.length_le_of_subset mem
  simp only [List.length_append,List.length_map,List.length_cons,xs,t,
    ← List.countP_eq_length_filter] at size
  have flux := twice_forward σ a n i z
  rw [forward_count]
  dsimp only [flag] at flux
  split at flux <;> split at flux <;> omega

theorem strip_pieces (σ : SymbolField) (hb : BlockAligned σ) (i : Axis) (z : Int)
    (bs : List (List Event)) (lap : ∀ t ∈ bs, LapPiece σ hb t)
    (S : List Cell) (sub : ∀ t ∈ bs, touched t ⊆ S) :
    4 * crossings i z bs.flatten ≤ bs.length*((strip i z S).length+3) := by
  induction bs with
  | nil => simp [crossings]
  | cons b bs ih =>
    have one := strip_sites σ hb i z b (lap b (by simp)) S (sub b (by simp))
    have tail := ih (fun t h => lap t (List.mem_cons_of_mem _ h))
      (fun t h => sub t (List.mem_cons_of_mem _ h))
    simp only [crossings,List.flatten_cons,List.countP_append,List.length_cons,
      Nat.succ_mul,Nat.mul_add] at one tail ⊢
    omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights
