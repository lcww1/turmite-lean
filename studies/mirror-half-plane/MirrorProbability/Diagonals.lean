import Redraw.Law

/-! The two diagonal graphs and the cut along the horizontal mirror.
A corner (i,j) in this file means the point (i-1/2,j-1/2).
The .right graph uses i+j even and the .left graph uses i+j odd. -/

namespace TurmiteLean.Redraw.Percolation
open TurmiteLean.EvenDilation

def rising (s : Rotor) (c : Cell) : Prop :=
  (c.1+c.2)%2 = (if s = .right then 0 else 1)
instance (s : Rotor) (c : Cell) : Decidable (rising s c) := by unfold rising; infer_instance

def lo (s : Rotor) (c : Cell) : Cell := if rising s c then c else (c.1,c.2+1)
def hi (s : Rotor) (c : Cell) : Cell := if rising s c then (c.1+1,c.2+1) else (c.1+1,c.2)

def link (s : Rotor) (c u v : Cell) : Prop :=
  (u = lo s c ∧ v = hi s c) ∨ (v = lo s c ∧ u = hi s c)

inductive Joined (s : Rotor) (r : Cell → Rotor) (a : Cell) : Cell → Prop where
  | here : Joined s r a a
  | step {u v c : Cell} : Joined s r a u → r c = s → link s c u v → Joined s r a v

def FiniteClusters (s : Rotor) (r : Cell → Rotor) : Prop :=
  ∀ a, ∃ l : List Cell, ∀ b, Joined s r a b → b ∈ l

def corner (s : Rotor) (p : Position) : Cell :=
  let x := p.1.1
  let y := p.1.2
  match s,p.2 with
  | .right,.north | .left,.east => (x,y)
  | .right,.east | .left,.south => (x,y+1)
  | .right,.south | .left,.west => (x+1,y+1)
  | .right,.west | .left,.north => (x+1,y)

/-- The two adjacent corners either stay put or follow an open bond. -/
theorem tile (s : Rotor) (r : Cell → Rotor) (p : Position) (h : Proper p) :
    corner s (next r p) = corner s p ∨
    (r p.1 = s ∧ link s p.1 (corner s p) (corner s (next r p))) := by
  obtain ⟨⟨x,y⟩,d⟩ := p
  cases d <;> simp [Proper] at h <;>
    cases s <;> cases e : r (x,y) <;>
      simp [next,corner,Parity.turn,Parity.turnLeft,Parity.turnRight,neighbour,e,
        link,lo,hi,rising] <;> split <;> simp_all <;> omega

theorem along (s : Rotor) (r : Cell → Rotor) (j : Nat) :
    Joined s r (corner s home) (corner s (follow r home j)) := by
  induction j with
  | zero => exact .here
  | succ j ih =>
    rw [follow]
    rcases tile s r _ (proper_follow r j) with e | ⟨he,hb⟩
    · rw [e]; exact ih
    · exact .step ih he hb

/-- Every new connection is downstream of the starting corner or of an
endpoint of a changed bond. No independence of the edits is needed. -/
theorem edited {s : Rotor} {r g : Cell → Rotor} (h : FiniteClusters s r)
    (S : List Cell) (same : ∀ c, c ∉ S → g c = r c) : FiniteClusters s g := by
  intro a
  let roots := a :: (S.map (lo s) ++ S.map (hi s))
  have via (b : Cell) (p : Joined s g a b) : ∃ d ∈ roots, Joined s r d b := by
    induction p with
    | here => exact ⟨a,by simp [roots],.here⟩
    | @step u v c _ op bond ih =>
      by_cases m : c ∈ S
      · refine ⟨v,?_,.here⟩
        rcases bond with ⟨_,e⟩ | ⟨e,_⟩
        · exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c,m,e.symm⟩))))
        · exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c,m,e.symm⟩))))
      · obtain ⟨d,hd,path⟩ := ih
        exact ⟨d,hd,.step path ((same c m).symm.trans op) bond⟩
  refine ⟨roots.flatMap (fun d => (h d).choose),?_⟩
  intro b hb
  obtain ⟨d,m,p⟩ := via b hb
  exact List.mem_flatMap.mpr ⟨d,m,(h d).choose_spec b p⟩

theorem finite_loop {s : Rotor} {r : Cell → Rotor} (h : FiniteClusters s r) :
    ∃ n, 0 < n ∧ follow r home n = home := by
  obtain ⟨S,hS⟩ := h (corner s home)
  obtain ⟨B,hB⟩ := bounded_list S
  have inside (j : Nat) : follow r home j ∈ box (B+1) := by
    have u := hB _ (hS _ (along s r j))
    generalize follow r home j = p at *
    obtain ⟨⟨x,y⟩,d⟩ := p
    cases s <;> cases d <;> simp [corner] at u <;> apply mem_box <;> simp only <;> omega
  apply Classical.byContradiction
  intro never
  have inj : ∀ i j, follow r home i = follow r home j → i = j := by
    intro i j e
    apply Classical.byContradiction
    intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · exact never ⟨j-i,by omega,follow_cancel r home i (j-i) (by rw [e]; congr 1; omega)⟩
    · exact never ⟨i-j,by omega,follow_cancel r home j (i-j) (by rw [← e]; congr 1; omega)⟩
  have nd : ((List.range ((box (B+1)).length+1)).map (follow r home)).Nodup :=
    List.Pairwise.map _ (fun i j hne he => hne (inj i j he)) List.nodup_range
  have bound := nd.length_le_of_subset (l₂ := box (B+1)) (by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact inside j)
  simp only [List.length_map,List.length_range] at bound
  omega

theorem reflected (g : Cell → Rotor) (symm : ∀ c, g (mirror c) = g c)
    (p : Position) (j : Nat) :
    follow g (mirrorPosition (follow g p j)) j = mirrorPosition p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show j+1 = 1+j by omega, follow_add]
    simpa only [Nat.add_comm 1 j, follow, next_mirror g symm] using ih

theorem leave (r : Cell → Rotor) (p : Position) (h : 0 ≤ p.1.2)
    (b : (next r p).1.2 < 0) : mirrorPosition (next r p) = next r p := by
  obtain ⟨⟨x,y⟩,d⟩ := p
  simp only [next] at b ⊢
  generalize Parity.turn (r (x,y)) d = t at *
  cases t <;> simp [mirrorPosition,mirror,mirrorSide,Side.opposite,neighbour] at * <;> omega

theorem before_home (r : Cell → Rotor) (p : Position) (h : next r p = home) :
    p.1.2 < 0 := by
  obtain ⟨⟨x,y⟩,d⟩ := p
  simp only [next] at h
  generalize Parity.turn (r (x,y)) d = t at h
  cases t <;> simp [neighbour,home] at * <;> omega

/-- An auxiliary full-plane loop forces an upper exit. The auxiliary lower
tiles are discarded, and the actual reflected field completes the lap. -/
theorem cut {r g : Cell → Rotor} (upper : ∀ c : Cell, 0 ≤ c.2 → g c = r c)
    (symm : ∀ c, g (mirror c) = g c) (back : ∃ n, 0 < n ∧ follow r home n = home) :
    ∃ L, Closed g L := by
  have crossing : ∃ j, 0 < j ∧ mirrorPosition (follow g home j) = follow g home j := by
    apply Classical.byContradiction
    intro no
    have above (i : Nat) : follow g home i = follow r home i ∧ 0 ≤ (follow r home i).1.2 := by
      induction i with
      | zero => exact ⟨rfl,by simp [follow,home]⟩
      | succ i ih =>
        have e : next g (follow r home i) = next r (follow r home i) := by
          simp only [next, upper _ ih.2]
        simp only [follow, ih.1, e, true_and]
        exact Int.le_of_not_gt (fun h => no ⟨i+1,by omega,by
          rw [follow, ih.1, e]; exact leave _ _ ih.2 h⟩)
    obtain ⟨_ | n,hn,h⟩ := back
    · omega
    · exact (Int.not_lt_of_ge (above n).2) (before_home _ _ h)
  obtain ⟨j,hj,p⟩ := crossing
  have later := reflected g symm home j
  rw [p, ← follow_add,mirrorPosition_home] at later
  have H := period_spec (r := g) ⟨j+j,by omega,later⟩
  exact ⟨_,H.1,H.2.1,H.2.2⟩

end TurmiteLean.Redraw.Percolation
