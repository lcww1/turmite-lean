import TurmiteLean.Highways.FaceParity.LocalDecay

/- Retain a separate credit on each radial interface, in addition to
   the reserve in the occupied room. The first-arrival argument uses
   actual crossings of the unmodified physical orbit. -/
namespace TurmiteLean.Highways.FaceParity.LocalDecay
open TurmiteLean TurmiteLean.Highways Credit
variable {w v : Word} {p : Plan w} {a d : Nat}

-- The two active faces are opposite. Even checkerboard parity rules out
-- a tie in radius, so a site belongs to exactly one interface.
private theorem parityRad (f : Cell) (h : even f) : (rad f : Int) % 2 = f.1 % 2 := by
  unfold rad even at *
  omega

theorem edge (s : State) (h : even (room s)) :
    (rad (room s) + 1 = reach s.cell ∧ rad (other s) = reach s.cell) ∨
    (rad (other s) + 1 = reach s.cell ∧ rad (room s) = reach s.cell) := by
  have p := parityRad _ h
  have q := parityRad _ (diagonal s h).1
  have x : (room s).1 ≠ (other s).1 ∧
      ((room s).1 + 1 = (other s).1 ∨ (other s).1 + 1 = (room s).1) := by
    unfold room other
    cases s.heading <;> simp [face,Side.opposite] <;> omega
  have b := near s
  have c : reach s.cell ≤ rad (other s) + 1 := by
    simpa [room,other] using (near {s with heading := s.heading.opposite}).2.2
  omega

def atCut (p : Plan w) (j : Nat) (s : State) (z : Cell) :=
  if reach z = j then bit (p.mark (s.symbols z)) else 0

def Covers (w : Word) (t : Nat) (xs : List Cell) :=
  ∀ u < t, (orbit w u).cell ∈ xs

theorem cover (w : Word) (t : Nat) : ∃ xs, xs.Nodup ∧ Covers w t xs := by
  induction t with
  | zero => exact ⟨[],by simp,by simp [Covers]⟩
  | succ t ih =>
    obtain ⟨xs,n,h⟩ := ih
    by_cases e : (orbit w t).cell ∈ xs
    · refine ⟨xs,n,fun u hu => ?_⟩
      by_cases g : u = t
      · exact g.symm ▸ e
      · exact h u (by omega)
    · refine ⟨_ ,List.nodup_cons.mpr ⟨e,n⟩,fun u hu => ?_⟩
      by_cases g : u = t
      · simp [g]
      · exact List.mem_cons_of_mem _ (h u (by omega))

private theorem totalZero (xs : List Cell) : total (fun _ => 0) xs = 0 := by
  induction xs <;> simp_all [total]

theorem cutParity (p : Plan w) (j t : Nat) (pos : 0 < j) (xs : List Cell)
    (n : xs.Nodup) (c : Covers w t xs) :
    total (atCut p j (orbit w t)) xs % 2 = tick j (orbit w t) := by
  induction t with
  | zero =>
    have z : atCut p j blank = fun _ => 0 := by
      funext y
      simp [atCut,blank,p.start,bit]
    rw [orbit,z,totalZero]
    simp [tick,room,blank,face,rad,Nat.not_le_of_gt pos]
  | succ t ih =>
    let s := orbit w t
    have ok := invariant p t
    have e := edge s ok.1
    have vld : s.read < w.turns.length := orbit_symbol_lt w t _
    have prior : total (atCut p j s) xs % 2 = tick j s :=
      ih (fun u hu => c u (by omega))
    have rep := Credit.replace (atCut p j s) (atCut p j (step w s)) s.cell
      (by intro y hy; simp [atCut,step,hy]) xs n
    have mem : s.cell ∈ xs := c t (by omega)
    simp only [mem,ite_true] at rep
    change total (atCut p j (step w s)) xs % 2 = tick j (step w s)
    have mv := moved s w
    cases turn : act w s.read with
    | left =>
      have keep : atCut p j (step w s) = atCut p j s := by
        funext y
        simp only [atCut,stayMark p s vld turn]
      simp only [turn,ite_true] at mv
      rw [keep,prior]
      simp only [tick,mv]
    | right =>
      simp only [turn,reduceCtorEq,ite_false] at mv
      simp only [tick,mv] at prior ⊢
      have swap := crossMark p s vld turn
      by_cases hj : reach s.cell = j
      · have diff : atCut p j (step w s) s.cell + atCut p j s s.cell = 1 := by
          simp only [atCut,hj,ite_true,swap]
          cases p.mark (s.symbols s.cell) <;> rfl
        split at prior <;> split <;> omega
      · have same : atCut p j (step w s) s.cell = atCut p j s s.cell := by
          simp [atCut,hj]
        split at prior <;> split <;> omega

theorem marked (p : Plan w) (t j : Nat) (pos : 0 < j)
    (inside : j ≤ rad (room (orbit w t))) :
    ∃ z, reach z = j ∧ p.mark ((orbit w t).symbols z) = true := by
  obtain ⟨xs,n,c⟩ := cover w t
  have e := cutParity p j t pos xs n c
  simp only [tick,inside,ite_true] at e
  apply Classical.byContradiction
  intro bad
  have z : atCut p j (orbit w t) = fun _ => 0 := by
    funext y
    unfold atCut
    split
    · next eq =>
      cases b : p.mark ((orbit w t).symbols y) with
      | false => rfl
      | true => exact False.elim (bad ⟨y,eq,b⟩)
    · rfl
  rw [z,totalZero] at e
  contradiction

-- A marked site must be able to pay at least three on its next read.
theorem slack (r : Ratio p a d) (t : Nat) (z : Cell)
    (h : p.mark ((orbit w t).symbols z) = true) :
    3*d-a ≤ r.money ((orbit w t).symbols z) := by
  let i : Fin w.turns.length := ⟨_,orbit_symbol_lt w t z⟩
  have e := r.price i
  have eq : p.mark i = true := h
  rw [eq] at e
  change 3*d-a ≤ r.money i
  cases u : act w i <;> simp only [u,cost,Nat.mul_comm d] at e <;> omega

theorem credits (r : Ratio p a d) (k t i : Nat) (h : k+i ≤ rad (room (orbit w t))) :
    ∃ xs : List Cell, xs.Nodup ∧ (∀ z ∈ xs, reach z ≤ k+i) ∧
      (3*d-a)*i ≤ total (bankAt r k (orbit w t)) xs := by
  induction i with
  | zero => exact ⟨[],by simp⟩
  | succ i ih =>
    obtain ⟨xs,n,b,c⟩ := ih (by omega)
    obtain ⟨z,e,m⟩ := marked p t (k+(i+1)) (by omega) h
    have ne : z ∉ xs := fun hz => by have := b z hz; omega
    refine ⟨z::xs,List.nodup_cons.mpr ⟨ne,n⟩,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · omega
      · have := b y hm; omega
    · have pay : 3*d-a ≤ bankAt r k (orbit w t) z := by
        have ge : k+1 ≤ reach z := by omega
        simpa only [bankAt,ge,ite_true] using slack r t z m
      rw [Nat.mul_succ]
      simp only [total,List.map_cons,List.sum_cons] at c ⊢
      omega

-- A site with reach m or more cannot have switched faces yet if no
-- such room has been occupied through t.
theorem untouched (p : Plan w) (m t : Nat)
    (before : ∀ u ≤ t, rad (room (orbit w u)) < m)
    (z : Cell) (hz : m ≤ reach z) : p.mark ((orbit w t).symbols z) = false := by
  induction t with
  | zero => exact p.start
  | succ t ih =>
    have oldMark := ih (fun u hu => before u (by omega))
    let s := orbit w t
    change p.mark ((step w s).symbols z) = false
    by_cases e : z = s.cell
    · have low : rad (room s) < m := before t (by omega)
      have high : rad (room (step w s)) < m := before (t+1) (by omega)
      have adj := edge s (invariant p t).1
      rw [e] at hz
      rw [moved] at high
      split at high
      · next turn =>
        rw [stayMark p s (orbit_symbol_lt w t _) turn]
        exact oldMark
      · omega
    · simpa only [step,e,ite_false] using (show p.mark (s.symbols z) = false from oldMark)

def First (w : Word) (m t : Nat) :=
  m ≤ rad (room (orbit w t)) ∧ ∀ u < t, rad (room (orbit w u)) < m

theorem fresh (p : Plan w) (m t : Nat) (pos : 0 < m) (first : First w m t) :
    reserve p.mark (orbit w t) = 4 := by
  obtain ⟨now,prior⟩ := first
  have away : room (orbit w t) ≠ (0,0) := by
    intro e
    simp [e,rad] at now
    omega
  cases t with
  | zero => exact False.elim (away rfl)
  | succ t =>
    let s := orbit w t
    let u := step w s
    have before : ∀ j ≤ t, rad (room (orbit w j)) < m :=
      fun j hj => prior j (by omega)
    have prev : rad (room s) < m := before t (by omega)
    have turn : act w s.read = .right := by
      change m ≤ rad (room (step w s)) at now
      rw [moved] at now
      cases a : act w s.read
      · simp only [a,ite_true] at now
        omega
      · rfl
    have last : corner (room u) (L (L (L u.heading))) = s.cell := lastPort s turn
    have free (h : Side) (hne : h ≠ L (L (L u.heading))) : b p.mark u h = false := by
      have ge : rad (room u) ≤ reach (corner (room u) h) := by
        generalize room u = f
        unfold rad reach
        cases h <;> simp [corner,rad] <;> omega
      have nz : corner (room u) h ≠ s.cell := by
        rw [← last]
        have inj (f : Cell) (i j : Side) : corner f i = corner f j → i = j := by
          cases i <;> cases j <;> simp [corner,Prod.ext_iff] <;> omega
        exact fun eq => hne (inj _ _ _ eq)
      have un := untouched p m t before _ (Nat.le_trans now ge)
      unfold b
      change p.mark ((step w s).symbols (corner (room u) h)) = false
      simp only [step,nz,ite_false]
      exact un
    have ne (h : Side) : h ≠ L (L (L h)) ∧ L h ≠ L (L (L h)) ∧ L (L h) ≠ L (L (L h)) := by
      cases h <;> decide
    obtain ⟨n₁,n₂,n₃⟩ := ne u.heading
    change room u ≠ (0,0) at away
    change reserve p.mark u = 4
    simp [reserve,away,distance,free _ n₁,free _ n₂,free _ n₃]

/-- Lower bound on the number of moves needed for a first hit.
    Each inward step pays the full room reserve and all remaining
    odd interfaces. Division rounds up. -/
def need (a d : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => (d * (need a d i + 4) + (3*d-a)*(i+1) + (a-1)) / a

theorem recordLayer (r : Ratio p a d) (m t k i : Nat)
    (first : First w m t) (eq : k+(i+1) = m) :
    d * (time w (k+1) t + 4) + (3*d-a)*(i+1) ≤ a * time w k t := by
  obtain ⟨xs,n,h,c⟩ := credits r k t (i+1) (by have := first.1; omega)
  have e := account r k t xs n
  have ge : k+1 ≤ rad (room (orbit w t)) := by have := first.1; omega
  simp only [held,ge,ite_true,fresh p m t (by omega) first] at e
  omega

theorem firstBound (r : Ratio p a d) (ha : 0 < a) (m t : Nat) (first : First w m t) :
    need a d m ≤ t := by
  suffices aux : ∀ i k, k+i = m → need a d i ≤ time w k t by
    simpa [allTime] using aux m 0 (by omega)
  intro i
  induction i with
  | zero => intro k _; simp [need]
  | succ i ih =>
    intro k eq
    have e := recordLayer r m t k i first eq
    have le := Nat.mul_le_mul_left d (Nat.add_le_add_right (ih (k+1) (by omega)) 4)
    rw [need]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul ha,Nat.mul_comm (time w k t).succ a,Nat.mul_succ a (time w k t)]
    omega

theorem byTime (r : Ratio p a d) (ha : 0 < a) (m t : Nat)
    (h : m ≤ rad (room (orbit w t))) : need a d m ≤ t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : ∃ u < t, m ≤ rad (room (orbit w u))
    · obtain ⟨u,hu,ge⟩ := e
      exact Nat.le_trans (ih u hu ge) (Nat.le_of_lt hu)
    · exact firstBound r ha m t ⟨h,fun u hu => Nat.lt_of_not_ge (fun g => e ⟨u,hu,g⟩)⟩

def Bounds (w v : Word) (a d : Nat) : Prop :=
  Result w v a d ∧ ∀ m t : Nat,
    (m ≤ rad (room (orbit w t)) ∨ m ≤ rad (rightRoom v t)) → need a d m ≤ t

theorem full (ha : 0 < a) (h : Pass w a d) (g : Swapped w v) : Bounds w v a d := by
  refine ⟨ofPass h g,fun m t e => byTime (ratio h) ha m t ?_⟩
  rwa [mirrors g,or_self] at e

end TurmiteLean.Highways.FaceParity.LocalDecay
