import Budget

/-! A finite prefix need not reveal which crossings are final. The
possible last level at each departure is existential, not fixed by a
guess at the start. -/
namespace TurmiteLean.Highways.Radius
open Memory

variable {w : Word} {s : State} {d : Side} {h : Int} {N K L u : Nat}

def PrefixCross (w : Word) (s : State) (d : Side) (h : Int) (a u : Nat) :=
  a<u ∧ dir w s (a+1)=d ∧ axis d (pos w s a)=h-1 ∧
    axis d (pos w s (a+1))=h ∧
    ∀ j, a<j → j≤u → h≤axis d (pos w s j)

theorem prefix_unique {a b : Nat}
    (p : PrefixCross w s d h a u) (q : PrefixCross w s d h b u) : a=b := by
  obtain ⟨i,_,e,_,all⟩ := p
  obtain ⟨j,_,f,_,other⟩ := q
  by_cases t : a<b
  · have := all b t (by omega)
    omega
  by_cases v : b<a
  · have := other a v (by omega)
    omega
  omega

/-- Peak information for two completed gaps. The last gap can still be
open, so it has no peak requirement yet. -/
def Peaks (w : Word) (s : State) (d : Side) (h : Int) (a : Nat → Nat) (i : Nat) :=
  (∃ v, a i<v ∧ v<a (i+1) ∧ h+i+7 ≤ axis d (pos w s v)) ∨
  (∃ v, a (i+1)<v ∧ v<a (i+2) ∧ h+i+7 ≤ axis d (pos w s v))

variable {a : Nat → Nat} {xs : List Cell}

theorem crossing_peaks (q : Quiet w s 7 N) (late : N≤a 0)
    (cross : ∀ j : Nat, FinalCross w s d (h+j) (a j))
    (need : ∀ j, ∃ z, Reused w s (a j+1) z ∧ h+j+5≤axis d z)
    (i : Nat) : Peaks w s d h a i := by
  have lo : N≤a i := by
    by_cases v : i=0
    · exact v.symm ▸ late
    have := (cross 0).ordered (cross i) (by omega)
    omega
  obtain ⟨z,read,deep⟩ := need (i+2)
  have first : FinalCross w s d (h+(↑(i+2):Int)-2) (a i) := by
    rw [show h+(↑(i+2):Int)-2=h+i by omega]; exact cross i
  have next : FinalCross w s d (h+(↑(i+2):Int)-1) (a (i+1)) := by
    rw [show h+(↑(i+2):Int)-1=h+(↑(i+1):Int) by omega]; exact cross (i+1)
  rcases two_intervals q lo first next (cross (i+2)) (by decide) read (by omega)
    with ⟨v,l,k,m,_⟩|⟨v,l,k,m,_⟩
  · exact .inl ⟨v,l,k,by omega⟩
  · exact .inr ⟨v,l,k,by omega⟩

noncomputable def bill (w : Word) (s : State) (xs : List Cell) (a : Nat → Nat) (j : Nat) :=
  spent w s xs (a j+1) (a (j+1)+1)

/-- At departure u there is some g whose currently observed crossings
could be final through level h+g, with an affordable partial last gap. -/
def Feasible (w : Word) (s : State) (xs : List Cell) (d : Side) (h : Int)
    (a₀ u K : Nat) : Prop :=
  ∃ (g : Nat) (p : Nat → Nat), h+g ≤ axis d (pos w s u) ∧ p 0=a₀ ∧
    (∀ j, j≤g → PrefixCross w s d (h+j) (p j) u) ∧
    (∀ j, j+2≤g → Peaks w s d h p j) ∧
    (∀ j, j≤g → total (bill w s xs p) 0 j ≤ K*j) ∧
    total (bill w s xs p) 0 g + spent w s xs (p g+1) (u+1) ≤ K*(g+1)

/-- Any true continuation with every prefix inside budget survives
this feasibility test at the current departure. Only budgets up to
L gaps are needed if the next crossing has yet to occur. -/
theorem prefix_survives (cross : ∀ j : Nat, FinalCross w s d (h+j) (a j))
    (peaks : ∀ i, Peaks w s d h a i) (after : a 0 < u)
    (bound : ∀ n, n ≤ L → total (bill w s xs a) 0 n ≤ K*n)
    (before : u ≤ a L) : Feasible w s xs d h (a 0) u K := by
  have ex : ∃ j, u ≤ a j := ⟨L,before⟩
  obtain ⟨_|g,stop,least⟩ := exists_least_nat _ ex
  · omega
  have pre (j : Nat) (le : j≤g) : a j < u := Nat.lt_of_not_ge (least j (by omega))
  have here := (cross g).stays u (pre g (Nat.le_refl _))
  have small : g+1≤L := Nat.le_of_not_gt (fun e => least L e before)
  refine ⟨g,a,here,rfl,?_,fun j _ => peaks j,fun j e => bound j (by omega),?_⟩
  · intro j e
    have z := cross j
    exact ⟨pre j e,z.heading,z.nearSide,z.farSide,fun t l _ => z.stays t l⟩
  · have upper := bound (g+1) small
    rw [total, Nat.zero_add] at upper
    exact Nat.le_trans (Nat.add_le_add_left (spent_mono w s xs (Nat.succ_le_succ stop)) _) upper

/-- A failed test in a bounded prefix gives a concrete over-budget
block of completed intervals, even if the final crossings were unknown
at the time of the test. Reaching level L permanently already
requires a visit to offset L+5 by the preceding pair of peaks. -/
theorem failed_prefix (cross : ∀ j : Nat, FinalCross w s d (h+j) (a j))
    (peaks : ∀ i, Peaks w s d h a i) (after : a 0<u)
    (size : 2 ≤ L)
    (depth : ∀ v, a 0<v → v≤u → axis d (pos w s v) ≤ h+L+4)
    (no : ¬Feasible w s xs d h (a 0) u K) :
    ∃ n, 0<n ∧ n≤L ∧ K*n < total (bill w s xs a) 0 n := by
  apply Classical.byContradiction
  intro bad
  apply no
  have inc (j k : Nat) (lt : j<k) : a j<a k :=
    (cross j).ordered (cross k) (by omega)
  have before : u≤a L := by
    apply Nat.le_of_not_gt
    intro e
    have le : a 0≤a (L-2) := by
      by_cases z : L-2=0
      · rw [z];exact Nat.le_refl _
      exact Nat.le_of_lt (inc _ _ (by omega))
    have mid := inc (L-2) (L-2+1) (by omega)
    have top := inc (L-2+1) L (by omega)
    have eq : L-2+2=L := by omega
    rcases peaks (L-2) with ⟨v,l,r,p⟩|⟨v,l,r,p⟩
    · have := depth v (by omega) (by omega)
      omega
    · rw [eq] at r
      have := depth v (by omega) (by omega)
      omega
  apply prefix_survives cross peaks after _ before
  intro n le
  cases n with
  | zero => simp [total]
  | succ n => exact Nat.le_of_not_gt (fun e => bad ⟨n+1,by omega,le,e⟩)

end TurmiteLean.Highways.Radius
