import TurmiteLean.Parity.RadialBands

/-! A two-sided version of the radial allocation theorem. Each landing
has both a minimum and a maximum eligible supply radius. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial

def want (l h : Nat) (e : Event) := decide (l ≤ landing e ∧ landing e ≤ h)
def offer (d t l h : Nat) (x : Cell) := decide (l ≤ level x + d ∧ level x ≤ h+t)

def demand (l h : Nat) (es : List Event) := (es.filter (want l h)).length
def supply (d t l h : Nat) (xs : List Cell) := (xs.filter (offer d t l h)).length

def Windows (q d t : Nat) (es : List Event) (xs : List Cell) :=
  ∀ l h, l ≤ h → q * demand l h es ≤ supply d t l h xs

inductive Close (d t : Nat) : List Event → List Cell → Prop where
  | nil : Close d t [] []
  | cons {e x es xs} : landing e ≤ level x + d → level x ≤ landing e + t →
      Close d t es xs → Close d t (e::es) (x::xs)

def Allocation (q d t : Nat) (es : List Event) (xs : List Cell) :=
  ∃ work paid, work.Perm (requests q es) ∧ paid.Nodup ∧ paid ⊆ xs ∧ Close d t work paid

variable {q d t : Nat} {es : List Event} {xs : List Cell}

theorem Close.meets (h : Close d t es xs) : Meets d es xs := by
  induction h with
  | nil => exact .nil
  | cons le _ _ ih => exact .cons le ih

theorem Close.bound (matchup : Close d t es xs) (l h : Nat) :
    demand l h es ≤ supply d t l h xs := by
  induction matchup with
  | nil => exact Nat.le_refl _
  | cons low high _ ih =>
    simp only [demand,supply,List.filter_cons,want,offer,decide_eq_true_eq] at ih ⊢
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem replicated (q l h : Nat) (es : List Event) :
    demand l h (requests q es) = q * demand l h es := by
  induction es with
  | nil => simp [requests,demand]
  | cons e es ih =>
    by_cases yes : want l h e = true <;>
      simp [demand,requests,yes,Nat.mul_add] at ih ⊢ <;> omega

theorem Allocation.necessary (a : Allocation q d t es xs) : Windows q d t es xs := by
  obtain ⟨work,paid,perm,nd,sub,p⟩ := a
  intro l h _
  have eq : demand l h work = demand l h (requests q es) :=
    (perm.filter (want l h)).length_eq
  rw [← replicated,← eq]
  apply Nat.le_trans (p.bound l h)
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro x hx
  obtain ⟨m,test⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨sub m,test⟩

private def Order {α : Type} (f : α → Nat) (xs : List α) :=
  xs.Pairwise fun x y => f x ≤ f y

private def Fits (d t : Nat) (es : List Event) (xs : List Cell) :=
  ∀ e ∈ es, ∀ h ≥ landing e, demand (landing e) h es ≤ supply d t (landing e) h xs

private theorem nonempty (e : Event) (es : List Event) :
    1 ≤ demand (landing e) (landing e) (e::es) := by
  simp [demand,want]

private theorem monotone (l k h : Nat) (es : List Event) (le : l ≤ k) :
    demand k h es ≤ demand l h es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons _ _ ih =>
    simp only [demand,List.filter_cons,want,decide_eq_true_eq] at ih ⊢
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

/-- Requests and sites are both in increasing order. Discard sites
too near the gate, then use the first eligible site. -/
private theorem greedy (a : Order landing es) (b : Order level xs) (ok : Fits d t es xs) :
    ∃ paid, paid.Sublist xs ∧ Close d t es paid := by
  induction xs generalizing es with
  | nil =>
    cases es with
    | nil => exact ⟨[],.slnil,.nil⟩
    | cons e es =>
      have z := ok e (by simp) (landing e) (by omega)
      have h := nonempty e es
      simp [supply] at z
      omega
  | cons x xs ih =>
    obtain ⟨small,sorted⟩ := List.pairwise_cons.mp b
    cases es with
    | nil => exact ⟨[],List.nil_sublist _,.nil⟩
    | cons e es =>
      obtain ⟨early,more⟩ := List.pairwise_cons.mp a
      by_cases before : level x+d < landing e
      · have skip : Fits d t (e::es) xs := by
          intro f mem h le
          have lower : landing e ≤ landing f := by
            rcases List.mem_cons.mp mem with rfl|inTail
            · exact Nat.le_refl _
            · exact early _ inTail
          have test : offer d t (landing f) h x = false := by simp [offer]; omega
          have fit := ok f mem h le
          simpa [supply,test] using fit
        obtain ⟨paid,sub,g⟩ := ih a sorted skip
        exact ⟨paid,sub.cons _,g⟩
      have upper : level x ≤ landing e+t := by
        apply Nat.le_of_not_lt
        intro high
        have out : (x::xs).filter (offer d t (landing e) (landing e)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y mem
          have le : level x ≤ level y := by
            rcases List.mem_cons.mp mem with rfl|hy
            · exact Nat.le_refl _
            · exact small _ hy
          simp [offer]; omega
        have fit := ok e (by simp) (landing e) (by omega)
        rw [supply,out,List.length_nil] at fit
        have := nonempty e es
        omega
      have rest : Fits d t es xs := by
        intro f mem h le
        have ord := early f mem
        by_cases use : landing f ≤ level x+d
        · -- If x also lies in the remaining window, move its lower end
          -- to the earliest request. This adds that request and no sites.
          have fit := ok e (by simp) h (by omega)
          have same : supply d t (landing e) h xs = supply d t (landing f) h xs := by
            unfold supply
            apply congrArg List.length
            apply List.filter_congr
            intro y hy
            have := small _ hy
            simp [offer,show landing e ≤ level y + d by omega,
              show landing f ≤ level y + d by omega]
          have mono : demand (landing f) h es ≤ demand (landing e) h es := by
            exact monotone _ _ _ _ ord
          have left : want (landing e) h e = true := by simp [want]; omega
          have right : offer d t (landing e) h x = true := by simp [offer]; omega
          simp only [demand,supply] at same fit mono ⊢
          simp [left,right] at fit
          omega
        · have fit := ok f (by simp [mem]) h le
          have out : offer d t (landing f) h x = false := by simp [offer,use]
          simp only [supply,demand,List.filter_cons,out,Bool.false_eq_true,ite_false] at fit ⊢
          split at fit <;> (try rw [List.length_cons] at fit) <;> omega
      obtain ⟨paid,sub,g⟩ := ih more sorted rest
      exact ⟨x::paid,sub.cons_cons _,.cons (by omega) upper g⟩

private theorem sort {α : Type} (f : α → Nat) (ys : List α) :
    ∃ zs, zs.Perm ys ∧ Order f zs := by
  let le := fun a b => decide (f a ≤ f b)
  have trans (x y z : α) : le x y = true → le y z = true → le x z = true := by
    simp [le]; omega
  have all (x y : α) : (le x y || le y x) = true := by simp [le]; omega
  exact ⟨_,List.mergeSort_perm ys le,
    (List.pairwise_mergeSort trans all ys).imp fun h => of_decide_eq_true h⟩

/-- Sharp, including multiplicity at a single landing and tied radii.
Checking all intervals replaces all subsets of individual requests. -/
theorem allocation_iff (nd : xs.Nodup) :
    Allocation q d t es xs ↔ Windows q d t es xs := by
  refine ⟨Allocation.necessary,fun h => ?_⟩
  obtain ⟨work,perm,a⟩ := sort landing (requests q es)
  obtain ⟨stock,order,b⟩ := sort level xs
  have ok : Fits d t work stock := by
    intro e _ hi le
    have left : demand (landing e) hi work = demand (landing e) hi (requests q es) :=
      (perm.filter _).length_eq
    have right : supply d t (landing e) hi stock = supply d t (landing e) hi xs :=
      (order.filter _).length_eq
    rw [left,right,replicated]
    exact h _ _ le
  obtain ⟨paid,sub,good⟩ := greedy a b ok
  exact ⟨work,paid,perm,sub.nodup (order.symm.nodup nd),
    fun _ mem => order.subset (sub.subset mem),good⟩

/-- A proposed assignment can use any finite list of distinct sites
identified from the endpoints. No assertion of a complete support
enumeration, or of a visit count at those sites, is needed. -/
theorem endpoint_bound (σ : SymbolField) (a n : Nat) (ks : List LineKey)
    (q d t : Nat) (xs : List Cell) (nd : xs.Nodup)
    (seen : ∀ x ∈ xs, Visible (snap σ a) (snap σ (a+n)) x) :
    let tr := trace σ a n
    let S := touched tr
    let start := (W σ a).symbols
    let es := chargedEvents start S ks tr
    Windows q d t es xs →
      Allocation q d t es xs ∧ Packing q d es S ∧ q*outside start S ks tr ≤ S.length := by
  intro tr S start es win
  have pay := (allocation_iff nd).mpr win
  refine ⟨pay,?_⟩
  obtain ⟨work,paid,perm,clean,sub,ok⟩ := pay
  have subset : paid ⊆ S := fun x mem => visible_touched (seen x (sub mem))
  have size : es.length = outside start S ks tr := events_count σ a n S (distinct_keys _) ks
  refine ⟨⟨work,paid,perm,clean,subset,ok.meets⟩,?_⟩
  rw [← size,← request_count,← perm.length_eq,ok.meets.sizes]
  exact clean.length_le_of_subset subset

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial
