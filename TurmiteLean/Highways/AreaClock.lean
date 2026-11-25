import TurmiteLean.Highways.GrowthClock

/-! Rank transitions of the inclusive visited set on the two literal orbits. -/
namespace TurmiteLean.Highways.AreaClock
open TurmiteLean.Parity GrowthClock
open FourLeftFourRight (word)

def sites (w : Word) : Nat → List Cell
  | 0 => [(orbit w 0).cell]
  | n+1 => let old := sites w n; let x := (orbit w (n+1)).cell
           if x ∈ old then old else x::old

def area (w : Word) (t : Nat) := (sites w t).length

theorem distinct (w : Word) (t : Nat) : (sites w t).Nodup := by
  induction t with
  | zero => simp [sites]
  | succ t ih => simp only [sites]; split <;> simp_all

theorem mem_sites (w : Word) (t : Nat) (x : Cell) : x ∈ sites w t ↔ Seen w t x := by
  induction t with
  | zero => simp [sites,Seen,eq_comm]
  | succ t ih =>
    have next : Seen w (t+1) x ↔ Seen w t x ∨ (orbit w (t+1)).cell=x := by
      constructor
      · rintro ⟨u,hu,hx⟩
        by_cases early : u≤t
        · exact Or.inl ⟨u,early,hx⟩
        · exact Or.inr ((show u=t+1 by omega) ▸ hx)
      · rintro (⟨u,hu,hx⟩|hx)
        · exact ⟨u,by omega,hx⟩
        · exact ⟨t+1,by omega,hx⟩
    rw [next,← ih]
    simp only [sites]
    split
    next h => constructor
              · exact Or.inl
              · rintro (p|rfl) <;> assumption
    next => simp [eq_comm,or_comm]

theorem area_order (w v : Word) (t u : Nat) (sub : ∀ x, Seen w t x → Seen v u x) :
    area w t ≤ area v u :=
  (distinct w t).length_le_of_subset (l₂ := sites v u)
    (fun x hx => (mem_sites _ _ _).2 (sub x ((mem_sites _ _ _).1 hx)))

theorem mono (w : Word) {t u : Nat} (h : t≤u) : area w t ≤ area w u :=
  area_order _ _ _ _ (fun _ ⟨j,hj,eqn⟩ => ⟨j,Nat.le_trans hj h,eqn⟩)

theorem increment (w : Word) (t : Nat) : area w (t+1) ≤ area w t+1 := by
  simp only [area,sites]; split <;> simp

private theorem attainable_slow (m : Nat) : ∃ s, m ≤ area word s := by
  induction m with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    let D := sites word a
    let endTime := 4*D.length*4^D.length
    have escapes : ∃ v, v≤endTime ∧ (slow v).cell ∉ D := by
      classical
      apply Classical.byContradiction; intro h
      have allIn : ∀ v, v≤endTime → (slow v).cell ∈ D :=
        fun v hv => Classical.byContradiction (fun outside => h ⟨v,hv,outside⟩)
      exact (Nat.lt_irrefl endTime) (confined_prefix endTime D (distinct _ _) allIn)
    obtain ⟨v,_,newCell⟩ := escapes
    have late : a≤v := by
      apply Nat.le_of_not_gt; intro e
      exact newCell ((mem_sites _ _ _).2 ⟨v,by omega,rfl⟩)
    have add := List.nodup_cons.mpr ⟨newCell, distinct word a⟩
    have included : ((slow v).cell::D) ⊆ sites word v := by
      intro x hx
      apply (mem_sites _ _ _).2
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨v,Nat.le_refl _,rfl⟩
      · obtain ⟨j,hj,eqn⟩ := (mem_sites _ _ _).1 hx
        exact ⟨j,by omega,eqn⟩
    exact ⟨v,Nat.le_trans (Nat.succ_le_succ ha) (add.length_le_of_subset included)⟩

theorem attainable (m : Nat) : (∃ t, m≤area llrr t) ∧ ∃ s, m≤area word s := by
  obtain ⟨s,hs⟩ := attainable_slow m
  exact ⟨⟨s,Nat.le_trans hs (area_order _ _ _ _ (fun x => (footprint_sandwich s x).2))⟩,⟨s,hs⟩⟩

noncomputable def hit (w : Word) (m : Nat) : Nat :=
  open Classical in if h : ∃ t, m≤area w t then (exists_least_nat _ h).choose else 0

theorem hit_spec (w : Word) (m : Nat) (ex : ∃ t, m≤area w t) :
    m≤area w (hit w m) ∧ ∀ u, u<hit w m → area w u<m := by
  classical
  rw [hit,dite_eq_left ex]
  have h := (exists_least_nat _ ex).choose_spec
  exact ⟨h.1,fun u hu => Nat.lt_of_not_ge (h.2 u hu)⟩

theorem hit_exact (w : Word) (m : Nat) (pos : 0<m) (ex : ∃ t, m≤area w t) :
    area w (hit w m)=m := by
  obtain ⟨h,least⟩ := hit_spec w m ex
  cases e : hit w m with
  | zero => rw [e] at h; change m≤1 at h; change 1=m; omega
  | succ n =>
    have prev := least n (by omega)
    have inc := increment w n
    rw [e] at h
    omega

theorem area_at_offset (i k : Nat) (hk : k≤2*L i) :
    area word (2*T i+k)=area llrr (T i+min k (L i)) :=
  Nat.le_antisymm (area_order _ _ _ _ (fun x => (footprint_at_offset i k hk x).1))
    (area_order _ _ _ _ (fun x => (footprint_at_offset i k hk x).2))

noncomputable abbrev H4 (m : Nat) := hit llrr m
noncomputable abbrev H8 (m : Nat) := hit word m

theorem hit4_first (m : Nat) (pos : 0<m) : FirstAt llrr (fast (H4 m)).cell (H4 m) := by
  refine ⟨rfl,?_⟩
  intro u hu eqn
  have least := (hit_spec _ m (attainable m).1).2
  cases e : H4 m with
  | zero => omega
  | succ n =>
    rw [e] at eqn
    have old := (mem_sites llrr n _).2 ⟨u,by omega,eqn⟩
    have rank := hit_exact llrr m pos (attainable m).1
    change area llrr (H4 m)=m at rank
    rw [e] at rank
    have before := least n (by change n<H4 m; omega)
    simp only [area,sites,old,ite_true] at rank
    exact (Nat.ne_of_lt before) rank

private theorem exact_offset_clock (m i n : Nat) (pos : 0<m) (p : H4 m=T i+n) (hn : n<L i) :
    H8 m=2*T i+n := by
  have early := (hit_spec word m (attainable m).2).2
  have sufficient := (hit_spec llrr m (attainable m).1).1
  change m≤area llrr (H4 m) at sufficient
  rw [p] at sufficient
  have endEq := area_at_offset i n (by omega)
  rw [Nat.min_eq_left (by omega : n≤L i)] at endEq
  have upper : H8 m ≤ 2*T i+n := by
    apply Nat.le_of_not_gt; intro bad
    have h := early (2*T i+n) bad; omega
  by_cases earlier : H8 m < 2*T i+n
  · obtain ⟨j,k,hj,hk⟩ := tour_at ((H8 m)/2)
    let a := H8 m - 2*T j
    have clock : 2*T j+a=H8 m := by dsimp [a]; omega
    have here := area_at_offset j a (by dsimp [a]; omega)
    rw [clock] at here
    have lower := (hit_spec word m (attainable m).2).1
    change m≤area word (H8 m) at lower
    have first := (hit_spec llrr m (attainable m).1).2
    have bound : H4 m ≤ T j+min a (L j) := by
      apply Nat.le_of_not_gt; intro bad
      have e := first _ bad; omega
    -- At the earlier time the matching base prefix has already reached this
    -- cell, contrary to its exact first hit in the first pass.
    have found : Seen llrr (T j+min a (L j)) (fast (H4 m)).cell :=
      ⟨H4 m,bound,rfl⟩
    obtain ⟨v,hv,eqn⟩ := (footprint_at_offset j a (by dsimp [a]; omega) _).2 found
    have h := hit4_first m pos
    rw [p] at h eqn
    exact False.elim ((first_clock i n hn _ h).2 v (by omega) eqn)
  · omega

theorem physical_clock (m : Nat) (pos : 0<m) :
    ∃ i n, H4 m=T i+n ∧ n<L i ∧ H8 m=2*T i+n ∧ n≤2*(m-1) := by
  obtain ⟨i,n,p,hn⟩ := tour_at (H4 m)
  have clk := exact_offset_clock m i n pos p hn
  have first := hit4_first m pos
  by_cases zero : H4 m=0
  · exact ⟨i,n,p,hn,clk,by omega⟩
  · let D := sites llrr (H4 m-1)
    have covers : ∀ u, u<H4 m → (fast u).cell ∈ D :=
      fun u hu => (mem_sites _ _ _).2 ⟨u,by omega,rfl⟩
    obtain ⟨s,hit',_,_,err⟩ := first_clock_error _ _ first D covers
    have first' := first
    rw [p] at first'
    have same := first_clock i n hn _ first'
    rw [p] at hit'
    have eqn : s=2*T i+n := by
      by_cases lt : s<2*T i+n
      · exact False.elim (same.2 s lt hit'.1)
      · by_cases gt : 2*T i+n<s
        · exact False.elim (hit'.2 _ gt same.1)
        · omega
    have before := (hit_spec llrr m (attainable m).1).2 (H4 m-1) (by change _<H4 m; omega)
    change D.length<m at before
    exact ⟨i,n,p,hn,clk,by omega⟩

/-- Transfer an absolute doubling duration with only a linear endpoint allowance. -/
theorem transfer_epoch (m : Nat) (pos : 0<m) :
    H8 (2*m) - H8 m ≤ 2*(H4 (2*m)-H4 m)+2*(m-1) := by
  obtain ⟨_,_,a,_,b,c⟩ := physical_clock m pos
  obtain ⟨_,_,e,_,f,_⟩ := physical_clock (2*m) (by omega)
  omega

end TurmiteLean.Highways.AreaClock
