import TurmiteLean.Parity.HeavyPacking

/-! Only boundary clocks can change membership of the heavy component.
Every illuminated excursion meets the boundary when the origin is
heavy. An exterior supplier must meet it twice. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access

open Excursion

def Boundary (N : Cell → Nat) (c : Cell) :=
  0 < N c ∧ N c ≤ 32 ∧ ∃ x, Core N x ∧ Adjacent x c

variable {σ : SymbolField} {a n : Nat}

private theorem core_high {N : Cell → Nat} {c : Cell} (h : Core N c) : 32 < N c := by
  cases h <;> assumption

private theorem cross (u v : Nat) (lo : a ≤ u) (hi : v < a+n)
    (order : u ≤ v)
    (diff : ¬ (Core (departureCount σ a n) (W σ u).cell ↔
      Core (departureCount σ a n) (W σ v).cell)) :
    ∃ j, u ≤ j ∧ j ≤ v ∧ Boundary (departureCount σ a n) (W σ j).cell := by
  apply Classical.byContradiction
  intro absent
  let N := departureCount σ a n
  have follow (x y : Nat) (l : u ≤ y) (h : y ≤ v)
      (edge : Adjacent (W σ x).cell (W σ y).cell) (core : Core N (W σ x).cell) :
      Core N (W σ y).cell := by
    rcases Nat.lt_or_ge 32 (N (W σ y).cell) with heavy|small
    · exact .step core edge heavy
    · have pos := departureCount_pos σ a n (W σ y).cell (y-a) (by omega)
        (by rw [show a+(y-a) = y by omega])
      exact False.elim (absent ⟨y,l,h,pos,small,_,core,edge⟩)
  apply diff
  suffices ∀ t, u ≤ t → t ≤ v → (Core N (W σ u).cell ↔ Core N (W σ t).cell) from
    this v order (Nat.le_refl _)
  intro t
  induction t with
  | zero => intro l _; rw [show u = 0 by omega]
  | succ t ih =>
    intro l r
    rcases Nat.eq_or_lt_of_le l with eq|lt
    · rw [eq]
    have near : Adjacent (W σ (t+1)).cell (W σ t).cell := ⟨_,(W_pred_cell σ t).symm⟩
    exact (ih (by omega) (by omega)).trans
      ⟨follow _ _ l r (adjacency_symmetric near),follow _ _ (by omega) (by omega) near⟩

structure Lit (σ : SymbolField) (a n : Nat) where
  site : Cell
  span : Span σ a n site
  heavy : 32 < departureCount σ a n site
  visit : ∃ t, span.u < t ∧ t < span.v ∧ departureCount σ a n (W σ t).cell ≤ 32

def active (p : Lit σ a n) (k : Nat) := decide (p.span.u < a+k ∧ a+k < p.span.v)

private theorem homeInside (p : Lit σ a n) (high : 32 < departureCount σ a n (0,0)) :
    ∃ b, p.span.u < b ∧ b < p.span.v ∧ Core (departureCount σ a n) (W σ b).cell := by
  obtain ⟨i,j,l,m,r,h,_⟩ := p.span.returns
  exact ⟨i,l,by omega,by rw [h.1]; exact .root high⟩

theorem contact_boundary (p : Lit σ a n) (high : 32 < departureCount σ a n (0,0)) :
    ∃ t, p.span.u < t ∧ t < p.span.v ∧ Boundary (departureCount σ a n) (W σ t).cell := by
  obtain ⟨b,l,r,home⟩ := homeInside p high
  obtain ⟨x,xl,xr,light⟩ := p.visit
  have lo := p.span.start
  have hi := p.span.stop
  have away : ¬ Core (departureCount σ a n) (W σ x).cell := by
    intro h
    exact Nat.not_lt_of_ge light (core_high h)
  rcases Nat.le_total b x with le|le
  · obtain ⟨t,lt,gt,h⟩ := cross (σ:=σ) (a:=a) (n:=n) b x (by omega)
      (by omega) le (fun e => away (e.mp home))
    exact ⟨t,by omega,by omega,h⟩
  · obtain ⟨t,lt,gt,h⟩ := cross (σ:=σ) (a:=a) (n:=n) x b (by omega)
      (by omega) le (fun e => away (e.mpr home))
    exact ⟨t,by omega,by omega,h⟩

theorem double_contact (p : Lit σ a n) (high : 32 < departureCount σ a n (0,0))
    (far : ¬ Core (departureCount σ a n) p.site) :
    ∃ x y, p.span.u < x ∧ x < y ∧ y < p.span.v ∧
      Boundary (departureCount σ a n) (W σ x).cell ∧
      Boundary (departureCount σ a n) (W σ y).cell := by
  obtain ⟨b,l,r,home⟩ := homeInside p high
  have lo := p.span.start
  have hi := p.span.stop
  obtain ⟨x,xl,xr,xb⟩ := cross (σ:=σ) (a:=a) (n:=n) p.span.u b lo (by omega) (by omega)
    (fun e => far (by have h := e.mpr home; rw [p.span.first] at h; exact h))
  obtain ⟨y,yl,yr,yb⟩ := cross (σ:=σ) (a:=a) (n:=n) b p.span.v (by omega) hi (by omega)
    (fun e => far (by have h := e.mp home; rw [p.span.last] at h; exact h))
  have big : 32 < departureCount σ a n (W σ b).cell := core_high home
  have hx := xb.2.1
  have hy := yb.2.1
  have heavy := p.heavy
  have nx : x ≠ p.span.u := by intro e; rw [e,p.span.first] at hx; omega
  have ny : y ≠ p.span.v := by intro e; rw [e,p.span.last] at hy; omega
  have mid : x ≠ b := by intro e; rw [e] at hx; omega
  exact ⟨x,y,by omega,by omega,by omega,xb,yb⟩

/-- Only times on the boundary during at least one selected trip. -/
def paid (ps : List (Lit σ a n)) (B : List Cell) :=
  (List.range n).filter fun k =>
    decide ((W σ (a+k)).cell ∈ B) && ps.any (fun p => active p k)

private theorem paid_volume (ps : List (Lit σ a n)) (B : List Cell) (nd : B.Nodup)
    (small : ∀ c ∈ B, departureCount σ a n c ≤ 32) :
    (paid ps B).length ≤ 32 * B.length := by
  apply selected_volume σ a n _ _ List.filter_sublist nd _ small
  intro k hk
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hk).2).1

/-- A list of illuminated heavy offers, with the exterior ones marked.
Count time overlap only on the boundary. Distinctness within a record
is unnecessary for this estimate. -/
theorem boundary_budget (ps : List (Lit σ a n)) (B : List Cell) (nd : B.Nodup)
    (front : ∀ c, c ∈ B ↔ Boundary (departureCount σ a n) c)
    (high : 32 < departureCount σ a n (0,0))
    (far : Lit σ a n → Bool)
    (mark : ∀ p ∈ ps, far p = true → ¬ Core (departureCount σ a n) p.site)
    (w : Nat) (width : ∀ k ∈ paid ps B, ps.countP (fun p => active p k) ≤ w) :
    ps.length + ps.countP far ≤ w * (paid ps B).length ∧
    (paid ps B).length ≤ 32 * B.length := by
  have need (p : Lit σ a n) (hp : p ∈ ps) :
      1 + (if far p then 1 else 0) ≤ (paid ps B).countP (active p) := by
    have low := p.span.start
    have stop := p.span.stop
    have mem (t : Nat) (u : p.span.u < t) (v : t < p.span.v)
        (edge : Boundary (departureCount σ a n) (W σ t).cell) :
        t-a ∈ (paid ps B).filter (active p) := by
      have yes : active p (t-a) = true := by simp only [active,decide_eq_true_eq]; omega
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,yes⟩
      rw [Bool.and_eq_true,decide_eq_true_eq,show a+(t-a) = t by omega]
      exact ⟨(front _).mpr edge,List.any_eq_true.mpr ⟨p,hp,yes⟩⟩
    rw [List.countP_eq_length_filter]
    split
    · rename_i yes
      obtain ⟨x,y,l,m,r,hx,hy⟩ := double_contact p high (mark p hp yes)
      have diff : [x-a,y-a].Nodup := by simp; omega
      apply diff.length_le_of_subset
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl
      · exact mem x l (by omega) hx
      · exact mem y (by omega) r hy
    · obtain ⟨x,l,r,hx⟩ := contact_boundary p high
      exact List.length_pos_of_mem (mem x l r hx)
  have all (xs : List (Lit σ a n)) (sub : xs ⊆ ps) :
      xs.length + xs.countP far ≤ (xs.map fun p => (paid ps B).countP (active p)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have := need x (sub (by simp))
      have := ih (fun _ h => sub (List.mem_cons_of_mem x h))
      rw [List.length_cons,List.countP_cons,List.map_cons,List.sum_cons]
      omega
  have total := all ps (fun _ h => h)
  rw [swap] at total
  exact ⟨Nat.le_trans total (cap (paid ps B) _ w width),
    paid_volume ps B nd (fun c h => ((front c).mp h).2.1)⟩

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access
