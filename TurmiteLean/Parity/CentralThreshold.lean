import TurmiteLean.Parity.RadialQuota
import TurmiteLean.Parity.OutwardPeak

/-! An outward charge at a given clock has an exact critical width.
Work backwards from the candidate height until the most recent
equal or higher sample. The unvisited opening is a special case. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central

private def backwards (f : List Event → Int) (h : Int) : List Event → Nat
  | [] => h.toNat
  | e :: es =>
    let y := f (es.reverse ++ [e])
    if y < h then max (((h - y).toNat + 1) / 2) (backwards f h es) else 0

/-- First integer tolerance suppressing a step to height h after p.
The argument p excludes the candidate step. -/
def threshold (f : List Event → Int) (h : Int) (p : List Event) :=
  backwards f h p.reverse

theorem threshold_step (f : List Event → Int) (h : Int) (p : List Event) (e : Event) :
    threshold f h (p++[e]) =
      if f (p++[e]) < h then
        max (((h - f (p++[e])).toNat + 1) / 2) (threshold f h p)
      else 0 := by
  simp [threshold,backwards]

variable (start : SymbolField) (S : List Cell) (k : LineKey)

/-- Re-run the same line score with an arbitrary fixed tolerance. -/
def atWidth (b : Nat) (p : List Event) :=
  scan b (completedLine start S k) [] p ⟨0,0⟩

private theorem atWidth_step (b : Nat) (p : List Event) (e : Event) :
    atWidth start S k b (p++[e]) = (atWidth start S k b p).shift b
      (completedLine start S k (p++[e])) := by
  have run (f : List Event → Int) (pre v : List Event) (x : Ledger) :
      scan b f pre (v++[e]) x = (scan b f pre v x).shift b (f (pre++(v++[e]))) := by
    induction v generalizing pre x with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.cons_append,scan,ih,List.append_assoc,List.nil_append]
  simpa [atWidth] using run (completedLine start S k) [] p ⟨0,0⟩

private def centre (k : LineKey) (x : Ledger) : Int :=
  (outward k x : Int) - inward k x

private theorem cross (x : Ledger) (b : Nat) (z h : Int) :
    centre k (x.shift b z) + b < h ↔
      -orient k z < h ∧ (-orient k z + 2*(b:Int) < h ∨ centre k x + b < h) := by
  cases pol : toward k <;>
    simp [centre,Ledger.shift,orient,outward,inward,pol] <;> omega

private theorem before (b : Nat) (h : Int) (p : List Event) :
    centre k (atWidth start S k b p) + b < h ↔ b < threshold (Peak.score start S k) h p := by
  rw [← List.reverse_reverse p]
  generalize p.reverse = ys
  induction ys with
  | nil =>
    simp [threshold,backwards,centre,outward,inward,atWidth,scan]
  | cons e es ih =>
    rw [List.reverse_cons,atWidth_step,cross,ih,threshold_step]
    unfold Peak.score
    split <;> omega

def critical (p : List Event) (e : Event) :=
  threshold (Peak.score start S k) (Peak.score start S k (p++[e])) p

theorem event_iff (b : Nat) (p : List Event) (e : Event) :
    outward k (atWidth start S k b p) < outward k (atWidth start S k b (p++[e])) ↔
      b < critical start S k p e := by
  rw [critical,← before,atWidth_step]
  cases pol : toward k <;>
    simp [centre,Ledger.shift,Peak.score,orient,outward,inward,pol] <;> omega

/-- With the actual tolerance, 8G sites are necessary and sufficient
to erase this particular charge, where G is the critical width. -/
theorem charged_iff (p : List Event) (e : Event) :
    charged start S k p e = true ↔ capacity S k < 8 * critical start S k p e := by
  rw [charged,decide_eq_true_eq]
  change outward k (atWidth start S k (tolerance S k) p) <
    outward k (atWidth start S k (tolerance S k) (p++[e])) ↔ _
  rw [event_iff,tolerance]
  omega

/-- Clock-by-clock inclusion holds even if one subsequently keeps
only selected radii, lines, or sources. -/
theorem narrower {b B : Nat} (le : b ≤ B) (p : List Event) (e : Event)
    (hit : outward k (atWidth start S k B p) < outward k (atWidth start S k B (p++[e]))) :
    outward k (atWidth start S k b p) < outward k (atWidth start S k b (p++[e])) :=
  (event_iff start S k b p e).mpr (Nat.lt_of_le_of_lt le
    ((event_iff start S k B p e).mp hit))

/-- Stop at any prior barrier. A surviving charge at a weakly lower
height forces a strictly deeper than full-width dip *after* it. -/
theorem dip_after (f : List Event → Int) (b : Nat) (h : Int) (p t : List Event)
    (zero : f [] = 0) (barrier : h ≤ f p) (hit : b < threshold f h (p++t)) :
    ∃ u v, u++v = t ∧ f (p++u) + 2*(b:Int) < h := by
  rw [← List.reverse_reverse t] at hit ⊢
  generalize t.reverse = ys at hit ⊢
  induction ys with
  | nil =>
    simp only [List.reverse_nil,List.append_nil] at hit
    by_cases empty : p = []
    · subst p
      simp only [threshold,List.reverse_nil,backwards] at hit
      omega
    have snoc : ∃ xs e, p = xs ++ [e] := by
      have eq := List.reverse_reverse p
      cases g : p.reverse with
      | nil => rw [g,List.reverse_nil] at eq; exact False.elim (empty eq.symm)
      | cons e es =>
        rw [g,List.reverse_cons] at eq
        exact ⟨_,_,eq.symm⟩
    obtain ⟨xs,e,rfl⟩ := snoc
    rw [threshold_step,ite_eq_right (by omega)] at hit
    omega
  | cons e es ih =>
    rw [List.reverse_cons,← List.append_assoc,threshold_step] at hit
    rw [List.reverse_cons]
    split at hit
    · by_cases deep : f (p++(es.reverse++[e])) + 2*(b:Int) < h
      · exact ⟨_,[],List.append_nil _,deep⟩
      rw [← List.append_assoc] at deep
      obtain ⟨u,v,eq,low⟩ := ih (by omega)
      exact ⟨u,v++[e],by rw [← List.append_assoc,eq],low⟩
    · omega

/-- Either the new height alone exceeds the opening tolerance,
or a prior low supplies a full-width recovery. -/
theorem climb_or_dip (f : List Event → Int) (b : Nat) (h : Int) (p : List Event)
    (hit : b < threshold f h p) :
    (b:Int) < h ∨ ∃ u v, u++v = p ∧ f u + 2*(b:Int) < h := by
  rw [← List.reverse_reverse p] at hit ⊢
  generalize p.reverse = ys at hit ⊢
  induction ys with
  | nil =>
    simp only [List.reverse_nil,threshold,backwards] at hit
    exact Or.inl (by omega)
  | cons e es ih =>
    rw [List.reverse_cons,threshold_step] at hit
    rw [List.reverse_cons]
    split at hit
    · by_cases deep : f (es.reverse++[e]) + 2*(b:Int) < h
      · exact Or.inr ⟨_,[],List.append_nil _,deep⟩
      rcases ih (by omega) with h | ⟨u,v,eq,low⟩
      · exact Or.inl h
      · exact Or.inr ⟨u,v++[e],by rw [← List.append_assoc,eq],low⟩
    · omega

def spent (b : Nat) (p : List Event) := outward k (atWidth start S k b p)

private theorem counter_mono (b : Nat) (p t : List Event) :
    spent start S k b p ≤ spent start S k b (p++t) ∧
      inward k (atWidth start S k b p) ≤ inward k (atWidth start S k b (p++t)) := by
  induction t generalizing p with
  | nil => simp
  | cons e es ih =>
    have next := ih (p++[e])
    rw [List.append_assoc,List.singleton_append] at next
    have step := (atWidth start S k b p).shift_spec b (completedLine start S k (p++[e]))
    unfold spent at *
    rw [atWidth_step] at next
    cases pol : toward k <;> simp only [inward,outward,pol] at next ⊢ <;> simp_all only
      [Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem spent_mono (b : Nat) (p t : List Event) :
    spent start S k b p ≤ spent start S k b (p++t) :=
  (counter_mono start S k b p t).1

private theorem fits (b : Nat) (p : List Event) :
    let h := Peak.score start S k p
    let z := centre k (atWidth start S k b p)
    z - b ≤ h ∧ h ≤ z + b := by
  by_cases empty : p.reverse = []
  · have eq : p = [] := by simpa using congrArg List.reverse empty
    simp [eq,Peak.score_nil,centre,inward,outward,atWidth,scan]
    <;> split <;> omega
  cases he : p.reverse with
  | nil => contradiction
  | cons e es =>
    have eq := congrArg List.reverse he
    simp only [List.reverse_reverse,List.reverse_cons] at eq
    rw [eq,atWidth_step]
    have ok := (atWidth start S k b es.reverse).shift_spec b
      (completedLine start S k (es.reverse++[e]))
    cases pol : toward k <;>
      simp only [centre,Ledger.fits,Peak.score,orient,inward,outward,pol,
        Bool.false_eq_true,ite_true,ite_false] at ok ⊢ <;> omega

theorem rise (b : Nat) (p t : List Event) :
    Peak.score start S k (p++t) - Peak.score start S k p ≤
      (spent start S k b (p++t) : Int) - spent start S k b p + 2*(b:Int) := by
  have a := fits start S k b p
  have c := fits start S k b (p++t)
  have inc := (counter_mono start S k b p t).2
  dsimp only [centre,spent] at *
  omega

/-- If any charge survives d extra units of tolerance, then at least
d+1 outward units had already been spent at the narrower width. -/
theorem first_cost (b d : Nat) (p : List Event) (e : Event)
    (hit : b+d < critical start S k p e) :
    d + 1 ≤ spent start S k b (p++[e]) := by
  rcases climb_or_dip (Peak.score start S k) (b+d) _ p hit with high | ⟨u,v,rfl,low⟩
  · have ok := fits start S k b (p++[e])
    dsimp only [centre,spent] at *
    omega
  · have ok := rise start S k b u (v++[e])
    rw [← List.append_assoc] at ok
    omega

/-- Two surviving clocks at weakly decreasing heights cost an
additional 2d+1 units strictly after the earlier clock. -/
theorem reset_cost (b d : Nat) (p t : List Event) (e : Event)
    (hit : b+d < critical start S k (p++t) e)
    (noRise : Peak.score start S k ((p++t)++[e]) ≤ Peak.score start S k p) :
    spent start S k b p + 2*d + 1 ≤ spent start S k b ((p++t)++[e]) := by
  obtain ⟨u,v,rfl,low⟩ := dip_after _ (b+d) _ p t (Peak.score_nil start S k) noRise hit
  have prev := spent_mono start S k b p u
  have ok := rise start S k b (p++u) (v++[e])
  rw [← List.append_assoc,List.append_assoc p u v] at ok
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central
