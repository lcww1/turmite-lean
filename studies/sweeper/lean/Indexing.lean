import Schedule
namespace Sweeper.Memory
set_option maxRecDepth 100000
def lead : Nat → Nat | 0 => 387 | _ => 383
def tailLen : Nat → Nat | 0 => 355 | 1 => 483 | _ => 323

theorem ol (q : Nat) (h : q < 3) : (opening q).length=lead q := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel
theorem cl (q : Nat) (h : q < 3) : (closing q).length=tailLen q := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel
theorem bl (q : Nat) (h : q < 3) : (bottomWord q).length=216 := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem high (q : Nat) (h : q < 3) :
    ((opening q).all fun e => decide (e.z≤0)) ∧ ((closing q).all fun e => decide (e.z≤0)) := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem low (q : Nat) (h : q < 3) :
    (bottomWord q).all fun e => decide (0≤e.z) := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem rl (y : Int) (w : List Event) : (rise y w).length=w.length := by simp [rise]
theorem dl (y : Int) (n : Nat) : (descent dropTile y n).length=20*n := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [descent,List.length_append,rl,ih,show dropTile.length=20 by rfl]
    omega
theorem ul (y : Int) (n : Nat) : (ascent riseTile y n).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ascent,List.length_append,rl,ih,show riseTile.length=4 by rfl]
    omega

theorem first (w u : List Event) {i : Nat} (h : i < w.length) :
    (w++u)[i]? = w[i]? := List.getElem?_append_left h
theorem later (w u : List Event) {i : Nat} (h : w.length ≤ i) :
    (w++u)[i]? = u[i-w.length]? := List.getElem?_append_right h

theorem atDown {n j r : Nat} (y : Int) (hj : j<n) (hr : r<20) :
    (descent dropTile y n)[20*j+r]? =
      (dropTile[r]?).map (liftY (y+2*j)) := by
  induction n generalizing j y with
  | zero => omega
  | succ n ih =>
    rw [descent]
    cases j with
    | zero =>
      rw [first _ _ (by rw [rl,show dropTile.length=20 by rfl];omega)]
      simp [rise]
    | succ j =>
      rw [later _ _ (by rw [rl,show dropTile.length=20 by rfl];omega),rl,
        show dropTile.length=20 by rfl,show 20*(j+1)+r-20=20*j+r by omega,
        ih _ (by omega),show y+2+2*j=y+2*(j+1:Nat) by omega]

theorem atUp {n j r : Nat} (y : Int) (hj : j<n) (hr : r<4) :
    (ascent riseTile y n)[4*(n-1-j)+r]? =
      (riseTile[r]?).map (liftY (y+2*j)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ascent]
    by_cases e : j=n
    · subst j
      rw [first _ _ (by rw [rl,show riseTile.length=4 by rfl];omega)]
      simp [rise]
    · rw [later _ _ (by rw [rl,show riseTile.length=4 by rfl];omega),
        rl,show riseTile.length=4 by rfl,show 4*(n+1-1-j)+r-4=4*(n-1-j)+r by omega,ih (by omega)]

theorem total (q n : Nat) (h : q<3) :
    clockQ q n = lead q+20*n+216+4*n+tailLen q := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;>
    simp only [clockQ,lead,tailLen] <;> omega

theorem beforeBottom (q n : Nat) {i : Nat} (hq : q<3) (b : i < lead q+20*n) :
    (schedule q n)[i]? = (opening q ++ descent dropTile 0 n)[i]? := by
  unfold schedule
  rw [first _ _ (by simp only [List.length_append,ol q hq,dl,ul,rl,bl q hq];omega),
      first _ _ (by simp only [List.length_append,ol q hq,dl,rl,bl q hq];omega),
      first _ _ (by simp only [List.length_append,ol q hq,dl];omega)]

theorem downIndex {q n j r : Nat} (hq : q<3) (hj : j<n) (hr : r<20) :
    (schedule q n)[lead q+20*j+r]? = (dropTile[r]?).map (liftY (2*j)) := by
  rw [beforeBottom q n hq (by omega),later _ _ (by rw [ol q hq];omega),ol q hq,
      show lead q+20*j+r-lead q=20*j+r by omega,atDown 0 hj hr,Int.zero_add]

theorem upIndex {q n j r : Nat} (hq : q<3) (hj : j<n) (hr : r<4) :
    (schedule q n)[lead q+20*n+216+4*(n-1-j)+r]? = (riseTile[r]?).map (liftY (2*j)) := by
  unfold schedule
  rw [first _ _ (by simp only [List.length_append,ol q hq,dl,ul,rl,bl q hq];omega),
      later _ _ (by simp only [List.length_append,ol q hq,dl,rl,bl q hq];omega)]
  simp only [List.length_append,ol q hq,dl,rl,bl q hq]
  rw [show lead q+20*n+216+4*(n-1-j)+r-(lead q+20*n+216)=4*(n-1-j)+r by omega,
    atUp 0 hj hr,Int.zero_add]

theorem upperIndex {q n i : Nat} (hq : q<3) (ho : i < lead q ∨ lead q+20*n+216+4*n ≤ i)
    (hi : i < clockQ q n) : ∃ e, (schedule q n)[i]? = some e ∧ e.z≤0 := by
  have g := high q hq
  simp only [List.all_eq_true,decide_eq_true_eq] at g
  rcases ho with u|u
  · rw [beforeBottom q n hq (by omega),first _ _ (by rw [ol q hq];omega)]
    have hh : i < (opening q).length := by rw [ol q hq];omega
    exact ⟨_,List.getElem?_eq_getElem hh,g.1 _ (List.getElem_mem hh)⟩
  · unfold schedule
    rw [later _ _ (by simp only [List.length_append,ol q hq,dl,ul,rl,bl q hq];omega)]
    simp only [List.length_append,ol q hq,dl,ul,rl,bl q hq]
    rw [total _ _ hq] at hi
    have hh : i-(lead q+20*n+216+4*n)<(closing q).length := by rw [cl q hq];omega
    exact ⟨_,List.getElem?_eq_getElem hh,g.2 _ (List.getElem_mem hh)⟩

theorem lowerIndex {q n i : Nat} (hq : q<3) (b : lead q+20*n ≤ i) (u : i < lead q+20*n+216) :
    ∃ e, (schedule q n)[i]? = some e ∧ 2*(n:Int) ≤ e.z := by
  unfold schedule
  rw [first _ _ (by simp only [List.length_append,ol q hq,dl,ul,rl,bl q hq];omega),
      first _ _ (by simp only [List.length_append,ol q hq,dl,rl,bl q hq];omega),
      later _ _ (by simp only [List.length_append,ol q hq,dl];omega)]
  simp only [List.length_append,ol q hq,dl,rise,List.getElem?_map]
  have hh : i-(lead q+20*n)<(bottomWord q).length := by rw [bl q hq];omega
  have z := low q hq
  simp only [List.all_eq_true,decide_eq_true_eq] at z
  rw [List.getElem?_eq_getElem hh]
  refine ⟨_,rfl,?_⟩
  have := z _ (List.getElem_mem hh)
  simp only [liftY];omega

theorem realDown {n j r : Nat} {v : Event} (hj : j<n) (hr : r<20) (f : dropTile[r]? = some v) :
    Realises n (lead (n%3)+20*j+r) (liftY (2*j) v) := by
  apply actual (by rw [total _ _ (by omega)];omega)
  rw [downIndex (by omega) hj hr,f];rfl

theorem realUp {n j r : Nat} {v : Event} (hj : j<n) (hr : r<4) (f : riseTile[r]? = some v) :
    Realises n (lead (n%3)+20*n+216+4*(n-1-j)+r) (liftY (2*j) v) := by
  apply actual (by rw [total _ _ (by omega)];omega)
  rw [upIndex (by omega) hj hr,f];rfl

end Sweeper.Memory
