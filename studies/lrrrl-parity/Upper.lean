import Accounting
namespace Parity

theorem append {l m n : Nat} {a b : Tally}
    (u : Path l m a) (v : Path m n b) : Path l n (plus a b) := by
  induction v with
  | nil => exact u
  | @snoc r s i _ hi ih =>
    have eq : ∀ x y z, plus x (plus y z) = plus (plus x y) z := by
      intros; simp [plus, Nat.add_assoc]
    rw [eq]
    exact Path.snoc ih hi

def run (m : Nat) : List Nat → Exit
  | [] => ⟨m,zero,true⟩
  | i :: is =>
    let e := group m i
    let f := run e.m is
    ⟨f.m, plus e.t f.t, entries.contains i && e.done && f.done⟩

theorem runPath (m : Nat) (xs : List Nat) (h : (run m xs).done = true) :
    Path m (run m xs).m (run m xs).t := by
  induction xs generalizing m with
  | nil => exact Path.nil
  | cons i xs ih =>
    simp only [run, Bool.and_eq_true] at h
    have a : i ∈ entries := List.contains_iff_mem.mp h.1.1
    have b : Path m (group m i).m (group m i).t := by
      simpa [zero,plus] using (Path.snoc (Path.nil (start := m)) a)
    exact append b (ih _ h.2)

structure Template where
  pre : List Nat
  loop : List Nat
  post : List Nat

-- The lists record re-entry sites. Every intervening visit is forced.
def template : Nat → Template
  | 2 => ⟨[2, 3, 3, 4, 1, 4, 4, 4, 4, 5, 5, 5, 6, 6, 4, 5, 2, 1, 1, 3, 5, 6, 6, 1, 1],
          [],
          []⟩
  | 3 => ⟨[2, 3, 3, 4, 1, 4, 4, 4, 4, 5, 5, 6, 6, 4, 4, 2, 1, 3, 3, 4, 5, 2, 1, 1, 6, 4, 4, 1, 1, 6, 5, 5],
          [],
          []⟩
  | 4 => ⟨[1, 1, 1, 1, 1, 2, 3, 3, 4, 1, 3, 5, 6, 6, 6, 6, 5, 4, 4, 4, 6, 5, 4, 6, 1, 1, 1, 2, 3, 1, 5, 2, 3, 3, 4, 4, 6, 1, 1, 2, 2, 4, 4],
          [],
          []⟩
  | 5 => ⟨[1, 1, 1, 5, 4, 1, 1, 3, 3, 3, 2, 6, 6],
          [1, 1, 3, 2, 3, 3, 5, 4, 1, 3, 6, 4, 1, 2, 5, 6, 6, 6, 4, 4, 1, 1, 1, 2, 4, 5, 1, 1, 1, 4, 4, 2, 4, 4, 5, 4],
          [1, 1, 1, 3, 3, 5, 4, 2, 1, 6, 5, 4, 4, 2, 3, 6, 5, 6, 6, 1, 1, 1, 4, 4, 2, 2, 4, 4, 5, 4, 1, 1, 2, 2, 4, 4, 4]⟩
  | 6 => ⟨[1, 1, 1, 1, 1, 2, 3, 4, 1, 1, 2, 2, 3, 1, 1, 2, 3, 3, 4, 4],
          [5, 1, 1, 1, 2, 4, 4, 4, 5, 4, 1, 3, 4, 1, 2, 5, 6, 6, 6, 4, 4, 1, 1, 1, 2, 4, 5, 1, 1, 4, 4, 2, 3, 3, 3, 6],
          [5, 1, 1, 1, 2, 4, 4, 4, 5, 4, 1, 3, 4, 1, 2, 5, 6, 6, 6, 4, 4, 1, 1, 3, 5, 6, 2, 3, 3, 4, 5, 1, 1, 2, 2, 6, 6, 6, 4, 4, 5]⟩
  | 7 => ⟨[1, 1, 1, 5, 4, 4, 4, 6, 6, 6, 4],
          [5, 6, 1, 1, 1, 2, 4, 4, 4, 5, 4, 1, 3, 4, 1, 2, 5, 6, 6, 6, 4, 4, 1, 1, 1, 2, 4, 5, 1, 1, 4, 4, 2, 3, 3, 3],
          [5, 6, 1, 1, 1, 2, 3, 1, 4, 2, 3, 5, 6, 1, 1, 1, 2, 4, 4, 4, 5, 4, 1, 3, 4, 1, 2, 5, 6, 6, 6, 4, 4, 1, 1, 1, 2, 4, 5, 1, 1, 4, 4, 2, 3, 3, 3, 3, 5, 5, 6, 1, 1, 2, 2, 4, 4]⟩
  | 8 => ⟨[1, 1, 1, 1, 1, 2, 3, 4, 1, 1, 2, 3, 1, 4, 4, 4, 2, 3, 5],
          [5, 6, 1, 1, 1, 2, 4, 4, 4, 5, 4, 1, 3, 4, 1, 2, 5, 6, 6, 6, 4, 4, 1, 1, 1, 2, 4, 5, 1, 1, 4, 4, 2, 3, 3, 3],
          [5, 6, 1, 1, 1, 2, 4, 4, 4, 5, 4, 1, 3, 4, 1, 2, 5, 6, 6, 6, 4, 4, 1, 1, 1, 2, 4, 5, 1, 1, 4, 4, 2, 3, 3, 3, 5, 6, 1, 1, 1, 2, 4, 5, 3, 3, 6, 4, 5, 6, 1, 1, 2, 2, 6, 6, 6, 4, 4, 5]⟩
  | _ => ⟨[],[],[]⟩

def exactTally (a : Tally) (k q : Nat) : Bool :=
  a.c == k && a.u == k && a.v == k && a.w == k && a.x == k &&
  a.y == k && a.z == k && a.skips == q

theorem exactSpec {a : Tally} {k q : Nat} (h : exactTally a k q = true) :
    equalCounts k a ∧ a.skips = q := by
  simpa [exactTally, equalCounts, and_assoc] using h

def checkBase (j : Nat) : Bool :=
  let w := template j
  let a := run 0 w.pre
  let b := run a.m w.loop
  let c := run a.m w.post
  a.done && c.done && c.m == finish &&
    exactTally (plus a.t c.t) j (minimum j) &&
    (decide (j < 5) || (b.done && b.m == a.m && exactTally b.t 4 24))

set_option maxHeartbeats 50000000 in
theorem baseChecks : (List.range 7).all (fun i => checkBase (i+2)) = true := by
  decide +kernel

theorem pump {m : Nat} {a b t : Tally} (u : Path 0 m a) (v : Path m finish b)
    (loop : Path m m t) (gain : equalCounts 4 t) (price : t.skips = 24)
    (j r : Nat) (base : equalCounts j (plus a b)) (q : (plus a b).skips = minimum j) :
    ∃ s, Path 0 finish s ∧ equalCounts (j+4*r) s ∧
      s.skips = minimum j + 24*r := by
  suffices ∃ d, Path 0 m d ∧ equalCounts (j+4*r) (plus d b) ∧
      (plus d b).skips = minimum j + 24*r by
    obtain ⟨d,h,g,z⟩ := this
    exact ⟨_,append h v,g,z⟩
  induction r with
  | zero => exact ⟨a,u,base,q⟩
  | succ r ih =>
    obtain ⟨d,h,g,z⟩ := ih
    refine ⟨_,append h loop,?_⟩
    simp only [equalCounts, plus] at gain g z ⊢
    omega

theorem build (j r : Nat) (lo : 2 ≤ j) (hi : j ≤ 8) (ok : j < 5 → r = 0) :
    ∃ t, Path 0 finish t ∧ equalCounts (j+4*r) t ∧ t.skips = minimum (j+4*r) := by
  have h := List.all_eq_true.mp baseChecks (j-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at h
  simp only [checkBase, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hc⟩,hfin⟩,hbase⟩,hl⟩ := h
  have a := runPath _ _ ha
  have c := runPath _ _ hc
  rw [hfin] at c
  obtain ⟨base,q⟩ := exactSpec hbase
  rcases hl with hsmall | ⟨⟨hb,he⟩,hg⟩
  · rw [ok hsmall]
    exact ⟨_,append a c,base,q⟩
  · have b := runPath _ _ hb
    rw [he] at b
    obtain ⟨gain,price⟩ := exactSpec hg
    have e : minimum (j+4*r) = minimum j + 24*r := by
      unfold minimum
      split <;> split <;> omega
    rw [e]
    exact pump a c b gain price j r base q

theorem sharp (k : Nat) (lo : 2 ≤ k) :
    ∃ t, Path 0 finish t ∧ equalCounts k t ∧ t.skips = minimum k := by
  by_cases h : k < 5
  · exact build k 0 lo (by omega) (by simp)
  · let j := 5 + (k-5)%4
    let r := (k-5)/4
    have he : k = j+4*r := by unfold j r; omega
    rw [he]
    exact build j r (by unfold j; omega) (by unfold j; omega) (by unfold j; omega)
end Parity
