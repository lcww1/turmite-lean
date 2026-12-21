import Words
namespace Sweeper.Memory
attribute [local irreducible] Sweeper.runB logN

/- Lift the frame and induction of McNamara's IterB and Cycle to ordered reads. -/
theorem descent_iterBReads (A bulk : Row) (rp : List Row) (x : Int) (h : Nat) (hrp : rp.length = 2)
    (cert : runB 20 { g := [A, bulk, bulk], x := x, y := 1, h := h } = some { g := rp ++ [A], x := x, y := 3, h := h }) :
    ∀ (n : Nat) (pre post : List Row),
      logN (20 * n) { g := pre ++ [A] ++ List.replicate (2 * n) bulk ++ post, x := x, y := pre.length + 1, h := h }
        = descent (logN 20 { g := [A, bulk, bulk], x := x, y := 1, h := h }) pre.length n := by
  intro n
  induction n with
  | zero =>
    intro pre post
    simp [logN,descent]
  | succ n ih =>
    intro pre post
    have e20 : 20 * (n + 1) = 20 + 20 * n := by omega
    have e2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [e20]
    have hfirst := runB_emb pre (List.replicate (2 * n) bulk ++ post) 20 _ _ cert
    have hs : ({ g := pre ++ [A] ++ List.replicate (2 * (n + 1)) bulk ++ post, x := x, y := pre.length + 1, h := h } : St)
        = emb pre (List.replicate (2 * n) bulk ++ post) { g := [A, bulk, bulk], x := x, y := 1, h := h } := by
      simp only [emb, e2, List.replicate_succ, List.cons_append, List.append_assoc, List.nil_append,
        St.mk.injEq, true_and, and_true]
      omega
    rw [hs,combine (runB_runN _ _ _ hfirst),framed pre (List.replicate (2 * n) bulk ++ post) (runB_runN _ _ _ cert)]
    have hs2 : emb pre (List.replicate (2 * n) bulk ++ post) { g := rp ++ [A], x := x, y := 3, h := h }
        = { g := (pre ++ rp) ++ [A] ++ List.replicate (2 * n) bulk ++ post, x := x, y := (pre ++ rp).length + 1, h := h } := by
      simp only [emb, List.length_append, hrp, List.append_assoc, St.mk.injEq]
      exact ⟨trivial, trivial, by omega, trivial⟩
    rw [hs2, ih (pre ++ rp) post,descent]
    simp [hrp]

theorem return_iterBReads (Ap : Row) (rp rpp : List Row) (x : Int) (h : Nat) (hrp : rp.length = 2)
    (cert : runB 4 { g := rp ++ [Ap], x := x, y := 1, h := h } = some { g := [Ap] ++ rpp, x := x, y := -1, h := h }) :
    ∀ (n : Nat) (pre post : List Row),
      logN (4 * n) { g := pre ++ (List.replicate n rp).flatten ++ [Ap] ++ post, x := x,
                     y := pre.length + 2 * (n : Int) - 1, h := h }
        = ascent (logN 4 { g := rp ++ [Ap], x := x, y := 1, h := h }) pre.length n := by
  intro n
  induction n with
  | zero =>
    intro pre post
    simp [logN,ascent]
  | succ n ih =>
    intro pre post
    have e4 : 4 * (n + 1) = 4 + 4 * n := by omega
    rw [e4]
    have hF := flatten_replicate_lengthB rp hrp n
    have hfirst := runB_emb (pre ++ (List.replicate n rp).flatten) post 4 _ _ cert
    have hs : ({ g := pre ++ (List.replicate (n + 1) rp).flatten ++ [Ap] ++ post, x := x,
                 y := pre.length + 2 * ((n + 1 : Nat) : Int) - 1, h := h } : St)
        = emb (pre ++ (List.replicate n rp).flatten) post { g := rp ++ [Ap], x := x, y := 1, h := h } := by
      simp only [emb, List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc,
        List.length_append, hF, St.mk.injEq]
      exact ⟨trivial, trivial, by omega, trivial⟩
    rw [hs,combine (runB_runN _ _ _ hfirst),framed (pre ++ (List.replicate n rp).flatten) post (runB_runN _ _ _ cert)]
    have hs2 : emb (pre ++ (List.replicate n rp).flatten) post { g := [Ap] ++ rpp, x := x, y := -1, h := h }
        = { g := pre ++ (List.replicate n rp).flatten ++ [Ap] ++ (rpp ++ post), x := x,
            y := pre.length + 2 * (n : Int) - 1, h := h } := by
      simp only [emb, List.length_append, hF, List.append_assoc, List.cons_append,
        St.mk.injEq]
      exact ⟨trivial, trivial, by omega, trivial⟩
    rw [hs2, ih pre (rpp ++ post),ascent]
    simp [hF]
