import Expansion
import Exclusion

/- Use three cycles of McNamara's infinite-plane transition at a time.
The bulk index can start anywhere. In particular it need not be 107. -/
namespace Sweeper.Triples

def Ready (k : Nat) (ox oy : Int) (n : Nat) (s : PSt) : Prop :=
  ∃ p, s = start2 p (ox-9*(n:Int)) (oy-3*(n:Int)) ∧
    Good (ox-9*(n:Int)) (oy-3*(n:Int)) (initQ 2 (k+3*n)).g p

def law (k : Nat) (ox : Int) : Expansion.Law :=
  ⟨0,2926+72*k,108,ox,-9,by omega,by decide,by decide⟩

private theorem assemble (s : PSt) (x y : Int) (hx : s.x = x)
    (hy : s.y = y+20) (hh : s.h = 3) : s = start2 s.p x y := by
  cases s
  simp only at hx hy hh
  simp [start2,hx,hy,hh]

theorem block {k n : Nat} {ox oy : Int} {s : PSt}
    (h : Ready k ox oy n s) :
    Ready k ox oy (n+1) (runP ((law k ox).cost n) s) := by
  obtain ⟨p,rfl,hp⟩ := h
  have step := forever 3 2 (k+3*n) (ox-9*(n:Int)) (oy-3*(n:Int)) p (by decide) hp
  simp only [show (initQ 2 (k+3*n)).x = 0 from rfl, Int.add_zero] at step
  let z := runP (tsum 2 (k+3*n) 3) (start2 p (ox-9*(n:Int)) (oy-3*(n:Int)))
  have hcost : (law k ox).cost n = tsum 2 (k+3*n) 3 := by
    change 2926+72*k+108+2*108*n =
      (12*(2+2*(k+3*n))+898) + ((12*(2+2*(k+3*n+1))+934) +
      ((12*(2+2*(k+3*n+1+1))+1058)+0))
    omega
  have hx : ox-9*(n:Int)-3*3 = ox-9*(↑(n+1:Nat):Int) := by omega
  have hy : oy-3*(n:Int)-3 = oy-3*(↑(n+1:Nat):Int) := by omega
  have hn : k+3*n+3 = k+3*(n+1) := by omega
  change z.x = ox-9*(n:Int)-3*3+0 ∧ z.y = oy-3*(n:Int)-3+20 ∧ z.h = 3 ∧
    Good (ox-9*(n:Int)-3*3) (oy-3*(n:Int)-3) (initQ 2 (k+3*n+3)).g z.p at step
  rw [hx,hy,hn, Int.add_zero] at step
  rw [hcost]
  refine ⟨z.p,?_,step.2.2.2⟩
  exact assemble z _ _ step.1 step.2.1 step.2.2.1

theorem prepared (k : Nat) (ox oy : Int) (p : Int → Int → Nat)
    (g : Good ox oy (initQ 2 k).g p) :
    Expansion.Certificate (law k ox) (fun t => (runP t (start2 p ox oy)).x)
      (fun n t => Ready k ox oy n (runP t (start2 p ox oy))) where
  entry := by
    change Ready k ox oy 0 (start2 p ox oy)
    exact ⟨p,by simp,by simpa using g⟩
  advance := by
    intro n t ht
    rw [runP_add]
    exact block ht
  observe := by
    rintro n t ⟨q,e,_⟩
    rw [e]
    change ox-9*(n:Int) = ox + (-9)*(n:Int)
    omega

theorem ideal (k : Nat) :
    ¬ Expansion.Tail (fun t => (runP t (start2 (idealPlane (initQ 2 k).g 0 0) 0 0)).x) :=
  (prepared k 0 0 _ (good_ideal _ 0 0)).exclude

private theorem lr_add (t j : Nat) (s : PSt) : runLR (t+j) s = runLR j (runLR t s) := by
  induction t generalizing s with
  | zero => simp [runLR]
  | succ t ih => rw [Nat.succ_add,runLR,ih,runLR]

private theorem heading (t : Nat) : (runLR t blankLR).h < 4 := by
  cases t with
  | zero => decide
  | succ t =>
    rw [lr_add]
    exact Nat.mod_lt _ (by decide : 0 < 4)

def reflected (t₀ : Nat) : Expansion.Law :=
  ⟨t₀,10630,108,1870,9,by decide,by decide,by decide⟩

/-- The Good window on the entire constrained half-plane is a premise. -/
theorem from_entry (t₀ : Nat) (e : entrance (runLR t₀ blankLR)) :
    Expansion.Certificate (reflected t₀) (fun t => (runLR t blankLR).x)
      (fun n t => Ready 107 (-1870) (-1077) n (mirror (runLR t blankLR))) where
  entry := by
    let s := runLR t₀ blankLR
    have hx : s.x = 1870 := e.1
    have hy : s.y = 1057 := e.2.1
    have hh : s.h = 1 := e.2.2.1
    change Ready 107 (-1870) (-1077) 0 (mirror s)
    exact ⟨(mirror s).p, by simp [mirror,start2,hx,hy,hh],by simpa using e.2.2.2⟩
  advance := by
    intro n t ht
    rw [lr_add,mirrored_run _ _ (heading t)]
    exact block ht
  observe := by
    rintro n t ⟨p,eq,_⟩
    have x := congrArg PSt.x eq
    change -(runLR t blankLR).x = -1870-9*(n:Int) at x
    change (runLR t blankLR).x = 1870+9*(n:Int)
    omega

theorem conditional (e : entrance (runLR 12676478447 blankLR)) :
    (∀ j : Nat, (runLR (12676478447+j*(10630+108*j)) blankLR).x = 1870+9*(j:Int)) ∧
    ¬ Expansion.Tail (fun t => (runLR t blankLR).x) :=
  ⟨(from_entry _ e).sample,(from_entry _ e).exclude⟩

end Sweeper.Triples
