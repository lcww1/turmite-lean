import Model
namespace Four
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def perEvent (w : Weights) (s : Nat) (e : Event) := dot w (fun p => hit s p e)

theorem distribute (w : Weights) (s : Nat) (e : Event) (h : Trace) :
    value w s (e::h) = perEvent w s e + value w s h := by
  induction w with
  | nil => simp [value,dot,perEvent]
  | cons z w ih =>
    simp only [value,dot,perEvent,List.map_cons,List.sum_cons] at ih ⊢
    simp only [arrivals,List.map_cons,List.sum_cons,Int.mul_add] at ih ⊢
    omega

def GridOK (w : Weights) (s : Nat) :=
  (List.range 4).all fun i => (List.range 32).all fun t =>
    perEvent w s ⟨i,t,true⟩ == weight (face s) ⟨i,t,true⟩

theorem translate {w s h} (g : GridOK w s = true) (leg : Legal s h) :
    value w s h = score (face s) h := by
  have all (k h) (x : History (face s) k h) :
      value w s h = score (face s) h := by
    induction x with
    | done =>
      have z (l : Weights) : value l s [] = 0 := by
        induction l with
        | nil => rfl
        | cons a l ih =>
          simp only [value,dot,List.map_cons,List.sum_cons] at ih ⊢
          rw [ih]
          simp [arrivals]
      exact z w
    | @step k i h hi _ _ ih =>
      rw [distribute,ih]
      have eq : perEvent w s (event k i) = weight (face s) (event k i) := by
        simp only [GridOK,List.all_eq_true,List.mem_range,beq_iff_eq] at g
        specialize g i hi ((event k i).t) (Nat.mod_lt _ (by decide : 0 < 32))
        cases hx : (event k i).inside with
        | true =>
          have e : event k i = ⟨i,(event k i).t,true⟩ := by rw [←hx];rfl
          rw [e]; exact g
        | false =>
          have zero (l : Weights) : perEvent l s (event k i) = 0 := by
            induction l with
            | nil => rfl
            | cons z l hh =>
              simp only [perEvent,dot,List.map_cons,List.sum_cons] at hh ⊢
              rw [hh];simp [hit,hx]
          simp [zero,weight,hx]
      rw [eq]
      rfl
  exact all _ _ leg
end Four
