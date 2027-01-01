import Proof
namespace Nine
open Role
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

-- Each entry is an individual visit, including forced interior visits.
def accepts (f : Role) (a b : Nat) (s : State) (r j : Nat) (h : List Visit) :
    List Nat → Bool
  | [] => r == 0 && within f s &&
          (List.range 4).all (fun i => decide (11 ≤ (s i).t ∧ (s i).t % 5 = 1)) &&
          score f h == a && (if f = G then score W h else score f h) == b
  | i :: w => decide (i < 4 ∧ (r = 0 ∨ i = j)) &&
              accepts f a b (step s i r) (rank s i r) ((i+1)%4) (⟨i,r,(s i).t⟩::h) w

theorem accepted {f a b s r j h w} (p : Reach s r j h)
    (e : accepts f a b s r j h w = true) :
    ∃ t u, Complete f t u ∧ score f u = a ∧ (if f = G then score W u else score f u) = b := by
  induction w generalizing s r j h with
  | nil =>
    simp only [accepts,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
      decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨hr,c⟩,d⟩,x⟩,y⟩ := e
    subst r
    exact ⟨s,h,⟨⟨j,p⟩,c,d⟩,x,y⟩
  | cons i w ih =>
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ih (Reach.next p e.1.1 e.1.2) e.2

def wordf : List Nat := [0, 1, 1, 3, 0, 1, 2, 2, 2, 2, 2, 3, 0, 1, 2, 1, 2, 3, 0, 1, 0, 1, 2, 3, 0, 2, 3, 0, 1, 2, 3, 0, 1, 2, 1, 2, 3, 0, 1, 2, 2, 2, 3, 0, 3, 2, 3, 3, 0]
theorem witnessf : ∃ s h, Complete F s h ∧ score F h = 0 ∧ score F h = 0 :=
  accepted (f:=F) (a:=0) (b:=0) (w:=wordf) Reach.initial (by decide +kernel)
#print axioms witnessf
def wordg6 : List Nat := [1, 2, 0, 1, 2, 3, 1, 1, 1, 2, 3, 0, 1, 1, 2, 2, 3, 0, 1, 2, 3, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 0, 1, 3, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0, 1]
theorem witnessg6 : ∃ s h, Complete G s h ∧ score G h = 6 ∧ score W h = 10 :=
  accepted (f:=G) (a:=6) (b:=10) (w:=wordg6) Reach.initial (by decide +kernel)
#print axioms witnessg6
def wordg5 : List Nat := [2, 3, 1, 2, 3, 0, 1, 1, 3, 3, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 1, 1, 2, 3, 0, 1, 2, 3, 3, 0, 1, 3, 0, 0, 1]
theorem witnessg5 : ∃ s h, Complete G s h ∧ score G h = 5 ∧ score W h = 10 :=
  accepted (f:=G) (a:=5) (b:=10) (w:=wordg5) Reach.initial (by decide +kernel)
#print axioms witnessg5
def wordh : List Nat := [0, 1, 1, 1, 1, 1, 2, 1, 2, 3, 1, 1, 2, 2, 2, 3, 0, 1, 2, 1, 2, 3, 0, 1, 2, 2, 2, 3, 0, 1, 2, 0, 1, 2, 3, 2, 2, 3, 0, 2, 3, 0, 1, 2, 3, 3, 3, 0, 1, 3, 0, 1, 3, 3, 3, 3, 0, 3, 0]
theorem witnessh : ∃ s h, Complete H s h ∧ score H h = 3 ∧ score H h = 3 :=
  accepted (f:=H) (a:=3) (b:=3) (w:=wordh) Reach.initial (by decide +kernel)
#print axioms witnessh
end Nine
