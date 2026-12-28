import TripBudget
/-!
A shortest overload needs a burst at each end, and a site preparing
across every split. These necessary conditions are used as a sufficient
family of tests. No growth assumption is used in the reduction.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.Windows
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] (lo hi : α → ℕ) (q : ℕ)

def Over (a b : ℕ) : Prop :=
  a ≤ b ∧ (b+1-a)*q < (jobs lo hi a b).card

def Test (a b : ℕ) : Prop :=
  a ≤ b ∧
  q < ((jobs lo hi a b).filter (fun i => lo i = a)).card ∧
  q < ((jobs lo hi a b).filter (fun i => hi i = b)).card ∧
  ∀ k, a ≤ k → k < b → ∃ i ∈ jobs lo hi a b, lo i ≤ k ∧ k < hi i

theorem shortest (fail : ¬ Room lo hi q) :
    ∃ a b, Over lo hi q a b ∧
    ∀ u v, v-u < b-a → ¬ Over lo hi q u v := by
  unfold Room at fail
  push Not at fail
  have ex : ∃ n, ∃ a b, b-a = n ∧ Over lo hi q a b := by
    obtain ⟨a,b,k,p⟩ := fail
    exact ⟨b-a,a,b,rfl,k,p⟩
  obtain ⟨a,b,e,p⟩ := Nat.find_spec ex
  exact ⟨a,b,p,fun u v h k => Nat.find_min ex (m:=v-u) (by omega) ⟨u,v,rfl,k⟩⟩

theorem ends {a b : ℕ} (p : Over lo hi q a b)
    (m : ∀ u v, v-u < b-a → ¬ Over lo hi q u v)
    (legal : ∀ i, lo i ≤ hi i) : Test lo hi q a b := by
  obtain ⟨ab,loss⟩ := p
  let J := jobs lo hi a b
  have enough (u v : ℕ) (l : u ≤ v) (k : v-u < b-a) :
      (jobs lo hi u v).card ≤ (v+1-u)*q :=
    le_of_not_gt fun e => m u v k ⟨l,e⟩
  have split (k : ℕ) (l : a ≤ k) (r : k < b) :
      (jobs lo hi a k).card + (jobs lo hi (k+1) b).card < J.card := by
    have d := Nat.add_le_add (enough a k l (by omega)) (enough (k+1) b (by omega) (by omega))
    rw [← Nat.add_mul,show k+1-a+(b+1-(k+1)) = b+1-a by omega] at d
    exact d.trans_lt loss
  refine ⟨ab,?_,?_,?_⟩
  · have r : (J.filter (fun i => ¬lo i = a)).card ≤ (b-a)*q := by
      by_cases h : a = b
      · have e : J.filter (fun i => ¬lo i = a) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro i w
          have := (mem_filter.mp (mem_filter.mp w).1).2
          have := (mem_filter.mp w).2
          have := legal i;omega
        simp [e]
      · refine le_trans (card_le_card ?_) (show (jobs lo hi (a+1) b).card ≤ (b-a)*q by
          simpa using enough (a+1) b (by omega) (by omega))
        intro i w
        obtain ⟨u,v⟩ := mem_filter.mp w
        obtain ⟨l,f⟩ := (mem_filter.mp u).2
        exact mem_filter.mpr ⟨mem_univ i,by omega,f⟩
    rw [show b+1-a = b-a+1 by omega,Nat.add_mul,one_mul] at loss
    have h := card_filter_add_card_filter_not (s:=J) (fun i => lo i = a)
    change _ < J.card at loss
    change q < (J.filter (fun i => lo i = a)).card
    omega
  · have r : (J.filter (fun i => ¬hi i = b)).card ≤ (b-a)*q := by
      by_cases h : a = b
      · have e : J.filter (fun i => ¬hi i = b) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro i w
          have := (mem_filter.mp (mem_filter.mp w).1).2
          have := (mem_filter.mp w).2
          have := legal i;omega
        simp [e]
      · have g := enough a (b-1) (by omega) (by omega)
        rw [show b-1+1=b by omega] at g
        refine le_trans (card_le_card ?_) g
        intro i w
        obtain ⟨u,v⟩ := mem_filter.mp w
        obtain ⟨l,f⟩ := (mem_filter.mp u).2
        exact mem_filter.mpr ⟨mem_univ i,l,by omega⟩
    rw [show b+1-a = b-a+1 by omega,Nat.add_mul,one_mul] at loss
    have h := card_filter_add_card_filter_not (s:=J) (fun i => hi i = b)
    change _ < J.card at loss
    change q < (J.filter (fun i => hi i = b)).card
    omega
  · intro k l r
    by_contra! no
    have sub : J ⊆ jobs lo hi a k ∪ jobs lo hi (k+1) b := by
      intro i h
      obtain ⟨x,y⟩ := (mem_filter.mp h).2
      apply mem_union.mpr
      by_cases s : lo i ≤ k
      · exact .inl (mem_filter.mpr ⟨mem_univ _,x,no i h s⟩)
      · exact .inr (mem_filter.mpr ⟨mem_univ _,by omega,y⟩)
    exact (not_le_of_gt (split k l r)) ((card_le_card sub).trans (card_union_le _ _))

theorem critical_iff (legal : ∀ i, lo i ≤ hi i) :
    Assignment lo hi q ↔ ∀ a b, Test lo hi q a b →
      (jobs lo hi a b).card ≤ (b+1-a)*q := by
  rw [assign_iff _ _ _ legal]
  refine ⟨fun h a b k => h a b k.1,fun h => ?_⟩
  by_contra fail
  obtain ⟨a,b,p,m⟩ := shortest _ _ _ fail
  exact not_le_of_gt p.2 (h a b (ends _ _ _ p m legal))
end TurmiteLean.Highways.Windows
