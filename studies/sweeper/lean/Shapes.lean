import Measures
namespace Sweeper.Memory.Shape

inductive Band where
 | top | bottom | mid
 deriving DecidableEq
open Band
structure Slot where
  zone : Band
  l : Nat
  a : Nat
  b : Nat

structure Limits where
  low : Nat
  high : Nat
  near : Nat
  far : Nat

def allowed (s : Slot) (n k : Nat) := match s.zone with
  | top => k=0
  | bottom => k=n
  | mid => 9 ≤ k ∧ k+10 ≤ n

def count (s : Slot) (n k : Nat) := 4*n + 4*k + s.l
def radius (s : Slot) (n k : Nat) := max (2*k+s.a) (2*(n-k)+s.b)
def bound (u : Limits) (s : Slot) : Bool := match s.zone with
  | top => decide (u.low ≤ s.l ∧ s.l ≤ u.high+240 ∧ s.a ≤ u.far+120 ∧
      s.b ≤ u.far ∧ u.near ≤ 60+s.b)
  | bottom => decide (u.low ≤ s.l+240 ∧ s.l ≤ u.high ∧ s.a ≤ u.far ∧
      s.b ≤ u.far+120 ∧ u.near ≤ 60+s.a)
  | mid => decide (u.low ≤ s.l+36 ∧ s.l ≤ u.high+40 ∧ s.a ≤ u.far+20 ∧
      s.b ≤ u.far+18 ∧ 2*u.near ≤ s.a+s.b+1)

theorem sound {u s n k} (h : bound u s) (hn : 60 ≤ n) (hk : allowed s n k) :
    4*n+u.low ≤ count s n k ∧ count s n k ≤ 8*n+u.high ∧
    n+u.near ≤ radius s n k ∧ radius s n k ≤ 2*n+u.far := by
  unfold count radius
  cases e : s.zone <;> simp only [bound,allowed,e,decide_eq_true_eq] at h hk <;> omega

abbrev Table := List (List Slot)
def member (v : Table) (s : Slot) := ∃ w ∈ v, s ∈ w
def someSlot (v : Table) (p : Slot → Bool) := v.any (fun w => w.any p)
def nearAt (u : Limits) (d : Nat) (s : Slot) :=
  decide (s.zone=mid ∧ ((s.a ≤ u.near+d+14 ∧ s.b+d+14 ≤ u.near) ∨
                         (s.a ≤ u.near+d+12 ∧ s.b+d+12 ≤ u.near)))
def cert (v : Table) (u : Limits) :=
  v.all (fun w => w.all (bound u)) &&
  someSlot v (fun s => decide (s.zone=top ∧ s.l=u.low)) &&
  someSlot v (fun s => decide (s.zone=bottom ∧ s.l=u.high)) &&
  someSlot v (fun s => decide ((s.zone=top ∧ s.b=u.far) ∨ (s.zone=bottom ∧ s.a=u.far))) &&
  someSlot v (nearAt u 0) && someSlot v (nearAt u 1)

def Represents (v : Table) (n : Nat) (P : Nat → Nat → Prop) :=
  ∀ l r, P l r ↔ ∃ s k, member v s ∧ allowed s n k ∧ count s n k=l ∧ radius s n k=r

structure Extrema (P : Nat → Nat → Prop) (n : Nat) (u : Limits) : Prop where
  bounds : ∀ l r, P l r → 4*n+u.low ≤ l ∧ l ≤ 8*n+u.high ∧ n+u.near ≤ r ∧ r ≤ 2*n+u.far
  low : ∃ r, P (4*n+u.low) r
  high : ∃ r, P (8*n+u.high) r
  near : ∃ l, P l (n+u.near)
  far : ∃ l, P l (2*n+u.far)

theorem limits {u v n} {P : Nat → Nat → Prop}
    (c : cert v u) (h : 60 ≤ n) (m : Represents v n P) : Extrema P n u := by
  simp only [cert,Bool.and_eq_true,someSlot,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨all,lo⟩,hi⟩,far⟩,even⟩,odd⟩ := c
  have ok (s : Slot) (k : Nat) (a : member v s) (b : allowed s n k) :=
    (m _ _).mpr ⟨s,k,a,b,rfl,rfl⟩
  have checked (s : Slot) (a : member v s) : bound u s := by
    obtain ⟨w,hw,hs⟩ := a
    exact all w hw s hs
  constructor
  · intro l r p
    obtain ⟨s,k,a,b,rfl,rfl⟩ := (m l r).mp p
    exact sound (checked s a) h b
  · obtain ⟨w,hw,s,hs,z,r⟩ := lo
    have k := ok s 0 ⟨w,hw,hs⟩ (by simp [allowed,z])
    rw [show count s n 0 = 4*n+u.low by unfold count;omega] at k
    exact ⟨_,k⟩
  · obtain ⟨w,hw,s,hs,z,r⟩ := hi
    have k := ok s n ⟨w,hw,hs⟩ (by simp [allowed,z])
    rw [show count s n n = 8*n+u.high by unfold count;omega] at k
    exact ⟨_,k⟩
  · have near : ∃ w ∈ v, ∃ s ∈ w, nearAt u (n%2) s := by
      rcases (show n%2=0 ∨ n%2=1 by omega) with k|k
      · rwa [k]
      · rwa [k]
    obtain ⟨w,hw,s,hs,a⟩ := near
    have mem : member v s := ⟨w,hw,hs⟩
    simp only [nearAt,decide_eq_true_eq] at a
    obtain ⟨z,r⟩ := a
    have k : ∃ j, allowed s n j ∧ radius s n j ≤ n+u.near := by
      rcases r with p|p
      · exact ⟨n/2-7,by simp only [allowed,z];omega,by unfold radius;omega⟩
      · exact ⟨n/2-6,by simp only [allowed,z];omega,by unfold radius;omega⟩
    obtain ⟨j,good,b⟩ := k
    have := (sound (checked s mem) h good).2.2.1
    have f := ok s j mem good
    rw [show radius s n j=n+u.near by omega] at f
    exact ⟨_,f⟩
  · obtain ⟨w,hw,s,hs,r⟩ := far
    have mem : member v s := ⟨w,hw,hs⟩
    have k : ∃ j, allowed s n j ∧ 2*n+u.far ≤ radius s n j := by
      rcases r with ⟨z,e⟩|⟨z,e⟩
      · exact ⟨0,by simp [allowed,z],by unfold radius;omega⟩
      · exact ⟨n,by simp [allowed,z],by unfold radius;omega⟩
    obtain ⟨j,good,b⟩ := k
    have := (sound (checked s mem) h good).2.2.2
    have f := ok s j mem good
    rw [show radius s n j=2*n+u.far by omega] at f
    exact ⟨_,f⟩
end Sweeper.Memory.Shape
