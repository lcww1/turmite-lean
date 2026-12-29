import Bands
/-! Only the rings of the band can generate new claims. There are at most
4r owners of shell r. Hence a band has a finite, irrevocable stopping rule. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home
open Ant Window Finset Filter Asymptotics
open scoped Classical
variable {d t s p q : ℕ}

def edgePt (r : ℕ) (a : ℕ × ℕ) : P :=
  let j : ℤ := 2 * (a.2:ℤ) - (r:ℤ)
  match a.1 with
  | 0 => (r,j)
  | 1 => (j,-(r:ℤ))
  | 2 => (-(r:ℤ),-j)
  | _ => (-j,r)

theorem all_sides {r : ℕ} {f : P} (k : Ant.norm f = r)
    (ev : diag f % 2 = 0) (pos : 0 < r) :
    f ∈ ((range 4) ×ˢ (range r)).image (edgePt r) := by
  rcases f with ⟨x,y⟩
  simp only [Ant.norm,Ant.diag] at k ev
  have bounds : -(r:ℤ) ≤ x ∧ x ≤ r ∧ -(r:ℤ) ≤ y ∧ y ≤ r ∧
      (x = -(r:ℤ) ∨ x = r ∨ y = -(r:ℤ) ∨ y = r) := by
    omega
  apply mem_image.mpr
  by_cases a : x = r ∧ y < r
  · refine ⟨(0,((y+(r:ℤ))/2).toNat),?_,?_⟩
    · simp only [mem_product,mem_range];omega
    · simp only [edgePt,Prod.mk.injEq];omega
  by_cases b : y = -(r:ℤ) ∧ x < r
  · refine ⟨(1,((x+(r:ℤ))/2).toNat),?_,?_⟩
    · simp only [mem_product,mem_range];omega
    · simp only [edgePt,Prod.mk.injEq];omega
  by_cases c : x = -(r:ℤ) ∧ -(r:ℤ) < y
  · refine ⟨(2,(((r:ℤ)-y)/2).toNat),?_,?_⟩
    · simp only [mem_product,mem_range];omega
    · simp only [edgePt,Prod.mk.injEq];omega
  refine ⟨(3,(((r:ℤ)-x)/2).toNat),?_,?_⟩
  · simp only [mem_product,mem_range];omega
  · simp only [edgePt,Prod.mk.injEq];omega

theorem single_limit (d t : ℕ) : (activations 1 d t).card ≤ 4*(d+2) := by
  have u : Set.InjOn outer ↑(activations 1 d t) := by
    intro z h y k e
    exact one_leader 0 t (in_band.mp h).1 (in_band.mp k).1
      (faithful (aligned _) (aligned _) e)
  have sub : (activations 1 d t).image outer ⊆
      ((range 4) ×ˢ (range (d+2))).image (edgePt (d+2)) := by
    intro y m
    obtain ⟨z,j,rfl⟩ := mem_image.mp m
    obtain ⟨_,x,y⟩ := in_band.mp j
    exact all_sides ((geometry z).2.1.trans (by omega)) (geometry z).1 (by omega)
  have a := (card_le_card sub).trans card_image_le
  rw [card_image_of_injOn u,card_product,card_range,card_range] at a
  exact a

theorem band_limit (d t : ℕ) : (activations 3 d t).card ≤ 12*d+36 := by
  have a := split_faces 1 d t
  have b := split_faces 1 (d+1) t
  have c := split_faces 1 (d+1+1) t
  have v := split_faces 3 d t
  rw [show d+3=d+1+1+1 by omega] at v
  have := single_limit d t
  have := single_limit (d+1) t
  have := single_limit (d+1+1) t
  omega

def Limit (p q d : ℕ) := q * (12*(d+p)+36)

theorem forever {bonus : ℕ → ℕ} (st : s ≤ t)
    (full : Limit p q d ≤ (trips 3 d s).card + bonus d) :
    PaidBand p q 3 d t bonus :=
  (Nat.mul_le_mul_left q (band_limit (d+p) t)).trans
    (full.trans (Nat.add_le_add_right (card_le_card (trips_mono 3 d st)) _))

end TurmiteLean.Highways.PhaseOne.Returns.Home
