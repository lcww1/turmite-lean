import Velocity.Depth

/-! Two finite estimates. The sliding histories can overlap, and
matching data need only recur within M indices, not in a fixed block. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity
open Finset Memory
variable {x : ℕ → ℤ} {T N b K S : ℕ} {B : ℤ} {a : ℕ → ℕ}

theorem sliding (r : Records x B T N a) (b L : ℕ) :
    ∑ i ∈ range L, cost a b i ≤ b*T := by
  have eq : (∑ i ∈ range L, cost a b i) + (∑ i ∈ range L, a i) =
      ∑ i ∈ range L, a (b+i) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [cost,Nat.sub_add_cancel (r.mono _ _ (by omega : i ≤ i+b)),Nat.add_comm i]
  have cross := sum_range_add a b L
  rw [Nat.add_comm b L,sum_range_add] at cross
  have h : ∑ i ∈ range b, a (L+i) ≤ b*T := by
    have u := sum_le_card_nsmul (range b) (fun i => a (L+i)) T (fun i _ => r.bound _)
    simpa only [card_range,nsmul_eq_mul,Nat.cast_id] using u
  omega

theorem expensive (r : Records x B T N a) (hb : 0 < b) (hk : 0 < K)
    (L : ℕ) (s : Finset ℕ) (sub : s ⊆ range L)
    (high : ∀ i ∈ s, K*b < cost a b i) : s.card ≤ T / K := by
  have le : s.card*(K*b) ≤ b*T := by
    calc
      _ = ∑ _i ∈ s, K*b := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ ∑ i ∈ s, cost a b i := sum_le_sum fun i hi => (high i hi).le
      _ ≤ ∑ i ∈ range L, cost a b i := sum_le_sum_of_subset sub
      _ ≤ b*T := sliding r b L
  rw [← Nat.mul_assoc,Nat.mul_comm b] at le
  exact (Nat.le_div_iff_mul_le hk).mpr (Nat.le_of_mul_le_mul_right le hb)

/-- An isolated last occurrence of a given code owns the next 4S
slots of that code. Include a final overhang of 4S slots. -/
theorem isolated (hs : 0 < S) (code : ℕ → Fin S) (L : ℕ)
    (s : Finset ℕ) (sub : s ⊆ range L)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i < j → j ≤ i+4*S → code i ≠ code j) :
    4*s.card ≤ L+4*S := by
  let f : ℕ × ℕ → ℕ × Fin S := fun p => (p.1+p.2,code p.1)
  have bound : (s ×ˢ range (4*S)).card ≤ (range (L+4*S) ×ˢ (univ : Finset (Fin S))).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨i,u⟩ m
      obtain ⟨hi,hu⟩ := mem_product.mp m
      have := mem_range.mp (sub hi)
      have := mem_range.mp hu
      exact mem_product.mpr ⟨mem_range.mpr (show i+u < L+4*S by omega),mem_univ _⟩
    · rintro ⟨i,u⟩ m ⟨j,v⟩ n eq
      obtain ⟨hi,hu⟩ := mem_product.mp m
      obtain ⟨hj,hv⟩ := mem_product.mp n
      have := mem_range.mp hu
      have := mem_range.mp hv
      have same : i+u = j+v := congrArg Prod.fst eq
      have tag : code i = code j := congrArg Prod.snd eq
      rcases Nat.lt_trichotomy i j with h|h|h
      · exact (sep i hi j hj h (by omega) tag).elim
      · exact Prod.ext h (by change u=v;omega)
      · exact (sep j hj i hi h (by omega) tag.symm).elim
  rw [card_product,card_product,card_range,card_range,card_fin,
    ← Nat.mul_assoc,Nat.mul_comm s.card] at bound
  exact Nat.le_of_mul_le_mul_right bound hs

/-- A certificate in one signed direction includes the repeated reads
and headings, even though the Atlas only requires the positions. -/
def Tail (w : Word) (s : State) (e : Side) :=
  ∃ A p v, 0 < p ∧ 0 < coord e v ∧ Repeats w s A p v

variable {w : Word} {s : State} {e : Side}

theorem Tail.highway (tail : Tail w s e) : Highway w s := by
  obtain ⟨A,p,v,hp,hv,rep⟩ := tail
  refine ⟨A,p,v,hp,?_,rep.translates⟩
  intro eq
  subst v
  cases e <;> simp [coord] at hv

def width (w : Word) (K b : ℕ) := 4*kinds w (K*b)

/-- Single-scale inequality, multiplied by four. The last term on
the left returns all unused deeper steps for subsequent scales. -/
theorem one_scale (valid : Valid w s) (clean : Clear s e B)
    (r : Records (height w s e) B T N a) (no : ¬ Tail w s e)
    (hk : 0 < K) (hb : 0 < b) :
    3*N + 4*(depths (height w s e) T (b+width w K b)).card ≤
    4*b + width w K b + 4*(T/K) + 4*(depths (height w s e) T b).card := by
  classical
  obtain ⟨f,hf⟩ := history_codes valid clean r b (K*b)
  let M := width w K b
  let L := N-b
  let cheap := (range L).filter fun i => cost a b i ≤ K*b
  have sub : cheap ⊆ range L := filter_subset _ _
  have big := expensive r hb hk L (range L \ cheap) sdiff_subset (by
    intro i hi
    obtain ⟨m,h⟩ := mem_sdiff.mp hi
    exact lt_of_not_ge fun lo => h (mem_filter.mpr ⟨m,lo⟩))
  have total := card_sdiff_add_card_eq_card sub
  rw [card_range] at total
  let later (i : ℕ) := ∃ j ∈ cheap, i < j ∧ j ≤ i+M ∧ f i = f j
  let matched := cheap.filter later
  have sub' : matched ⊆ cheap := filter_subset _ _
  have total' := card_sdiff_add_card_eq_card sub'
  have last : 4*(cheap \ matched).card ≤ L+M := by
    refine isolated (kinds_pos w (K*b)) f L _ (Subset.trans sdiff_subset sub) ?_
    intro i hi j hj ij near same
    have m := mem_sdiff.mp hi
    exact m.2 (mem_filter.mpr ⟨m.1,j,(mem_sdiff.mp hj).1,ij,near,same⟩)
  have pay : matched.card + (depths (height w s e) T (b+M)).card ≤
      (depths (height w s e) T b).card := by
    apply count_charges r (fun t => (unit w s e t).1)
    intro i hi
    obtain ⟨c,j,c',ij,near,same⟩ := mem_filter.mp hi
    have lt := mem_range.mp (sub c')
    have top : j+b ≤ N := by unfold L at lt; omega
    refine ⟨j,ij,top,near,?_⟩
    by_contra fail
    apply no
    apply hf i j ij top (mem_filter.mp c).2 (mem_filter.mp c').2 same
    intro t l u
    exact le_of_not_gt fun v => fail ⟨t,l,u,v⟩
  have gap : N ≤ L+b ∧ L ≤ N := by unfold L; omega
  change 3*N + 4*(depths (height w s e) T (b+M)).card ≤
    4*b + M + 4*(T/K) + 4*(depths (height w s e) T b).card
  omega

end TurmiteLean.Highways.Velocity
