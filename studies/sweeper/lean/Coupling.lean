import Exclusion
import RecordJoins

/- Exact common future of a prepared RLRLLL walk and the certified
   LRLRRR half-plane. No equality assumption on the discarded wake. -/
namespace Sweeper.Memory

def E : Nat := 12676478447
def I : Nat := 241814
def T (i : Nat) := tsum 2 107 i
def window (ox oy : Int) (p : Int → Int → Nat) := start2 p ox oy

theorem stepTime (i q n : Nat) (bound : q < 3) :
    tsum q n (i+1) = tsum q n i + clockQ ((q+i)%3) (n+i) := by
  induction i generalizing q n with
  | zero =>
    simp [tsum, Nat.mod_eq_of_lt bound]
  | succ i ih =>
    rw [tsum,ih _ _ (by omega),←Nat.add_assoc,←tsum]
    rw [show ((q+1)%3+i)%3 = (q+(i+1))%3 by omega,
      show n+1+i=n+(i+1) by omega]

theorem cap (i : Nat) :
    T i + 24*i + 3490 ≤ T (i+1) ∧ T (i+1) ≤ T i + 24*i + 3650 := by
  unfold T
  rw [stepTime i 2 107 (by decide)]
  have h : (2+i)%3=0 ∨ (2+i)%3=1 ∨ (2+i)%3=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> simp only [clockQ] <;> omega

theorem bracket (t : Nat) : ∃ i, T i ≤ t ∧ t < T (i+1) := by
  induction t with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ t ih =>
    obtain ⟨i,h₁,h₂⟩ := ih
    by_cases r : t+1 < T (i+1)
    · exact ⟨i,by omega,r⟩
    · have := cap (i+1)
      exact ⟨i+1,by omega,by omega⟩

theorem mono {i j : Nat} (h : i ≤ j) : T i ≤ T j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih => change T i ≤ T (k+1); have := cap k; omega

variable {ox oy : Int} {p : Int → Int → Nat}
theorem span (g : Good ox oy (initQ 2 107).g p)
    {i t : Nat} (l : T i ≤ t) (u : t < T (i+1)) :
    let r := runP t (window ox oy p)
    ox - 3*i - 2 ≤ r.x ∧ r.x ≤ ox - 3*i + 47 := by
  have a := forever i 2 107 ox oy p (by decide) g
  let v := runP (T i) (window ox oy p)
  let w := initQ ((2+i)%3) (107+i)
  have b : v.x = ox-3*i+w.x ∧ v.y = oy-↑(asum 2 i)+w.y ∧ v.h=w.h ∧
      Good (ox-3*i) (oy-↑(asum 2 i)) w.g v.p := by
    simp only [show (initQ 2 107).x=0 by rfl,Int.add_zero] at a
    exact a
  have h : t-T i < clockQ ((2+i)%3) (107+i) := by
    have ht : T (i+1) = T i + clockQ ((2+i)%3) (107+i) := stepTime i 2 107 (by decide)
    omega
  have c := cycle_prefix ((2+i)%3) (107+i) (t-T i) (by omega) h
    (ox-3*i) (oy-↑(asum 2 i)) v.p b.2.2.2
  have e : (⟨v.p,ox-3*i+w.x,oy-↑(asum 2 i)+w.y,w.h⟩ : PSt) = v := by
    rw [← b.1,← b.2.1,← b.2.2.1]
  have rt : runP t (window ox oy p) = runP (t-T i) v := by
    unfold v
    rw [← runP_add, Nat.add_sub_of_le l]
  dsimp only
  rw [rt,← e]
  exact c

theorem half (g : Good ox oy (initQ 2 107).g p) (t : Nat) :
    (runP t (window ox oy p)).x ≤ ox + 47 := by
  obtain ⟨i,l,u⟩ := bracket t
  have h := (span g l u).2
  omega

theorem cover (a b : Int) (ha : -3 ≤ a) (hb : a ≤ 47) (lo : 0 ≤ b)
    (hi : b < ((initQ 2 107).g.length : Int)) :
    ∃ c, cell? (initQ 2 107).g a b = some c := by
  have width : ∀ r ∈ (initQ 2 107).g, r.length=51 := by decide +kernel
  have i : b.toNat < (initQ 2 107).g.length := by omega
  have r := List.getElem?_eq_getElem i
  have len := width _ (List.mem_of_getElem? r)
  have j : (a+3).toNat < ((initQ 2 107).g[b.toNat]).length := by omega
  exact ⟨_,by simp only [cell?, ite_eq_left (show 0≤b ∧ 0≤a+3 by omega), r, Option.bind_some]
              exact List.getElem?_eq_getElem j⟩

end Sweeper.Memory
