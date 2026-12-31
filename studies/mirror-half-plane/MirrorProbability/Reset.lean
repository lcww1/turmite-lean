import MirrorProbability.Mean
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace TurmiteLean.Redraw.Probability.Ports
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation
noncomputable section

def clicks (x : Tape) (i : ℕ) := slot shortPairs (index (x i))
def always (_ : ℕ) := Rotor.right
def frameR (n : ℕ) := walk (clicks always) 0 n

def circuit : ℕ → Position
  | 0 => home
  | 1 => ((1,0),.east)
  | 2 => ((1,-1),.south)
  | _ => ((0,-1),.west)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem check_eight :
    (frameR 4).2 = 2 ∧ (frameR 8).2 = 4 ∧
    (frameR 8).1.opening (0,0) = 2 ∧ (frameR 8).1.opening (1,0) = 2 ∧
    (frameR 8).1.opening (1,-1) = 2 ∧ (frameR 8).1.opening (0,-1) = 2 := by
  decide +kernel

theorem trace_eight (i : ℕ) (h : i ≤ 8) : (frameR i).1.pos = circuit (i%4) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem outside (c : Cell) (a : c ≠ (0,0)) (b : c ≠ (1,0)) (d : c ≠ (1,-1)) (e : c ≠ (0,-1))
    (n : ℕ) (hn : n ≤ 8) : (frameR n).1.opening c = 0 ∧ (frameR n).1.hits c = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have ne : ¬pairAt (frameR n).1.pos.1 c := by
      rw [trace_eight n (by omega)]
      have h : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
      rcases h with h|h|h|h <;> simp [h,pairAt,circuit,home,mirror,a,b,d,e]
    have diff : c ≠ (frameR n).1.pos.1 := fun h => ne (.inl h)
    let p := prepare (clicks always (frameR n).2) (frameR n).1
    have g : p.opening c = 0 ∧ p.hits c = 0 ∧ p.pos = (frameR n).1.pos := by
      have w := ih (by omega)
      unfold p prepare
      split
      · simp [patch,ne,w]
      · exact ⟨w.1,w.2,rfl⟩
    change (finish shortPairs (moved shortPairs p)).opening c = 0 ∧
      (finish shortPairs (moved shortPairs p)).hits c = 0
    unfold finish
    split <;> simp [moved,g.1,g.2.1,g.2.2,diff,visible,beginLap]

theorem reset : Sync shortPairs shortPairs (frameR 8).1 (frameR 0).1 := by
  have p : (frameR 8).1.pos = home := trace_eight 8 le_rfl
  have g : Good shortPairs (frameR 8).1 := walk_good (clicks always) (a := 0) (by decide) 8
  have z := home_reset g p
  refine ⟨p,z,?_,fun c h => (h (by rw [z];exact ⟨rfl,rfl⟩)).elim⟩
  intro c
  obtain ⟨_,_,h0,h1,h2,h3⟩ := check_eight
  by_cases a : c = (0,0)
  · rw [a,h0]; rfl
  by_cases b : c = (1,0)
  · rw [b,h1]; rfl
  by_cases d : c = (1,-1)
  · rw [d,h2]; rfl
  by_cases e : c = (0,-1)
  · rw [e,h3]; rfl
  rw [(outside c a b d e 8 le_rfl).1]; rfl

theorem prefix_reset (x : Tape) (h : ∀ i, i < 4 → x i = .right) (j : ℕ) (hj : j ≤ 8) :
    walk (clicks x) 0 j = frameR j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have old := ih (by omega)
    have b := cnt_mono (clicks always) 0 hj
    have lim : (frameR 8).2 = 4 := check_eight.2.1
    change (walk (clicks always) 0 (j+1)).2 ≤ (frameR 8).2 at b
    unfold frameR at old ⊢
    simp only [walk,old] at b ⊢
    by_cases f : fresh (walk (clicks always) 0 j).1
    · rw [ite_eq_left f] at b
      have l : (walk (clicks always) 0 j).2 < 4 := by omega
      have e : clicks x (walk (clicks always) 0 j).2 = clicks always (walk (clicks always) 0 j).2 := by
        change slot shortPairs (index (x _)) = _
        rw [h _ l];rfl
      rw [e]
    · simp [tick,prepare,f]

theorem tail_sync (x z : Tape) (h : ∀ i, i < 4 → x i = .right)
    (tail : ∀ i, x (4+i) = z i) (j : ℕ) :
    Sync shortPairs shortPairs (walk (clicks x) 0 (8+j)).1 (walk (clicks z) 0 j).1 ∧
    (walk (clicks x) 0 (8+j)).2 = 4 + (walk (clicks z) 0 j).2 := by
  induction j with
  | zero => rw [Nat.add_zero,prefix_reset x h 8 le_rfl];exact ⟨reset,check_eight.2.1⟩
  | succ j ih =>
    obtain ⟨s,e⟩ := ih
    rw [Nat.add_succ]
    simp only [walk,e]
    have m (i : ℕ) : Matched (clicks x (4+i)) (clicks z i) := by
      unfold clicks; rw [tail];exact slot_match rfl
    refine ⟨tick_sync (walk_good _ (by decide) _) (walk_good _ (by decide) _) s (m _),?_⟩
    simp only [s.fresh_iff]
    split <;> omega

theorem restart {v : Word} (V : Both v) {a : ℕ} (ha : a < size v) (free : tag v a = none)
    (x z : Tape) (h : ∀ i, i < 4 → x i = .right) (tail : ∀ i, x (4+i) = z i) :
    (∀ i, i ≤ 8 → poses V a x i = circuit (i%4)) ∧
    (fun j => poses V a x (8+j)) = poses V a z := by
  constructor
  · intro i hi
    rw [reduce V ha,free]
    change (walk (clicks x) 0 i).1.pos = _
    rw [prefix_reset x h i hi]
    exact trace_eight i hi
  · funext j
    rw [reduce V ha,reduce V ha,free]
    exact (tail_sync x z h tail j).1.pos

end
end TurmiteLean.Redraw.Probability.Ports
