import Measures
namespace Sweeper.Memory.Affine

/- Time stamps relative to the start of cycle n, active on [l,r).
   The difference r-l is the entire departure-to-read gap. -/
structure Line where
  s : Int
  c : Int
  deriving DecidableEq
def Line.eval (a : Line) (n : Int) := a.s*n + a.c
def below (a b : Line) := decide (a.s ≤ b.s ∧ a.eval 60 ≤ b.eval 60)

theorem below_ok {a b : Line} {n : Int} (hn : 60 ≤ n) (h : below a b) :
    a.eval n ≤ b.eval n := by
  obtain ⟨hs,he⟩ := of_decide_eq_true h
  have hc := Int.mul_le_mul_of_nonneg_right hs (show 0 ≤ n-60 by omega)
  rw [Int.mul_sub,Int.mul_sub] at hc
  simp only [Line.eval] at *
  omega

structure Arc where
  l : Line
  r : Line

def gap (a : Arc) : Line := ⟨a.r.s-a.l.s,a.r.c-a.l.c⟩
def active (a : Arc) (n j : Int) := a.l.eval n ≤ j ∧ j < a.r.eval n
def good (i : Arc) (g : Line) (a : Arc) : Bool :=
  below (gap a) g || below a.r i.l || below i.r a.l
def wins (i : Arc) (g : Line) (a : Arc) : Bool :=
  decide (gap a = g) && below a.l i.l && below i.r a.r

abbrev Table := List (List Arc)
def member (v : Table) (a : Arc) := ∃ w ∈ v, a ∈ w
def verifies (v : Table) (i : Arc) (g : Line) : Bool :=
  below ⟨48,1836⟩ g && v.all (fun w => w.all (good i g)) &&
  v.any (fun w => w.any (wins i g))

/- Only the combinatorial reduction of the physical walk to the cap table
   remains external. The body below checks both bounds for every segment. -/
structure Models (v : Table) (n j : Int) (P : Nat → Prop) : Prop where
  actual : ∀ a, member v a → active a n j → P ((gap a).eval n).toNat
  large : ∀ b, P b → (b:Int) ≤ 48*n+1836 ∨
    ∃ a, member v a ∧ active a n j ∧ (b:Int) = (gap a).eval n

theorem exactPeak {v : Table} {i : Arc} {g : Line} {n j : Int} {P : Nat → Prop}
    (cert : verifies v i g) (hn : 60 ≤ n) (here : active i n j)
    (m : Models v n j P) : Peak P (g.eval n).toNat := by
  simp only [verifies,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at cert
  obtain ⟨⟨low,up⟩,w,hw,a,ha,win⟩ := cert
  simp only [wins,Bool.and_eq_true,decide_eq_true_eq] at win
  constructor
  · rw [← win.1.1]
    apply m.actual a ⟨w,hw,ha⟩
    exact ⟨Int.le_trans (below_ok hn win.1.2) here.1,Int.lt_of_lt_of_le here.2 (below_ok hn win.2)⟩
  · intro b hb
    rcases m.large b hb with h|⟨u,⟨r,hr,hu⟩,h,eq⟩
    · have l : 48*n+1836 ≤ g.eval n := below_ok hn low
      omega
    have k := up r hr u hu
    simp only [good,Bool.or_eq_true] at k
    obtain ⟨l,r'⟩ := here
    obtain ⟨l',r''⟩ := h
    rcases k with (k|k)|k <;> have := below_ok hn k <;> omega

end Sweeper.Memory.Affine
