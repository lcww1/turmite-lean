import Prefix

/-! Count the direction of a return with respect to the last crossings.
The cost and occupancy lemmas are conditional on explicit counts. -/
namespace TurmiteLean.Highways.Radius
open Memory

def FutureFloor (x : Nat → Int) (i : Nat) (h : Int) :=
  (∀ u, i ≤ u → h ≤ x u) ∧ ∃ u, i ≤ u ∧ x u = h

def TripFloor (x : Nat → Int) (i j : Nat) (h : Int) :=
  (∀ u, i ≤ u → u ≤ j → h ≤ x u) ∧ ∃ u, i ≤ u ∧ u ≤ j ∧ x u = h

variable {w : Word} {s : State} {d : Side} {x : Nat → Int}
    {a b i j : Nat} {h k m n : Int}

theorem gap_floor (p : FinalCross w s d h a) (r : FinalCross w s d (h+1) b)
    (lo : a < i) (hi : i ≤ b) :
    FutureFloor (fun u => axis d (pos w s u)) i h := by
  refine ⟨fun u l => p.stays u (by omega), b, hi, ?_⟩
  have := r.nearSide
  dsimp
  omega

theorem join_floor (past : FutureFloor x i h) (trip : TripFloor x i j m)
    (future : FutureFloor x j k) : h = min m k := by
  obtain ⟨l,t,g,e⟩ := past
  obtain ⟨l₁,u,p,_,r⟩ := trip
  obtain ⟨l₂,v,q,f⟩ := future
  have := l u p
  have := l v (by omega)
  by_cases z : t ≤ j
  · have := l₁ t g z
    omega
  · have := l₂ t (by omega)
    omega

/-- The preceding write is from an earlier gap precisely when q > f.
The two floors give a tie when the trip and future minima agree. -/
theorem renewal_iff (past : FutureFloor x i h) (trip : TripFloor x i j m)
    (future : FutureFloor x j k) :
    h < k ↔ x j - k < x j - m := by
  have := join_floor past trip future
  omega

/-- A repeat within a completed excursion, touching the boundary
column, has q < f. Its write and read are in the same final gap. -/
theorem uncharged_repeat (past : FutureFloor x i h) (trip : TripFloor x i j m)
    (future : FutureFloor x j k) (drop : ∃ t, j ≤ t ∧ x t < m) :
    h=k ∧ x j - m < x j - k := by
  obtain ⟨t,l,e⟩ := drop
  have := future.1 t l
  have := join_floor past trip future
  omega

theorem smaller_trip_iff
    (future : FutureFloor x j k) :
    x j - m < x j - k ↔ ∃ t, j ≤ t ∧ x t < m := by
  constructor
  · intro e
    obtain ⟨t,l,f⟩ := future.2
    exact ⟨t,l,by omega⟩
  · rintro ⟨t,l,f⟩
    have := future.1 t l
    omega

/-- The cut assigned to such a repeat is unique. -/
theorem unique_trip_floor (left : TripFloor x i j m)
    (right : TripFloor x i j n) : m=n := by
  obtain ⟨l,t,e,f,p⟩ := left
  obtain ⟨r,u,g,k,q⟩ := right
  have := l u g k
  have := r t e f
  omega

/-- A nonzero first contact in a final gap corresponds to a return from
a strictly earlier gap. The equivalence uses one real preceding departure,
not a guessed colour at the entrance. -/
theorem used_from_prior {z : Cell}
    (p : FinalCross w s d k a) (r : FinalCross w s d (k+1) b)
    (lo : a < j) (hi : j ≤ b)
    (prev : i < j) (atI : pos w s i = z) (atJ : pos w s j = z)
    (ink : old w s j ≠ 0) (none : ¬Hit w s (i+1) j z)
    (floor : FutureFloor (fun t => axis d (pos w s t)) i h)
    (trip : TripFloor (fun t => axis d (pos w s t)) i j m) :
    ((¬Hit w s (a+1) j z) ↔ m<k) ∧
    (m<k → Used w s (a+1) (b+1) z) := by
  have now := gap_floor p r lo hi
  have eq := join_floor floor trip now
  have early : i ≤ a ↔ m<k := by
    constructor
    · intro e
      have u := floor.1 a e
      have v := p.nearSide
      simp only at u
      omega
    · intro e
      apply Nat.le_of_not_gt
      intro bad
      obtain ⟨u,l,_,v⟩ := trip.2
      have z' := p.stays u (by omega)
      simp only at v
      omega
  have iff : (¬Hit w s (a+1) j z) ↔ m<k := by
    constructor
    · intro avoid
      exact early.mp (Nat.le_of_not_gt (fun e => avoid ⟨i,e,prev,atI⟩))
    · intro small visit
      obtain ⟨u,l,v,t⟩ := visit
      have := early.mpr small
      exact none ⟨u,by omega,v,t⟩
  exact ⟨iff,fun e => used_iff.mpr ⟨j,lo,by omega,atJ,ink,iff.mpr e⟩⟩

/-- A pair encodes its incoming horizontal heading, its intermediate
vertical heading, and its outgoing horizontal heading. Equal horizontal
headings use exactly one R. A column history begins and ends east. -/
def pairRights (a y b : Bool) : Nat :=
  (if a == y then 0 else 1) + (if y == b then 1 else 0)

def rights : List (Bool × Bool × Bool) → Nat
  | [] => 0
  | (a,y,b)::xs => pairRights a y b + rights xs

/-- A departure to either side makes the next arrival come from that
side, with reversed heading. -/
def columnChain (e : Bool) : List (Bool × Bool × Bool) → Prop
  | [] => e = false
  | (a,_,b)::xs => a = e ∧ columnChain (!b) xs

theorem column_parity (e : Bool) (xs : List (Bool × Bool × Bool))
    (chain : columnChain e xs) : rights xs % 2 = if e then 1 else 0 := by
  induction xs generalizing e with
  | nil => simp [columnChain] at chain; simp [chain,rights]
  | cons pair xs ih =>
    obtain ⟨a,y,b⟩ := pair
    rw [columnChain] at chain
    have step := ih (!b) chain.2
    rw [←chain.1,rights]
    cases a <;> cases y <;> cases b <;> simp [pairRights] at step ⊢ <;> omega

/-- A complete sequence of visits at an initially blank cell. -/
theorem site_cycle (n : Nat) :
    (n+2)/3 + (n+1)/3 + n/3 = n ∧ (n+1)/3 ≤ (n+2)/3 ∧ n/3 ≤ (n+1)/3 := by
  omega

/-- Two sets of N departures, one per checkerboard class. Within each
class, first visits start on zero and cycles are 0,1,2. Hence counts
of zeros, ones and twos are weakly decreasing. Ones are R turns. -/
theorem column_zeros {N z₀ z₁ a₀ a₁ b₀ b₁ : Nat}
    (left : z₀ + a₀ + b₀ = N) (right : z₁ + a₁ + b₁ = N)
    (l₁ : a₀ ≤ z₀) (l₂ : b₀ ≤ a₀) (r₁ : a₁ ≤ z₁) (r₂ : b₁ ≤ a₁)
    (odd : (a₀ + a₁) % 2 = 1) :
    2*N + 2 ≤ 3*(z₀ + z₁) := by
  by_cases e : z₀=z₁
  · by_cases le : a₀ = z₀ ∧ a₁ = z₁
    · omega
    · omega
  · omega

theorem sum_column_zeros {p z : Nat → Nat}
    (D : Nat) (column : ∀ i, i<D → p i + 2 ≤ 3*z i) :
    total p 0 D + 2*D ≤ 3*total z 0 D := by
  induction D with
  | zero => simp [total]
  | succ n ih =>
    have := ih fun i l => column i (by omega)
    have := column n (by omega)
    rw [total,total,Nat.zero_add]
    omega

/-- U counts useful links, Q the disjoint charged repeats, Z the zero
reads, W west steps. The second and third bounds require the two
external searches, and the stated partition. -/
theorem rate_ceiling {P D U Q W Z : Nat}
    (steps : P = 2*D + 4*W) (zeros : P+2*D ≤ 3*Z)
    (partition : U+Q+Z ≤ P)
    (one : 30*D ≤ W+Q) (four : 35*D ≤ W+4*Q) :
    3*U + 2*D ≤ 2*P ∧ 12*U + 374*D ≤ 11*P ∧
    48*U + 458*D ≤ 35*P := by
  omega

theorem rate_at_limit {P D U : Nat} (eq : P = 82*D)
    (bound : 12*U + 374*D ≤ 11*P) : U ≤ 44*D := by
  omega

end TurmiteLean.Highways.Radius
