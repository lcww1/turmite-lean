module
public import Reflect
@[expose] public section
namespace Layer
open Ant Local Dir
local instance : Clock := clock 1
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def border (s : P → Bool) (p : P) := (s (ends p).1 != s (ends p).2)
def core (s : P → Bool) (p : P) := s (ends p).1 && s (ends p).2
theorem literal : Transfer.compatible "LLRRL" := by
  intro n
  have h : ∀ j : Fin 5, "LLRRL".toList[j.val]? = some 'L' ↔ (1+j.val)%5 < 3 := by decide +kernel
  have a := h ⟨n%5,Nat.mod_lt _ (by decide)⟩
  change "LLRRL".toList[n%5]? = some 'L' ↔ (1+n)%5 < 3
  simpa only [Nat.add_mod_mod] using a
theorem literalMax (t : Nat) : Atlas.record "LLRRL" t = record t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Atlas.record,record,ih,Transfer.trajectory literal]
    simp only [Transfer.image,Transfer.reflNorm]
def inside (s : Ant.P → Bool) (i : Nat) : Nat := if s (face i) then 4 else 0

theorem endsNext (t : Nat) (e : 3 ≤ phase (run t)) :
    let p := (run t).p
    (face t=(ends p).1 ∧ face (t+1)=(ends p).2) ∨
    (face t=(ends p).2 ∧ face (t+1)=(ends p).1) := by
  simp only [face,ends,color]
  rw [run]
  simp only [step,out,show ¬phase (run t)<3 from by omega,ite_false]
  cases (run t).d <;> simp [axis,nw,left,go]

-- The difference between directed entry and exit counts is exactly the final bit.
theorem flow (s : Ant.P → Bool) (_z : s (0,0)=false) (t : Nat) :
    4*total (turns (border s)) t +
      8*total (readsAt (fun p => s (ends p).1 && s (ends p).2)) t ≤
      8*timeIn s (raw t) + inside s t := by
  induction t with
  | zero => simp [total,timeIn,raw]
  | succ t ih =>
    have i := incident (t+1) (tick t) (by rw [snoc];simp)
    simp only [tick] at i
    unfold inside timeIn at *
    rw [add,add,snoc,List.filter_append,List.length_append]
    simp only [List.filter_cons,List.filter_nil,readsAt,tick,turns,border]
    by_cases e : 3 ≤ phase (run t)
    · have c := endsNext t e
      dsimp only at c
      rcases c with ⟨f,g⟩|⟨f,g⟩ <;> rw [g,f] <;> rw [f] at ih <;>
        by_cases a : s (ends (run t).p).1 = true <;> by_cases b : s (ends (run t).p).2 = true <;>
        simp [a,b,e] at ih ⊢ <;> omega
    · rw [same t (by omega)]
      rcases i with f|f <;> rw [f] at ih ⊢ <;>
        by_cases a : s (ends (run t).p).1 = true <;> by_cases b : s (ends (run t).p).2 = true <;>
        simp [a,b,e] at ih ⊢ <;> omega

def square (p : P) (r : Nat) (q : P) :=
  decide (p.1-r-1 ≤ q.1 ∧ q.1 ≤ p.1+r ∧ p.2-r-1 ≤ q.2 ∧ q.2 ≤ p.2+r)
def edgeBand (p : P) (r : Nat) (q : P) :=
  ball p (r+1) q && !(ball p r q)
theorem centered (p : P) (r : Nat) : core (square p r) = ball p r := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [core,Bool.and_eq_true,square,decide_eq_true_eq,ballSpec]
  unfold ends
  split <;> simp only [nw] <;> omega

theorem belt (p : P) (r : Nat) (q : P) (e : border (square p r) q=true) :
    edgeBand p r q=true := by
  have n : ball p r q=false := by
    rw [←centered]
    unfold border at e
    unfold core
    grind
  have h : hit (square p r) q=true := by unfold border at e;unfold hit;grind
  rw [edgeBand,Bool.and_eq_true]
  refine ⟨?_,by simp [n]⟩
  rw [ballSpec]
  simp only [hit,Bool.or_eq_true,square,decide_eq_true_eq] at h
  unfold ends at h
  split at h <;> simp only [nw] at h <;> omega


def C (t : Nat) (p : P) (j : Nat) := total (turns (ball p j)) t
def B (t : Nat) (p : P) (j : Nat) := total (turns (border (square p j))) t

theorem ledger (p : P) (j t : Nat) :
    total (turns (hit (square p j))) t = C t p j+B t p j ∧
    C t p j+B t p j ≤ C t p (j+1) := by
  induction t with
  | zero => simp [C,B,total,raw]
  | succ t ih =>
    let q := (run t).p
    let s := square p j
    have a : hit s q = (ball p j q || border s q) := by
      rw [←centered]
      unfold s hit core border
      grind
    have z : ball p j q=true → ball p (j+1) q=true := by simp [ballSpec]; omega
    have h : border s q=true → ball p (j+1) q=true ∧ ball p j q=false := by
      intro k
      have b := belt p j q k
      simpa [edgeBand] using b
    unfold C B at *
    rw [add,add,add,add]
    simp only [turns,tick]
    unfold q s at *
    grind

theorem internal (t : Nat) (p : P) (j : Nat) (far : j+1 < norm p) :
    20*total (readsAt (ball p j)) t ≤ 49*C t p j+39*B t p j+70 := by
  have zero : square p j (0,0)=false := by
    simp [square,norm] at *
    omega
  have v := localEstimate t (square p j) zero 60 (by omega)
  rw [clockCost,(ledger p j t).1] at v
  have b := flow (square p j) zero t
  change 4*B t p j + 8*total (readsAt (core (square p j))) t ≤ _ at b
  rw [centered] at b
  unfold inside at b
  split at b <;> omega

def New (t : Nat) := ∀ a, a<t → norm (run a).p < norm (run t).p

-- Choose the outer side containing the record. Only the strict inner half is read.
def site (d : Dir) (p : P) (a b : Int) : P :=
 match d with
 | E => (p.1-a,p.2+b)
 | W => (p.1+a,p.2+b)
 | S => (p.1+b,p.2-a)
 | N => (p.1+b,p.2+a)
def patch (d : Dir) (p : P) (j : Nat) :=
  (List.range j).flatMap fun a =>
    (List.range (2*j+1)).map fun (b : Nat) => site d p (a+1 : Nat) ((b:Int)-j)

theorem size (d : Dir) (p : P) (j : Nat) : (patch d p j).length = 2*(j*j)+j := by
  have len (l : List Nat) : (l.flatMap fun a =>
    (List.range (2*j+1)).map fun (b : Nat) => site d p (a+1 : Nat) ((b:Int)-j)).length =
      l.length*(2*j+1) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,List.length_cons,Nat.add_mul]
      omega
  unfold patch
  rw [len,List.length_range,Nat.mul_add,Nat.mul_left_comm j 2]
  omega

theorem orient (p : P) : ∃ d, ∀ j q, norm q < norm p → ball p j q=true → q ∈ patch d p j := by
  have aux (d : Dir) (j : Nat) (a b : Int) (A : 0<a ∧ a≤j) (B : -(j:Int)≤b ∧ b≤j) :
      site d p a b ∈ patch d p j := by
    apply List.mem_flatMap.mpr
    refine ⟨(a-1).toNat,List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
    refine ⟨(b+j).toNat,List.mem_range.mpr (by omega), ?_⟩
    congr 1 <;> omega
  rcases (show p.1=norm p ∨ -p.1=norm p ∨ p.2=norm p ∨ -p.2=norm p by unfold norm;omega)
      with h|h|h|h
  · refine ⟨E,?_⟩
    intro j q lt mem
    rw [ballSpec] at mem
    unfold norm at *
    have eq : site E p (p.1-q.1) (q.2-p.2) = q := by simp [site,Prod.ext_iff];omega
    rw [←eq]; exact aux E j (p.1-q.1) (q.2-p.2) (by omega) (by omega)
  · refine ⟨W,?_⟩
    intro j q lt mem
    rw [ballSpec] at mem
    unfold norm at *
    have eq : site W p (q.1-p.1) (q.2-p.2) = q := by simp [site,Prod.ext_iff];omega
    rw [←eq]; exact aux W j (q.1-p.1) (q.2-p.2) (by omega) (by omega)
  · refine ⟨S,?_⟩
    intro j q lt mem
    rw [ballSpec] at mem
    unfold norm at *
    have eq : site S p (p.2-q.2) (q.1-p.1) = q := by simp [site,Prod.ext_iff];omega
    rw [←eq]; exact aux S j (p.2-q.2) (q.1-p.1) (by omega) (by omega)
  · refine ⟨N,?_⟩
    intro j q lt mem
    rw [ballSpec] at mem
    unfold norm at *
    have eq : site N p (q.2-p.2) (q.1-p.1) = q := by simp [site,Prod.ext_iff];omega
    rw [←eq]; exact aux N j (q.2-p.2) (q.1-p.1) (by omega) (by omega)

theorem grow (t j : Nat) (new : New t) (far : j+1<norm (run t).p) :
    40*C t (run t).p j ≤ 39*C t (run t).p (j+1)+40*(j*j)+20*j+70 := by
  let p := (run t).p
  obtain ⟨d,cov⟩ := orient p
  have k := (cap t (ball p j) (patch d p j) (by
    intro x h b
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact cov j _ (new i (List.mem_range.mp hi)) b)).1
  rw [size] at k
  have g := (ledger p j t).2
  have b := internal t p j far
  change 5*C t p j ≤ _ at k
  unfold p at *
  omega

#print axioms literalMax
#print axioms grow
end Layer
