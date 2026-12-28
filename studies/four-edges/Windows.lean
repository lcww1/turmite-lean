import Limits

/- Any one coordinate of a translating path is a periodic sequence plus
a linear trend. Two opposite strict records provide a finite obstruction. -/
namespace TurmiteLean.Highways.Islands
open Memory Excursions Short
variable {a p t u b : Nat} {v : Cell} {h : Side}

def RecordAt (h : Side) (t : Nat) :=
  ∀ i, i<t → level h (Z i) < level h (Z t)

theorem opp_level (h : Side) (z : Cell) :
    level h.opposite z = -level h z := by
  cases h <;> simp [level,view,Side.opposite]

theorem record_drift (tr : Translates rule blank a p v) (hp : 0<p)
    (recAt : RecordAt h t) (late : a+p≤t) : 0 < level h v := by
  have earlier := recAt (t-p) (by omega)
  have e := tr (t-p) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at e
  unfold Z at earlier
  rw [e,add_level] at earlier
  omega

theorem opposite_records (tr : Translates rule blank a p v) (hp : 0<p)
    (r : RecordAt h t) (s : RecordAt h.opposite u) : min t u < a+p := by
  apply Nat.lt_of_not_ge
  intro bad
  have := record_drift tr hp r (by omega)
  have z := record_drift tr hp s (by omega)
  rw [opp_level] at z
  omega

def BothSides (h : Side) : Prop :=
  ∀ n : Nat, ∃ t u, n ≤ t ∧ n ≤ u ∧ RecordAt h t ∧ RecordAt h.opposite u

theorem recurring_records (r : BothSides h) :
    ¬Highway rule blank ∧ DeepRead rule blank := by
  have no : ¬Highway rule blank := by
    rintro ⟨a,p,v,hp,_,tr⟩
    obtain ⟨t,u,l,k,rt,ru⟩ := r (a+p)
    have := opposite_records tr hp rt ru
    omega
  exact ⟨no,deep_criterion.mp no⟩

theorem later_record {c : Int} (inside : ∀ i, i≤b → level h (Z i)≤c)
    (outside : c < level h (Z t)) : ∃ j, b<j ∧ RecordAt h j := by
  obtain ⟨j,gt,prior⟩ := exists_least_nat (fun i => c < level h (Z i)) ⟨t,outside⟩
  exact ⟨j,Nat.lt_of_not_ge (fun e => (Int.not_lt.mpr (inside j e)) gt),
    fun i lt => Int.lt_of_le_of_lt (Int.le_of_not_gt (prior i lt)) gt⟩

/-- The two breakouts can be at any later times, in either order. -/
theorem box_limit {l r : Int} (tr : Translates rule blank a p v) (hp : 0<p)
    (inside : ∀ i, i≤b → l ≤ level h (Z i) ∧ level h (Z i) ≤ r)
    (minus : level h (Z t)<l) (plus : r<level h (Z u)) : b+1 < a+p := by
  obtain ⟨j,x,s⟩ := later_record (h:=h) (b:=b) (fun i hi => (inside i hi).2) plus
  obtain ⟨k,y,q⟩ := later_record (h:=h.opposite) (b:=b) (c:= -l) (t:=t)
    (fun i hi => by rw [opp_level]; have := (inside i hi).1;omega) (by rw [opp_level];omega)
  have := opposite_records tr hp s q
  omega

/-- These empirical premises refer to the 12B replay and the 100B survey. -/
def LateRecords : Prop :=
  RecordAt .south 11998813396 ∧ RecordAt .north 11998936818

def MeasuredBox : Prop :=
  (∀ i, i≤12000000000 → -11198 ≤ (Z i).1 ∧ (Z i).1 ≤ 11175) ∧
  (Z 99999737856).1 = -46586 ∧ (Z 100000000000).1 = 49430

theorem replay_only (obs : LateRecords) (tr : Translates rule blank a p v) (hp : 0<p) :
    11998813396 < a+p ∧ (a ≤ 10652305407 → 1346507990 ≤ p) := by
  have := opposite_records tr hp obs.1 obs.2
  omega

theorem joint_bound (obs : MeasuredBox) (tr : Translates rule blank a p v) (hp : 0<p) :
    12000000001 < a+p ∧ (a ≤ 10652305407 → 1347694596 ≤ p) := by
  have := box_limit (h:=.east) (l:= -11198) (r:=11175) (b:=12000000000)
    (t:=99999737856) (u:=100000000000) tr hp
    (by simpa only [level,view,Int.sub_zero] using obs.1)
    (by simp only [level,view,Int.sub_zero,obs.2.1];decide)
    (by simp only [level,view,Int.sub_zero,obs.2.2];decide)
  have := even_period tr
  omega

end TurmiteLean.Highways.Islands
