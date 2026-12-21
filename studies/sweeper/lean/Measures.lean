import Seed
namespace Sweeper.Memory

theorem closest {P : Nat → Prop} {t : Nat} (h : ∃ a, a < t ∧ P a) :
    ∃ a, a < t ∧ P a ∧ ∀ j, a < j → j < t → ¬ P j := by
  induction t with
  | zero => obtain ⟨_,q,_⟩ := h;omega
  | succ t ih =>
    by_cases u : P t
    · exact ⟨t,by omega,u,fun j l r => by omega⟩
    have k : ∃ a, a < t ∧ P a := by
      obtain ⟨a,l,v⟩ := h
      have ne : a ≠ t := by intro b;subst a;exact u v
      exact ⟨a,by omega,v⟩
    obtain ⟨a,l,v,b⟩ := ih k
    refine ⟨a,by omega,v,?_⟩
    intro j s w
    by_cases e : j=t
    · exact e ▸ u
    · exact b j s (by omega)

theorem isLive {s : PSt} {t d : Nat} :
    Live s t d ↔ ∃ p, Link s t d p := by
  constructor
  · intro l
    obtain ⟨a,h,v,b⟩ := closest l.2
    refine ⟨t-a,l.1,by omega,by omega,?_,fun j u w => b (t-j) (by omega) (by omega)⟩
    rwa [show t-(t-a)=a by omega]
  · rintro ⟨p,due,h,k,r,_⟩
    exact ⟨due,t-p,by omega,r⟩

theorem envelope {n t d p : Nat} (l : S n ≤ t) (u : t < S (n+1))
    (g : Link prepared t d p) :
    S (n-16) ≤ t-p ∧ t+d < S (n+17) := by
  obtain ⟨i,a,b⟩ := seedBracket (t-p)
  obtain ⟨j,c,f⟩ := seedBracket (t+d)
  have x := congrArg Prod.fst g.2.2.2.1
  change (runP (t-p) prepared).x = (runP (t+d) prepared).x at x
  have lo := (seedSpan a b).1
  have hi := (seedSpan c f).2
  have ij : j ≤ i+16 := by omega
  have it : i ≤ n := by
    by_cases k : n+1 ≤ i
    · have := seedMono k;omega
    omega
  have jt : n ≤ j := by
    by_cases k : j+1 ≤ n
    · have := seedMono k;omega
    omega
  exact ⟨Nat.le_trans (seedMono (by omega)) a,Nat.lt_of_lt_of_le f (seedMono (by omega))⟩

theorem noCensor (e : Entry) (p : Prefix) {n t d b : Nat}
    (l : S n ≤ t) (u : t < S (n+1)) (h : 1864 ≤ t)
    (g : Link real (D+t) d b) : D+S (n-16) ≤ D+t-b ∧ D+t+d < D+S (n+17) := by
  have k := ((transfer e p t d b h).2.1).mp g
  have m := k.2.2.1
  obtain ⟨a,r⟩ := envelope l u k
  omega

/- Each item is the time until a first subsequent read, the age since the
last departure, and the current distance to the cell. No enumeration limits
are built into this definition. -/
def Record (s : PSt) (t d b r : Nat) : Prop := Link s t d b ∧ dist s t d = r

def Peak (P : Nat → Prop) (m : Nat) := P m ∧ ∀ j, P j → j ≤ m
def MaxRadius (s : PSt) (t : Nat) :=
  Peak (fun r => ∃ d b, Record s t d b r)
def MaxGap (s : PSt) (t : Nat) :=
  Peak (fun g => ∃ d b, Link s t d b ∧ d+b = g)

open Classical in
noncomputable def liveList (s : PSt) (t limit : Nat) : List Nat :=
  (List.range limit).filter fun d => decide (Live s t d)
def Count (s : PSt) (t m : Nat) : Prop :=
    ∃ ds : List Nat, ds.Nodup ∧ ds.length = m ∧ ∀ d, d ∈ ds ↔ Live s t d

theorem complete {n t : Nat} (l : S n ≤ t) (u : t < S (n+1)) :
    Count prepared t (liveList prepared t (S (n+17)-t)).length := by
  refine ⟨liveList prepared t (S (n+17)-t),List.nodup_range.sublist List.filter_sublist,rfl,?_⟩
  intro d
  simp only [liveList,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨fun z => z.2,fun v => ⟨?_,v⟩⟩
  obtain ⟨b,g⟩ := isLive.mp v
  have := (envelope l u g).2
  omega

theorem sameMeasures (e : Entry) (p : Prefix) (t : Nat) (h : 1864 ≤ t) :
    Count real (D+t) = Count prepared t ∧
    MaxRadius real (D+t) = MaxRadius prepared t ∧
    MaxGap real (D+t) = MaxGap prepared t := by
  have live (d : Nat) := (transfer e p t d 1 h).1
  have links (d b : Nat) := (transfer e p t d b h).2.1
  have radii (d : Nat) := (transfer e p t d 1 h).2.2
  refine ⟨?_,?_,?_⟩ <;> funext m <;> apply propext <;>
    simp only [Count,MaxRadius,MaxGap,Peak,Record,live,links,radii]

end Sweeper.Memory
#print axioms Sweeper.Memory.complete
#print axioms Sweeper.Memory.noCensor
#print axioms Sweeper.Memory.sameMeasures
