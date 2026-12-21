import Infinity
import Exact
namespace Sweeper.Memory.Back
open Shape Band

def chosen (w : List Slot) (n l r : Nat) :=
    ∃ s ∈ w, ∃ k, allowed s n k ∧ count s n k=l ∧ radius s n k=r

theorem atTop {w : List Slot} (n l r : Nat) (h : ∀ s ∈ w, s.zone=top) :
    chosen w n l r ↔ fits w n 0 l r := by
  constructor
  · rintro ⟨s,m,k,g,v⟩
    simp only [allowed,h _ m] at g;subst k;exact ⟨s,m,v⟩
  · rintro ⟨s,m,v⟩;exact ⟨s,m,0,by simp [allowed,h _ m],v⟩

theorem atBottom {w : List Slot} (n l r : Nat) (h : ∀ s ∈ w, s.zone=bottom) :
    chosen w n l r ↔ fits w n n l r := by
  constructor
  · rintro ⟨s,m,k,g,v⟩
    simp only [allowed,h _ m] at g;subst k;exact ⟨s,m,v⟩
  · rintro ⟨s,m,v⟩;exact ⟨s,m,n,by simp [allowed,h _ m],v⟩

theorem inMiddle {w : List Slot} {n} (hn : 60≤n) (l r : Nat) (h : ∀ s ∈ w, s.zone=mid) :
    chosen w n l r ↔ through w n (n-18) l r := by
  constructor
  · rintro ⟨s,m,k,g,v⟩
    simp only [allowed,h _ m] at g
    exact ⟨k,by omega,by omega,s,m,v⟩
  · rintro ⟨k,i,j,s,m,v⟩;exact ⟨s,m,k,by simp only [allowed,h _ m];omega,v⟩

theorem selection {q n : Nat} (hn : 60≤n) (hq : q<3) (l r : Nat) :
    profile q n l r ↔ ∃ w∈fresh q, chosen w n l r := by
  simp only [profile,union,fresh,List.mem_cons,List.not_mem_nil,or_false,
    ←atTop n l r (zoneA q hq),←atTop n l r (zoneC q hq),←atBottom n l r (zoneB q hq),
    ←inMiddle hn l r (zoneD q hq),←inMiddle hn l r (zoneU q hq)]
  constructor
  · rintro (a|a|a|a|a)
    · exact ⟨_,.inl rfl,a⟩
    · exact ⟨_,.inr (.inl rfl),a⟩
    · exact ⟨_,.inr (.inr (.inl rfl)),a⟩
    · exact ⟨_,.inr (.inr (.inr (.inl rfl))),a⟩
    · exact ⟨_,.inr (.inr (.inr (.inr rfl))),a⟩
  · rintro ⟨w,(rfl|rfl|rfl|rfl|rfl),v⟩
    · exact .inl v
    · exact .inr (.inl v)
    · exact .inr (.inr (.inl v))
    · exact .inr (.inr (.inr (.inl v)))
    · exact .inr (.inr (.inr (.inr v)))

theorem reduction {n : Nat} (hn : 60≤n) :
    Represents (fresh (n%3)) n (inCycle prepared 0 n) := by
  intro l r
  rw [modelPhysical hn,selection hn (by omega)]
  constructor
  · rintro ⟨w,m,s,h,k,v⟩
    exact ⟨s,k,⟨w,m,h⟩,v⟩
  · rintro ⟨s,k,⟨w,m,h⟩,v⟩
    exact ⟨w,m,s,h,k,v⟩

theorem preparedExtrema {n : Nat} (hn : 60≤n) :
    Extrema (inCycle prepared 0 n) n (constants (n%3)) :=
  limits (certified _ (by omega)) hn (reduction hn)

theorem byEntry (e : Entry) {t} (h : I+63610≤t) :
    Count real (D+t) = Count prepared t ∧ MaxRadius real (D+t)=MaxRadius prepared t := by
  let k:=t-I
  have u : t=I+k := by unfold k;omega
  rw [u,←Nat.add_assoc,show D+I=E by rfl]
  have a (d : Nat):=matchLive e k d
  have b (d p : Nat):=matchLink e k d p (by omega)
  have c (d : Nat):=matchDistance e k d
  constructor <;> funext v <;> apply propext
  · simp only [Count,a]
  · simp only [MaxRadius,Peak,Record,b,c]

theorem byEquality {n : Nat} (hn : 60≤n)
    (same : ∀ t, S n≤t → Count real (D+t)=Count prepared t ∧
      MaxRadius real (D+t)=MaxRadius prepared t) :
    Extrema (inCycle real D n) n (constants (n%3)) := by
  have h : inCycle real D n=inCycle prepared 0 n := by
    funext l r;apply propext
    simp only [inCycle,Nat.zero_add]
    constructor
    · rintro ⟨t,a,b,c,d⟩
      exact ⟨t,a,b,by rw [←(same t a).1];exact c,by rw [←(same t a).2];exact d⟩
    · rintro ⟨t,a,b,c,d⟩
      exact ⟨t,a,b,by rw [(same t a).1];exact c,by rw [(same t a).2];exact d⟩
  rw [h]
  exact preparedExtrema hn

theorem blankExtrema (e : Entry) {n : Nat} (hn : 124≤n) :
    Extrema (inCycle real D n) n (constants (n%3)) := by
  apply byEquality (by omega)
  intro t s
  have i:=seedMono hn
  rw [Affine.Census.clock124] at i
  exact byEntry e (by omega)

theorem blankExtremaWithPrefix (e : Entry) (p : Prefix) {n : Nat} (hn : 60≤n) :
    Extrema (inCycle real D n) n (constants (n%3)) := by
  apply byEquality hn
  intro t s
  have h:=sameMeasures e p t (by have := lowerClock n;omega)
  exact ⟨h.1,h.2.1⟩
end Sweeper.Memory.Back
#print axioms Sweeper.Memory.Back.preparedExtrema
#print axioms Sweeper.Memory.Back.blankExtrema
#print axioms Sweeper.Memory.Back.blankExtremaWithPrefix
