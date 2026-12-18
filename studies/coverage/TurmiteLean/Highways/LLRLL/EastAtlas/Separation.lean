import TurmiteLean.Highways.LLRLL.EastAtlas
import TurmiteLean.Highways.LLRLL.Variant

/-! Equal absolute tails must share both east first-hit positions and the time
between successive first hits, independently of the two discarded transients. -/
namespace TurmiteLean.Highways.LLRLL.EastAtlas
open SquareAtlas SquareCircuit GrowingStrips

structure EastSignature where
  evenGap : Int
  oddGap : Int
  delay : Nat
  deriving DecidableEq, Repr

def EastFirst (p : Nat → Cell) (h gap : Int) (t : Nat) : Prop :=
  p t=(h,h-gap) ∧ ∀ j<t, (p j).1<h

def HasEastSignature (p : Nat → Cell) (sig : EastSignature) : Prop :=
  ∀ n : Nat, ∃ e o : Nat, n≤e ∧ n≤o ∧ o=e+sig.delay+96*n ∧
    EastFirst p (32+2*n) sig.evenGap e ∧ EastFirst p (33+2*n) sig.oddGap o

private theorem synchronized {p q : Nat → Cell} {a b t u : Nat} {h g g' : Int}
    (same : ∀ k, p (a+k)=q (b+k)) (lo : a≤t) (hi : b≤u)
    (l : EastFirst p h g t) (r : EastFirst q h g' u) : t-a=u-b ∧ g=g' := by
  have left := same (t-a)
  have right := same (u-b)
  rw [show a+(t-a)=t by omega] at left
  rw [show b+(u-b)=u by omega] at right
  rcases Nat.lt_trichotomy (t-a) (u-b) with lt|eqn|gt
  · have bad := r.2 (b+(t-a)) (by omega)
    rw [←left,l.1] at bad; simp at bad
  · rw [show b+(t-a)=u by omega,l.1,r.1] at left
    exact ⟨eqn,by simpa using congrArg Prod.snd left⟩
  · have bad := l.2 (a+(u-b)) (by omega)
    rw [right,r.1] at bad; simp at bad

theorem signature_of_equal_tails {p q : Nat → Cell} {s r : EastSignature} {a b : Nat}
    (hp : HasEastSignature p s) (hq : HasEastSignature q r) (same : ∀ k, p (a+k)=q (b+k)) :
    s=r := by
  obtain ⟨e,o,he,ho,tick,pe,po⟩ := hp (a+b)
  obtain ⟨f,u,hf,hu,tick',qe,qo⟩ := hq (a+b)
  obtain ⟨even,eg⟩ := synchronized same (by omega : a≤e) (by omega : b≤f) pe qe
  obtain ⟨odd,og⟩ := synchronized same (by omega : a≤o) (by omega : b≤u) po qo
  have lag : s.delay=r.delay := by omega
  cases s; cases r; simp_all

def FirstCut.aligned (m : FirstCut) (n : Nat) := 16-m.halfLevel+n

private theorem normalized {c : Circuit} {w : Word} {m : FirstCut} {odd : Bool} (v : Certified c)
    (ag : Agrees c.opening w) (ck : m.check c .east odd=true) (le : m.halfLevel≤16)
    (ori : m.flip=false) (n : Nat) :
    n≤m.time c (m.aligned n) ∧
    EastFirst (fun t => (orbit w t).cell) (32+odd.toNat+2*n) m.gap (m.time c (m.aligned n)) := by
  have hit := first_hit v ag ck (m.aligned n)
  have level : m.level odd+2*(m.aligned n)=32+(odd.toNat:Int)+2*n := by
    simp only [FirstCut.level,FirstCut.aligned]; omega
  rw [level,ori] at hit
  have lo := north_ge v.toValid (m.aligned n)
  exact ⟨by unfold FirstCut.time; dsimp [FirstCut.aligned] at *; omega,hit⟩

private theorem measured {c : Circuit} {w : Word} {e o : FirstCut} {period : Nat}
    (v : Certified c) (ag : Agrees c.opening w) (ce : e.check c .east false=true)
    (co : o.check c .east true=true) (limits : e.halfLevel≤16 ∧ o.halfLevel≤16 ∧ e.flip=false ∧ o.flip=false)
    (timing : ∀ n, o.time c (o.aligned n)=e.time c (e.aligned n)+period+96*n) :
    HasEastSignature (fun t => (orbit w t).cell) ⟨e.gap,o.gap,period⟩ := by
  intro n
  obtain ⟨et,ep⟩ := normalized v ag ce limits.1 limits.2.2.1 n
  obtain ⟨ot,op⟩ := normalized v ag co limits.2.1 limits.2.2.2 n
  exact ⟨_,_,et,ot,timing n,ep,op⟩

def Model.delay : Model → Nat
  | .wLLRLLLLLLRRLR => 1510
  | .wLLRLLLLLLRL => 1558
  | .wLLRLLLLRRLRL => 1394
  | .wLLRLLLLLRRRLLLR => 1386
  | .wLLRLLLLLLRLLRRLR => 1534
  | .wLLRLLLLLRRRLLRL => 1334
  | .wLLRLLLLRRRRRLLLR => 1478
  | .wLLRLLLLLRRRLLLL => 1406
  | .wLLRLLLLLLRRRLLLL => 1338
  | .wLLRLLLLRLLLRRLRR => 1562
  | .wLLRLLLLRRLLRRRLR => 1442
  | .wLLRLLLLLLRLLRRLL => 1550
  | .wLLRLLLL => 1510

def Model.signature (m : Model) : EastSignature :=
  ⟨(m.mark .east false).gap,(m.mark .east true).gap,m.delay⟩

theorem east_signature (m : Member) : HasEastSignature (fun t => (orbit m.word t).cell) m.model.signature := by
  apply measured m.model.valid m.agreement (m.model.records .east false) (m.model.records .east true)
  · generalize m.model=k; cases k <;> decide +kernel
  · generalize m.model=k
    intro n
    cases k with
    | wLLRLLLLLLRRLR =>
      change 354+332*(14+n)+96*(14+n)*(14+n)+51+24*(14+n) = 354+332*(13+n)+96*(13+n)*(13+n)+241+120*(13+n)+1510+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLLLLRL =>
      change 602+548*(13+n)+96*(13+n)*(13+n)+367+120*(13+n) = 602+548*(13+n)+96*(13+n)*(13+n)+57+24*(13+n)+1558+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLLRRLRL =>
      change 642+452*(12+n)+96*(12+n)*(12+n)+323+120*(12+n) = 642+452*(12+n)+96*(12+n)*(12+n)+81+24*(12+n)+1394+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLLLRRRLLLR =>
      change 964+572*(12+n)+96*(12+n)*(12+n)+61+24*(12+n) = 964+572*(11+n)+96*(11+n)*(11+n)+423+120*(11+n)+1386+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLLLLRLLRRLR =>
      change 1022+524*(13+n)+96*(13+n)*(13+n)+83+24*(13+n) = 1022+524*(12+n)+96*(12+n)*(12+n)+345+120*(12+n)+1534+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLLLRRRLLRL =>
      change 1026+572*(11+n)+96*(11+n)*(11+n)+383+120*(11+n) = 1026+572*(11+n)+96*(11+n)*(11+n)+105+24*(11+n)+1334+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLLRRRRRLLLR =>
      change 1142+596*(12+n)+96*(12+n)*(12+n)+407+120*(12+n) = 1142+596*(12+n)+96*(12+n)*(12+n)+81+24*(12+n)+1478+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLLLRRRLLLL =>
      change 1244+620*(12+n)+96*(12+n)*(12+n)+81+24*(12+n) = 1244+620*(11+n)+96*(11+n)*(11+n)+471+120*(11+n)+1406+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLLLLRRRLLLL =>
      change 1506+580*(11+n)+96*(11+n)*(11+n)+75+24*(11+n) = 1506+580*(10+n)+96*(10+n)*(10+n)+397+120*(10+n)+1338+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLLRLLLRRLRR =>
      change 1760+716*(12+n)+96*(12+n)*(12+n)+501+120*(12+n) = 1760+716*(12+n)+96*(12+n)*(12+n)+91+24*(12+n)+1562+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLLRRLLRRRLR =>
      change 2124+740*(11+n)+96*(11+n)*(11+n)+121+24*(11+n) = 2124+740*(10+n)+96*(10+n)*(10+n)+499+120*(10+n)+1442+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLLLLRLLRRLL =>
      change 2134+644*(12+n)+96*(12+n)*(12+n)+435+120*(12+n) = 2134+644*(12+n)+96*(12+n)*(12+n)+37+24*(12+n)+1550+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega
    | wLLRLLLL =>
      change 2250+716*(12+n)+96*(12+n)*(12+n)+99+24*(12+n) = 2250+716*(11+n)+96*(11+n)*(11+n)+481+120*(11+n)+1510+96*n
      simp only [Nat.mul_add,Nat.add_mul] <;> omega

inductive Previous where | reference | variant deriving DecidableEq, Repr
def Previous.word : Previous → Word
  | .reference => LLRLL.rule
  | .variant => Variant.Member.base.word

def Previous.signature : Previous → EastSignature
  | .reference => ⟨5,5,1406⟩
  | .variant => ⟨7,5,1402⟩

private def refEven : FirstCut := ⟨6,5,14,499,120,false⟩
private def refOdd : FirstCut := ⟨5,5,3,85,24,false⟩
private def altEven : FirstCut := ⟨5,7,14,383,120,false⟩
private def altOdd : FirstCut := ⟨4,5,3,61,24,false⟩

theorem previous_signature (r : Previous) : HasEastSignature (fun t => (orbit r.word t).cell) r.signature := by
  cases r with
  | reference =>
    apply measured (e:=refEven) (o:=refOdd) LLRLL.certified (agrees_original LLRLL.rule 42)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro n
    change 2108+740*(11+n)+96*(11+n)*(11+n)+85+24*(11+n) = 2108+740*(10+n)+96*(10+n)*(10+n)+499+120*(10+n)+1406+96*n
    simp only [Nat.mul_add,Nat.add_mul] <;> omega
  | variant =>
    apply measured (e:=altEven) (o:=altOdd) Variant.LLRLLLLRRLLRL.certified (agrees_original Variant.Member.base.word 17)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    intro n
    change 888+548*(12+n)+96*(12+n)*(12+n)+61+24*(12+n) = 888+548*(11+n)+96*(11+n)*(11+n)+383+120*(11+n)+1402+96*n
    simp only [Nat.mul_add,Nat.add_mul] <;> omega
/-- All thirteen new circuits are separated from both previously certified
paths, including the cases that have exactly the same two east offsets. -/
theorem never_joins_previous (m : Member) (r : Previous) (a b : Nat) :
    ¬∀ k, (orbit m.word (a+k)).cell=(orbit r.word (b+k)).cell := by
  intro same
  have ne (k : Model) : k.signature≠r.signature := by cases k <;> cases r <;> decide +kernel
  exact ne m.model (signature_of_equal_tails (east_signature m) (previous_signature r) same)

end TurmiteLean.Highways.LLRLL.EastAtlas
