import TurmiteLean.Highways.GrowingStrips.VisitBound
import TurmiteLean.Highways.GrowingStrips.OppositeFrontiers

/-! Finite chronological itineraries and their projection onto individual cells. -/
namespace TurmiteLean.Highways.SquareCircuit
open PrefixCertificate

structure Pose where
  cell : Cell
  dir : Side
  deriving DecidableEq, Repr

def advance (w : Word) (p : Pose) (old : Nat) : Pose :=
  let h := Parity.turn (w.turns[old]?.getD .left) p.dir
  ⟨neighbour p.cell h,h⟩

structure Key where
  stage : Int
  group : Nat
  copy : Int
  tick : Nat
  deriving DecidableEq, Repr

def Before (a b : Key) : Prop :=
  a.stage<b.stage ∨ a.stage=b.stage ∧
    (a.group<b.group ∨ a.group=b.group ∧ (a.copy<b.copy ∨ a.copy=b.copy ∧ a.tick<b.tick))

instance (a b : Key) : Decidable (Before a b) := inferInstanceAs (Decidable (_ ∨ _))

structure Mark where
  key : Key
  old : Nat
  deriving DecidableEq, Repr

structure Event where
  pose : Pose
  mark : Mark
  deriving DecidableEq, Repr

def readsAt (xs : List Event) (z : Cell) : List Nat :=
  (xs.filter (fun e => e.pose.cell==z)).map (fun e => e.mark.old)

/-- A chain checks motion on each individual physical tick. -/
inductive Chain (w : Word) : Pose → List Event → Pose → Prop
  | nil (p) : Chain w p [] p
  | cons (e : Event) {xs q} : Chain w (advance w e.pose e.mark.old) xs q → Chain w e.pose (e::xs) q

theorem Chain.append {w a b c xs ys} (h : Chain w a xs b) (j : Chain w b ys c) :
    Chain w a (xs++ys) c := by
  induction h with
  | nil => exact j
  | cons e _ ih => exact .cons e (ih j)

/-- Reads sorted strictly by time and closed under predecessor form an initial interval. -/
private theorem consecutive (rs : List Nat) (lo : Nat) (ordered : rs.Pairwise (· < ·))
    (lower : ∀ r ∈ rs, lo≤r)
    (prior : ∀ r ∈ rs, lo<r → ∃ b∈rs, b+1=r) :
    rs=List.range' lo rs.length := by
  induction rs generalizing lo with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
    have first : a=lo := by
      have ge := lower a (by simp)
      by_cases eq : a=lo
      · exact eq
      · obtain ⟨b,hb,eqb⟩ := prior a (by simp) (by omega)
        rcases List.mem_cons.mp hb with h|h
        · omega
        · have := head b h; omega
    subst a
    have next := ih (lo+1) tail (by intro r hr; have := head r hr; omega) (by
      intro r hr lt
      obtain ⟨b,hb,eqb⟩ := prior r (by simp [hr]) (by omega)
      rcases List.mem_cons.mp hb with h|h
      · omega
      · exact ⟨b,h,eqb⟩)
    simpa only [List.length_cons,List.range'_succ,List.cons.injEq,true_and,Nat.one_mul] using
      congrArg (List.cons lo) next

structure Good (ms : List Mark) (cap : Nat := 15) : Prop where
  bound : ∀ m∈ms, m.old<cap
  ordered : ∀ a∈ms, ∀ b∈ms, Before a.key b.key → a.old<b.old
  prior : ∀ b∈ms, 0<b.old → ∃ a∈ms, a.old+1=b.old ∧ Before a.key b.key

/-- Local ledgers certify all reads of a finite prefix of complete stages. -/
theorem reads_correct {cap : Nat} (xs : List Event) (limit : Int) (book : Cell → List Mark)
    (good : ∀ z, Good (book z) cap)
    (ordered : xs.Pairwise (fun a b => Before a.mark.key b.mark.key))
    (sound : ∀ e∈xs, e.mark∈book e.pose.cell ∧ e.mark.key.stage<limit)
    (complete : ∀ z m, m∈book z → m.key.stage<limit → ∃ e∈xs, e.pose.cell=z ∧ e.mark=m)
    (z : Cell) : readsAt xs z=List.range' 0 (readsAt xs z).length ∧ (readsAt xs z).length≤cap := by
  let sub := xs.filter (fun e => e.pose.cell==z)
  have member {e : Event} (h : e∈sub) : e∈xs ∧ e.pose.cell=z := by simpa [sub] using h
  have project {e : Event} (h : e∈sub) : e.mark∈book z := by
    obtain ⟨hm,he⟩ := member h
    exact he ▸ (sound e hm).1
  have order := ordered.filter (fun e => e.pose.cell==z)
  have increasing : (readsAt xs z).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    exact order.imp_of_mem (by intro a b ha hb lt; exact (good z).ordered _ (project ha) _ (project hb) lt)
  have pred : ∀ r∈readsAt xs z, 0<r → ∃ b∈readsAt xs z, b+1=r := by
    intro r hr pos
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    obtain ⟨m,hm,eq,lt⟩ := (good z).prior _ (project he) pos
    have hi := (sound e (member he).1).2
    unfold Before at lt
    obtain ⟨a,ha,atZ,ha'⟩ := complete z m hm (by omega)
    refine ⟨m.old,List.mem_map.mpr ⟨a,?_,by rw [ha']⟩,eq⟩
    simp [ha,atZ]
  have eq := consecutive _ 0 increasing (by simp) pred
  refine ⟨eq,?_⟩
  by_cases le : (readsAt xs z).length≤cap
  · exact le
  · have h : cap∈readsAt xs z := by
      apply eq.symm ▸ (show cap∈List.range' 0 (readsAt xs z).length from by simp [List.mem_range']; omega)
    obtain ⟨e,he,ev⟩ := List.mem_map.mp h
    have := (good z).bound _ (project he); omega

/-- Replay chronological annotations against the actual unwrapped visit history. -/
theorem play {cap : Nat} {p : Word} {xs : List Event} {start finish : Pose} (chain : Chain p start xs finish)
    (t : Nat) (pose : (⟨(sample p t).cell,(sample p t).heading⟩ : Pose)=start)
    (counts : ∀ z, readsAt xs z=List.range' ((sample p t).count z) (readsAt xs z).length)
    (bound : ∀ e∈xs, e.mark.old<cap) (already : (sample p t).peak≤cap) :
    (⟨(sample p (t+xs.length)).cell,(sample p (t+xs.length)).heading⟩ : Pose)=finish ∧
    (sample p (t+xs.length)).peak≤cap := by
  induction chain generalizing t with
  | nil => simpa using And.intro pose already
  | @cons e xs q tail ih =>
    have here := congrArg Pose.cell pose
    have hd := counts e.pose.cell
    simp [readsAt,List.range'_succ] at hd
    have read : (sample p t).read=e.mark.old := by
      change (sample p t).count (sample p t).cell=_
      rw [show (sample p t).cell=e.pose.cell from here]
      exact hd.1.symm
    have stepPose : (⟨(sample p (t+1)).cell,(sample p (t+1)).heading⟩ : Pose)=advance p e.pose e.mark.old := by
      have dir := congrArg Pose.dir pose
      simp only [sample,Model.next,advance,read,show (sample p t).cell=e.pose.cell from here,
        show (sample p t).heading=e.pose.dir from dir]
    have next (z : Cell) : readsAt xs z=List.range' ((sample p (t+1)).count z) (readsAt xs z).length := by
      by_cases h : z=e.pose.cell
      · subst z
        simpa [readsAt,sample,Model.next,Model.count,show (sample p t).cell=e.pose.cell from here] using hd.2
      · have old := counts z
        simpa [readsAt,sample,Model.next,Model.count,show (sample p t).cell=e.pose.cell from here,Ne.symm h,h] using old
    have small := bound e (by simp)
    have result := ih (t+1) stepPose next (by intro a ha; exact bound a (List.mem_cons_of_mem _ ha))
      (by change max _ ((sample p t).read+1)≤cap; omega)
    simpa only [List.length_cons,show t+(xs.length+1)=t+1+xs.length by omega] using result

end TurmiteLean.Highways.SquareCircuit
