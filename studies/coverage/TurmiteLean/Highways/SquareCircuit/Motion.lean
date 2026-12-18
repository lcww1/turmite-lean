import TurmiteLean.Highways.SquareCircuit.Itinerary

/-! From a translated finite block to an arbitrary number of consecutive copies. -/
namespace TurmiteLean.Highways.SquareCircuit

def blockOK (p : Word) : Pose → List Atom → Pose → Bool
  | q, [], stop => decide (q=stop)
  | q, a::xs, stop => decide (q=a.pose) && blockOK p (advance p a.pose a.old) xs stop

def copyPose (g : Group) (l k : Nat) (p : Pose) : Pose :=
  let (u,v) := g.mode.params l k
  moved p (g.mode.delta u v)

private theorem advance_moved (w : Word) (p : Pose) (d : Cell) (r : Nat) :
    advance w (moved p d) r=moved (advance w p r) d := by
  simp only [advance,moved]
  cases Parity.turn (w.turns[r]?.getD .left) p.dir <;>
    simp [neighbour] <;> omega

private theorem block_chain {w : Word} {g : Group} (l k : Nat) (xs : List Atom) (a b : Pose)
    (ok : blockOK w a xs b=true) :
    Chain w (copyPose g l k a) (xs.map (fun atom => (g.lane atom).event l k)) (copyPose g l k b) := by
  induction xs generalizing a with
  | nil => simp [blockOK] at ok; subst b; exact .nil _
  | cons x xs ih =>
    simp only [blockOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,next⟩ := ok
    apply Chain.cons ((g.lane x).event l k)
    simpa [copyPose,Lane.event,Group.lane,Lane.mark,advance_moved] using ih _ next

theorem run_chain {w : Word} (g : Group) (l : Nat) {s e A B : Pose}
    (ok : blockOK w s g.atoms e=true)
    (first : 0<g.mode.copies l → copyPose g l 0 s=A)
    (last : ∀ k, k+1=g.mode.copies l → copyPose g l k e=B)
    (join : ∀ k, k+1<g.mode.copies l → copyPose g l k e=copyPose g l (k+1) s)
    (empty : g.mode.copies l=0 → A=B) : Chain w A (groupRun g l) B := by
  let N := g.mode.copies l
  let atCopy := fun k => if k<N then copyPose g l k s else B
  have start : atCopy 0=A := by
    by_cases h : 0<N
    · simpa [atCopy,h] using first h
    · simpa [atCopy,h] using (empty (by change N=0; omega)).symm
  have partialRun (n : Nat) (hn : n≤N) :
      Chain w (atCopy 0) ((List.range n).flatMap (visit g l)) (atCopy n) := by
    induction n with
    | zero => exact .nil _
    | succ n ih =>
      have h : n<N := by omega
      have unit := block_chain (g:=g) l n g.atoms s e ok
      have tail : copyPose g l n e=atCopy (n+1) := by
        by_cases h' : n+1<N
        · simpa [atCopy,h'] using join n h'
        · simpa [atCopy,h'] using last n (by change n+1=N; omega)
      rw [tail] at unit
      rw [List.range_succ,List.flatMap_append]
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        (ih (by omega)).append (show Chain w (atCopy n) (visit g l n) (atCopy (n+1)) from
          by simpa only [atCopy,h,ite_true,visit] using unit)
  simpa only [start,atCopy,Nat.lt_irrefl,ite_false,groupRun,N] using partialRun N (by omega)

theorem run_length (g : Group) (l : Nat) : (groupRun g l).length=g.mode.copies l*g.atoms.length := by
  have h (n : Nat) : ((List.range n).flatMap (visit g l)).length=n*g.atoms.length := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,visit,Nat.succ_mul]
  exact h _

theorem itinerary_succ (p : Plan) (n : Nat) :
    itinerary p (n+1)=itinerary p n++layer p n := by simp [itinerary,List.range_succ]

end TurmiteLean.Highways.SquareCircuit
