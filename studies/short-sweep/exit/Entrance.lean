import Early

/-!
# Two exceptional departures before the first complete event

These cells have x = 1705. Every point in the forward read mask has
x ≥ 1706. Neither exceptional write can alter a later event.
-/
namespace TurmiteLean.Highways.Reserve.Early

structure Gate (s : State) : Prop where
  site : s.cell=(1705,-13734)
  heading : s.heading=.east
  old0 : s.symbols (1705,-13734)=7
  old1 : s.symbols (1705,-13735)=3
  colours : ∀ z,field.Scope z → s.symbols z=model.head.symbols z

theorem rightward (z : Cell) (hz : field.Scope z) : 1706≤z.1 := by
  obtain ⟨x,k,hx,rfl⟩:=hz
  have low : 1706≤x.1:=hx.1.1
  unfold shift
  dsimp
  omega

def projected : State := ⟨(1705,-13734),.east,fun z =>
  if z=(1705,-13734) then 7 else if z=(1705,-13735) then 3 else model.head.symbols z⟩

theorem launch_gate : Gate projected := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro z hz
  have low:=rightward _ hz
  have a : z≠(1705,-13734) := by intro e;rw [e] at low;contradiction
  have b : z≠(1705,-13735) := by intro e;rw [e] at low;contradiction
  simp [projected,a,b]

theorem finite_seed (z : Cell) (h : projected.symbols z≠0) :
    1705≤z.1 ∧ z.1≤1728 ∧ -13747≤z.2 ∧ z.2≤ -13727 := by
  by_cases a : z=(1705,-13734)
  · subst z;decide
  by_cases b : z=(1705,-13735)
  · subst z;decide
  have inside : field.frame.Inside z := by
    apply Classical.byContradiction
    intro off
    exact h (by simp [projected,a,b,model,Zone.expand,Zone.raw,off])
  simp only [Panel.Inside,field] at inside
  omega

variable {s : State} {T : Nat}

theorem Gate.first_read (h : Gate s) : s.observe=⟨(1705,-13734),.east,7⟩ := by
  simp [State.observe,State.read,h.site,h.heading,h.old0]

theorem Gate.second_read (h : Gate s) :
    (step word s).observe=⟨(1705,-13735),.south,3⟩ := by
  have loc : (step word s).cell=(1705,-13735) := by
    simp only [step,State.read,h.site,h.heading,h.old0]
    rfl
  have dir : (step word s).heading=.south := by
    simp only [step,State.read,h.site,h.heading,h.old0]
    rfl
  have read : (step word s).symbols (1705,-13735)=3 := by
    simp only [step,h.site]
    rw [ite_eq_right (by decide),h.old1]
  simp only [State.observe,State.read,loc,dir,read]

theorem Gate.arrival (h : Gate s) :
    Agree field.Scope model (step word (step word s)) := by
  have one := h.second_read
  have loc : (step word s).cell=(1705,-13735) := congrArg Reading.cell one
  have face : (step word s).heading=.south := congrArg Reading.heading one
  have old : (step word s).read=3 := congrArg Reading.symbol one
  refine ⟨?_,?_,?_⟩
  · change neighbour (step word s).cell
      (Parity.turn (word.turns[(step word s).read]?.getD .left) (step word s).heading)=_
    rw [loc,old,face]
    rfl
  · change Parity.turn (word.turns[(step word s).read]?.getD .left) (step word s).heading=_
    rw [old,face]
    rfl
  · intro z hz
    have low:=rightward z hz
    have a : z≠s.cell := by rw [h.site];intro e;rw [e] at low;contradiction
    have b : z≠(step word s).cell := by rw [loc];intro e;rw [e] at low;contradiction
    change (if z=(step word s).cell then _ else (step word s).symbols z)=_
    rw [ite_eq_right b]
    simp only [step,ite_eq_right a,h.colours _ hz]

theorem prepared : Highway (fun t => (execute (step word (step word projected)) t).observe) :=
  lap.continuation launch_gate.arrival

theorem arrival (hit : Gate (orbit word T)) :
    Agree field.Scope model (orbit word (T+2)) := hit.arrival

theorem highway (hit : Gate (orbit word T)) :
    Highway (fun i => (orbit word (T+2+i)).observe) :=
  lap.conditional (arrival hit)

structure OldMask (T : Nat) : Prop where
  prior0 : (run launch T).prior (1705,-13734)=true
  prior1 : (run launch T).prior (1705,-13735)=true
  flags : ∀ z,field.Scope z → (run launch T).prior z=model.prior z

theorem history_start (hit : Gate (orbit word T)) (hist : OldMask T) :
    Aligned field.Scope model (run launch (T+2)) 0 := by
  obtain ⟨loc,dir,hue⟩:=arrival hit
  refine ⟨by rw [blank_project,shift_zero,loc],by rw [blank_project,dir],?_,?_⟩
  · intro z hz
    rw [blank_project,shift_zero,hue _ hz]
  · intro z hz
    have low:=rightward z hz
    have a : z≠(1705,-13734) := by intro e;rw [e] at low;contradiction
    have b : z≠(1705,-13735) := by intro e;rw [e] at low;contradiction
    have next : (orbit word (T+1)).cell=(1705,-13735) := congrArg Reading.cell hit.second_read
    rw [shift_zero,run_next launch (T+1)]
    change (if z=(run launch (T+1)).head.cell then true else (run launch (T+1)).prior z)=_
    rw [blank_project,next,ite_eq_right b,run_next]
    simp only [act,blank_project,hit.site,ite_eq_right a,hist.flags _ hz]

theorem history_total (hit : Gate (orbit word T)) (hist : OldMask T) :
    fresh launch (T+2)=fresh launch T := by
  have a : charge (run launch T)=0 := by
    simp only [charge,blank_project,hit.site,hist.prior0,ite_true]
  have b : charge (run launch (T+1))=0 := by
    have next : (orbit word (T+1)).cell=(1705,-13735) := congrArg Reading.cell hit.second_read
    unfold charge
    rw [blank_project,next,run_next]
    simp only [act,blank_project,hit.site,hist.prior1]
    simp
  rw [fresh_next launch (T+1),fresh_next,a,b]
  omega

end TurmiteLean.Highways.Reserve.Early
#print axioms TurmiteLean.Highways.Reserve.Early.prepared
#print axioms TurmiteLean.Highways.Reserve.Early.highway
#print axioms TurmiteLean.Highways.Reserve.Early.history_start
