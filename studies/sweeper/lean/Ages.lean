import Live
namespace Sweeper.Memory

theorem sameWindow {i j a b : Nat} (_l : T i ≤ a) (u : a < T (i+1))
    (_l' : T j ≤ b) (u' : b < T (j+1)) (h : a ≤ b) : i ≤ j := by
  by_cases k : j+1 ≤ i
  · have := mono k; omega
  omega

theorem remote {i t : Nat} (l : T i ≤ t) :
    (runP (I+t) prepared).x ≤ -321 - 3*(i:Int) + 47 := by
  obtain ⟨j,s,h⟩ := bracket t
  have j1 : i ≤ j := by
    by_cases k : j+1 ≤ i
    · have := mono k;omega
    omega
  rw [ideal_tail]; unfold A
  have q := (span ideal.2 s h).2
  omega

theorem noCarry (s : PSt) (start t d past : Nat)
    (h : Link s (start+t) d past)
    (z : (runP start s).p (runP (start+t+d) s).x (runP (start+t+d) s).y = 0) :
    past ≤ t := by
  have h1 : Due (runP start s) t d := by
    simpa only [Due,colour,atSite,Nat.add_assoc,runP_add start] using h.1
  rw [Nat.add_assoc,runP_add start (t+d)] at z
  obtain ⟨a,lt,eq⟩ := (due_write _ h1 z).2
  by_cases m : t < past
  · apply False.elim
    apply h.2.2.2.2 (t-a) (by omega) (by omega)
    rw [show start+t-(t-a)=start+a by omega,Nat.add_assoc]
    simpa only [atSite,runP_add start] using eq
  omega

theorem within (e : Entry) (t d past : Nat)
    (h : past ≤ t) : Link real (E+t) d past ↔ Link prepared (I+t) d past := by
  have a : ∀ u, u ≤ t →
      (atSite real (E+t-u) = atSite real (E+t+d) ↔
       atSite prepared (I+t-u) = atSite prepared (I+t+d)) := by
    intro u le
    rw [show E+t-u=E+(t-u) by omega,show I+t-u=I+(t-u) by omega,
      Nat.add_assoc,Nat.add_assoc]
    exact matchSite e _ _
  constructor
  · rintro ⟨u,v,_,r,b⟩
    exact ⟨(matchDue e _ _).mp u,v,by omega,(a past h).mp r,
      fun j l k eq => b j l k ((a j (by omega)).mpr eq)⟩
  · rintro ⟨u,v,_,r,b⟩
    exact ⟨(matchDue e _ _).mpr u,v,by omega,(a past h).mpr r,
      fun j l k eq => b j l k ((a j (by omega)).mp eq)⟩

theorem burnIn : T 17 = 63610 := by decide +kernel

theorem carryCut (e : Entry) (t d past : Nat) (westmost : (runP (I+(t+d)) prepared).x < -324) :
    Link real (E+t) d past ↔ Link prepared (I+t) d past := by
  by_cases h : past ≤ t
  · exact within e t d past h
  constructor
  · intro b
    apply False.elim
    apply h
    apply noCarry _ _ _ _ _ b
    rw [Nat.add_assoc,real_run E,(blank e).1]
    have r := (aligned e (t+d)).x
    have h' : (runP (E+(t+d)) real).x < -1870-3 := by omega
    simp only [B,window,start2]
    exact (blank e).2.2.1 (runP (E+(t+d)) real).x (runP (E+(t+d)) real).y h'
  · intro a
    apply False.elim
    apply h
    apply noCarry _ _ _ _ _ a
    rw [Nat.add_assoc,ideal.1]
    simp only [A,window,start2]
    exact ideal.2.2.1 (runP (I+(t+d)) prepared).x (runP (I+(t+d)) prepared).y westmost

theorem matchLink (e : Entry) (t d past : Nat) (h : 63610 ≤ t+d) :
    Link real (E+t) d past ↔ Link prepared (I+t) d past := by
  apply carryCut e
  have z := remote (i:=17) (t:=t+d) (by rw [burnIn];exact h)
  omega

theorem gapWindow {i j a b : Nat} (l : T i ≤ a) (u : a < T (i+1))
    (l' : T j ≤ b) (u' : b < T (j+1))
    (same : atSite prepared (I+a) = atSite prepared (I+b)) : j ≤ i + 16 := by
  have x := congrArg Prod.fst same
  change (runP (I+a) prepared).x=(runP (I+b) prepared).x at x
  rw [ideal_tail,ideal_tail] at x; unfold A at x
  have r := (span ideal.2 l u).1
  have r' := (span ideal.2 l' u').2
  omega

end Sweeper.Memory
#print axioms Sweeper.Memory.matchLink
#print axioms Sweeper.Memory.gapWindow
