import Letters
namespace Sweeper.Memory
set_option maxRecDepth 100000
attribute [local irreducible] logN

theorem riseApp (a : Int) (u v : List Event) :
    rise a (u ++ v) = rise a u ++ rise a v := by simp [rise]

theorem riseD (a y : Int) (w : List Event) (n : Nat) :
    rise a (descent w y n) = descent w (a+y) n := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [descent,descent,riseApp,riseAdd,ih,Int.add_assoc]

theorem riseU (a y : Int) (w : List Event) (n : Nat) :
    rise a (ascent w y n) = ascent w (a+y) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ascent,ascent,riseApp,riseAdd,ih,Int.add_assoc]

def offset : Nat → Int
  | 0 => 43
  | 1 => 44
  | _ => 43

def schedule (q n : Nat) := opening q ++ descent dropTile 0 n ++
    rise (2*n) (bottomWord q) ++ ascent riseTile 0 n ++ closing q

theorem schedule0 (n : Nat) : logN (clockQ 0 n) (initial0 n) = rise 43 (schedule 0 n) := by
  have hc := cycleWord (List.replicate 14 Sweeper.blank ++ top0) (bottom0 ++ List.replicate 14 Sweeper.blank) U0 D30 E50 bulk0 A0 Ap0 rp0 rpp0 20 19 387 355 rfl s1_cert0 descent_certB0 s3_cert0 return_certB0 s5_cert0 n
  have ul : (U0.length : Int) = 43 := by rfl
  rw [ul,show (43:Int)-1=42 by decide,patch_start0,patch_down0,patch_bottom0,patch_up0,patch_finish0] at hc
  rw [clockQ,← clock0 n]
  simpa only [initial0, List.append_assoc,schedule,opening,closing,bottomWord,
    riseApp,riseD,riseU,riseAdd,Int.add_zero] using hc

theorem schedule1 (n : Nat) : logN (clockQ 1 n) (initial1 n) = rise 44 (schedule 1 n) := by
  have hc := cycleWord (List.replicate 14 Sweeper.blank ++ top1) (bottom1 ++ List.replicate 14 Sweeper.blank) U1 D31 E51 bulk1 A1 Ap1 rp1 rpp1 21 20 383 483 rfl s1_cert1 descent_certB1 s3_cert1 return_certB1 s5_cert1 n
  have ul : (U1.length : Int) = 44 := by rfl
  rw [ul,show (44:Int)-1=43 by decide,patch_start1,patch_down1,patch_bottom1,patch_up1,patch_finish1] at hc
  rw [clockQ,← clock1 n]
  simpa only [initial1, List.append_assoc,schedule,opening,closing,bottomWord,
    riseApp,riseD,riseU,riseAdd,Int.add_zero] using hc

theorem schedule2 (n : Nat) : logN (clockQ 2 n) (initial2 n) = rise 43 (schedule 2 n) := by
  have hc := cycleWord (List.replicate 14 Sweeper.blank ++ top2) (bottom2 ++ List.replicate 14 Sweeper.blank) U2 D32 E52 bulk2 A2 Ap2 rp2 rpp2 20 19 383 323 rfl s1_cert2 descent_certB2 s3_cert2 return_certB2 s5_cert2 n
  have ul : (U2.length : Int) = 43 := by rfl
  rw [ul,show (43:Int)-1=42 by decide,patch_start2,patch_down2,patch_bottom2,patch_up2,patch_finish2] at hc
  simp only [clockQ,← clock2 n]
  simpa only [initial2, List.append_assoc,schedule,opening,closing,bottomWord,
    riseApp,riseD,riseU,riseAdd,Int.add_zero] using hc

theorem full_schedule (q n : Nat) (h : q<3) :
    logN (clockQ q n) (initQ q n) = rise (offset q) (schedule q n) := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl
  · exact schedule0 n
  · exact schedule1 n
  · exact schedule2 n

theorem runWhole (q n : Nat) (h : q<3) :
    ∃ u, runN (clockQ q n) (initQ q n) = some u := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl
  · exact ⟨_,cycle_runN0 n⟩
  · exact ⟨_,cycle_runN1 n⟩
  · exact ⟨_,cycle_runN2 n⟩

theorem shiftTop (n : Nat) : (asum 0 n : Int) = (n:Int) + offset (n%3) - 43 := by
  have r : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  generalize e : n/3 = t at *
  have a1 (q i : Nat) (hq : q<3) : asum q (3*i) = 3*i := by
    induction i generalizing q with
    | zero => rfl
    | succ i ih =>
      rw [show 3*(i+1)=3*i+1+1+1 by omega,asum,asum,asum,ih _ (by omega)]
      rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl
      · simp [rowsQ] <;> omega
      · simp [rowsQ] <;> omega
      · simp [rowsQ] <;> omega

  rcases r with r|r|r
  · rw [r,show n = 3*t by omega,a1 _ _ (by omega)];simp [offset] <;> omega
  · rw [r,show n = 3*t+1 by omega,asum,a1 _ _ (by omega)];simp [offset, rowsQ] <;> omega
  · rw [r,show n = 3*t+1+1 by omega,asum,asum,a1 _ _ (by omega)];simp [offset, rowsQ] <;> omega

def point (n : Nat) (x z : Int) : Int × Int := (x-3*n,29-n+z)
def Realises (n i : Nat) (e : Event) :=
    atSite prepared (S n + i) = point n e.x e.z ∧ colour prepared (S n + i) = e.c

theorem cycleStart (n : Nat) :
    let w := initQ (n%3) n
    let v := runP (S n) prepared
    v.x = 0-3*n+w.x ∧ v.y = -14-↑(asum 0 n)+w.y ∧ v.h=w.h ∧
      Good (0-3*n) (-14-↑(asum 0 n)) w.g v.p := by
  have f := forever n 0 0 (0:Int) (-14:Int) _ (by decide) (good_ideal _ _ _)
  simp only [show (initQ 0 0).x=0 by rfl, Int.add_zero,Nat.zero_add] at f
  exact f

theorem actual {n i : Nat} {e : Event} (hi : i < clockQ (n%3) n)
    (read : (schedule (n%3) n)[i]? = some e) : Realises n i e := by
  let v := runP (S n) prepared
  let w := initQ (n%3) n
  have h := cycleStart n
  obtain ⟨u,hu⟩ := runWhole (n%3) n (by omega)
  obtain ⟨s,c,r,hc,he⟩ := eventAt hu hi
  rw [full_schedule _ _ (by omega),rise,List.getElem?_map,read] at he
  have he' : liftY (offset (n%3)) e = ⟨s.x,s.y,c⟩ := Option.some.inj he
  have hx : e.x = s.x := congrArg Event.x he'
  have hy : e.z + offset (n%3) = s.y := congrArg Event.z he'
  have hz : e.c = c := congrArg Event.c he'
  have f := runN_sim i w s r (0-3*n) (-14-↑(asum 0 n)) v.p h.2.2.2.1
  have q : (⟨v.p,0-3*n+w.x,-14-↑(asum 0 n)+w.y,w.h⟩ : PSt) = v := by
    rw [← h.1,← h.2.1,← h.2.2.1]
  dsimp only at f
  rw [q] at f
  unfold Realises atSite colour point
  rw [runP_add (S n) i]
  change ((runP i v).x,(runP i v).y) = _ ∧ (runP i v).p (runP i v).x (runP i v).y = _
  rw [f.1,f.2.1,f.2.2.2.1 _ _ _ hc,hz]
  have := shiftTop n
  exact ⟨Prod.ext (by simp only;omega) (by simp only;omega),rfl⟩

theorem Sstep (n : Nat) : S (n+1) = S n + clockQ (n%3) n := by
  unfold S
  rw [stepTime _ _ _ (by decide),Nat.zero_add]

end Sweeper.Memory
#print axioms Sweeper.Memory.actual
