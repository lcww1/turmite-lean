import Codec
namespace TurmiteLean.Highways.Islands.Edge.Direct

structure Fits (p : Frame) : Prop where
  size : p.a.size=bytes
  dir : p.d.toNat<4

def decode (p : Frame) : StripMotion.State Nat := ⟨pose p,paint p.a⟩

def point (x y : UInt64) : Cell := ((x.toNat:Int)-49444,(y.toNat:Int)-49418)
theorem point_in {x y : UInt64} (hx : x.toNat<98876) (hy : y.toNat<98839) :
    inside (point x y) := by unfold inside point;dsimp;omega

theorem from_point (x y : UInt64) (hx : x.toNat<98876) (hy : y.toNat<98839)
    (a : ByteArray) : paint a (point x y) = (nib a[index x y]! x).toNat := by
  rw [paint,ite_eq_left (point_in hx hy)]
  simp [point,Nat.toUInt64_eq]

theorem to_point {z : Cell} (hz : inside z) :
    ∃ x y : UInt64, x.toNat<98876 ∧ y.toNat<98839 ∧ point x y=z := by
  unfold inside at hz
  refine ⟨(z.1+49444).toNat.toUInt64,(z.2+49418).toNat.toUInt64,?_⟩
  simp only [point,Prod.ext_iff,Nat.toUInt64_eq,UInt64.toNat_ofNat']
  omega

theorem write_ok {x y : UInt64} (hx : x.toNat<98876) (hy : y.toNat<98839)
    {a : ByteArray} (size : a.size=bytes) :
    let b := a[index x y]!
    let c := nib b x
    paint (a.set! (index x y) (writeNib b c x)) =
      StripMotion.write (paint a) (point x y) ((c+1)%16).toNat := by
  intro b c
  funext z
  unfold StripMotion.write
  by_cases hz : inside z
  · obtain ⟨u,v,hu,hv,rfl⟩ := to_point hz
    rw [from_point u v hu hv,from_point u v hu hv]
    by_cases hi : index x y=index u v
    · rw [←hi,ByteArray.getElem!_set!_self _ _ _ (by rw [size];exact index_lt hx hy)]
      change (nib (writeNib b (nib b x) x) u).toNat = _
      rw [digits_ok]
      have same : point u v=point x y ↔ x.toNat%2=u.toNat%2 := by
        rw [index_eq hx hy,index_eq hu hv] at hi
        simp only [point,Prod.ext_iff]
        omega
      simp only [same]
      split <;> rfl
    · have no : point u v ≠ point x y := by
        rw [index_eq hx hy,index_eq hu hv] at hi
        intro contra
        simp only [point,Prod.ext_iff] at contra
        omega
      rw [ite_eq_right no,ByteArray.getElem!_set!_ne _ _ _ _ hi]
  · have ne : z≠point x y := by intro e;subst z;exact hz (point_in hx hy)
    simp [paint,hz,ne]

theorem one_ok {p : Frame} (hp : Fits p) (h : allowed p.x p.y=true) :
    Fits (one p) ∧ decode (one p) = StripMotion.step move (decode p) := by
  have hxy := h
  simp [allowed,UInt64.lt_iff_toNat_lt] at hxy
  have hx : p.x.toNat<98876 := by omega
  have hy : p.y.toNat<98839 := by omega
  let b := p.a[index p.x p.y]!
  let c := nib b p.x
  let t := turn c p.d
  have dt := directions_ok (nib_lt b p.x) hp.dir
  have trans := shifts h dt.1
  refine ⟨⟨by simp [one,hp.size],dt.1⟩,?_⟩
  have read : paint p.a (loc p)=c.toNat := from_point _ _ hx hy _
  have wr := write_ok hx hy hp.size
  have hd : pose (one p) =
      ⟨StripMotion.add (loc p) (aim t),aim t⟩ := congrArg (fun l => StripMotion.Pose.mk l (aim t)) trans
  unfold decode
  rw [hd]
  change StripMotion.State.mk _ (paint (p.a.set! (index p.x p.y) (writeNib b c p.x))) =
    ⟨⟨StripMotion.add (loc p) (move (paint p.a (loc p)) (aim p.d)).2,
           (move (paint p.a (loc p)) (aim p.d)).2⟩,
          StripMotion.write (paint p.a) (loc p) (move (paint p.a (loc p)) (aim p.d)).1⟩
  rw [read,←dt.2.1,←dt.2.2]
  exact congrArg (StripMotion.State.mk _) wr

theorem fill_ok (n : Nat) (a : ByteArray) (all : ∀ i, i<a.size → a[i]! = 0) :
    (fill n a).size=a.size+n ∧ ∀ i, i<(fill n a).size → (fill n a)[i]! = 0 := by
  induction n generalizing a with
  | zero => exact ⟨rfl,all⟩
  | succ n ih =>
    have h := ih (a.push 0) (by
      intro i hi
      rw [ByteArray.getElem!_push]
      rw [ByteArray.size_push] at hi
      split
      · rfl
      · exact all i (by omega))
    rw [fill]
    exact ⟨by rw [h.1,ByteArray.size_push];omega,h.2⟩

theorem zeroed (n : Nat) : (seed n).a.size=n ∧ ∀ i, i<n → (seed n).a[i]! = 0 := by
  have empty : (ByteArray.emptyWithCapacity n).size=0 := rfl
  have h := fill_ok n (ByteArray.emptyWithCapacity n) (by intro i hi;omega)
  rw [empty,Nat.zero_add] at h
  have s := h.1
  have j := h.2
  rw [s] at j
  exact ⟨s,j⟩

theorem seed_ok : Fits (seed bytes) ∧ decode (seed bytes)=state 0 := by
  have h := zeroed bytes
  refine ⟨⟨h.1,by change (0:UInt8).toNat<4;decide⟩,?_⟩
  have blankTape : paint (seed bytes).a = fun _ => 0 := by
    funext z
    by_cases hz : inside z
    · obtain ⟨u,v,hu,hv,rfl⟩ := to_point hz
      rw [from_point _ _ hu hv]
      rw [h.2 _ (index_lt hu hv),nib_zero];rfl
    · rw [paint,ite_eq_right hz]
  unfold decode
  rw [blankTape]
  rfl

end TurmiteLean.Highways.Islands.Edge.Direct
