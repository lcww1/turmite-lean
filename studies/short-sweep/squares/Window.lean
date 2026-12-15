import Sample

/-!
# Bounding rectangles between successive records

A nested sequence of masks certifies when a new face can first be reached.
-/
namespace StripMotion
open StripGeometry

theorem Checked.weaken {p : Plan} {P Q : Cell → Prop} {c d : Corner}
    {w : Rule Nat} {s t : State Nat} {D : Duration} (sub : ∀z,P z → Q z)
    (h : Checked p P w c s d t D) : Checked p Q w c s d t D := by
  induction h with
  | leg q u n A accept foot pass shift =>
    exact Checked.leg q u n A (fun z hz => sub _ (accept _ hz)) foot pass shift
  | seq _ _ a b => exact Checked.seq a b

theorem Band.nest (b : Band) {r s : Box}
    (sub : ∀ z,r.Inside z → s.Inside z) :
    ∀ z,(b.tight r).P z → (b.tight s).P z := by
  intro z hz
  obtain ⟨q,h⟩ := b.tight_of hz
  simp only [P,keep,tight,Bool.and_eq_true] at q ⊢
  exact ⟨q.1,q.2,decide_eq_true (sub z h)⟩

theorem Band.loosen (b : Band) {r : Box} :
    ∀ z,(b.tight r).P z → b.P z :=
  fun _ hz => (b.tight_of hz).1

namespace Certificate
variable {w : Word} {p : Plan} (f : Certificate p (raw w.cyclic)) {T d : Nat}

theorem window (hit : f.Arrived T) (zero : f.blank=0)
    (hd : 128≤d) (law : ∀ a b, f.duration a b=d+128*(a+b))
    {z : State Nat} {u : Corner} {time : Duration} {Q : Cell → Prop} {r : Box}
    (sub : ∀ z,Q z → f.P z ∧ r.Inside z)
    (part : Checked p Q (raw w.cyclic) f.corner f.entrance u z time)
    {j t : Nat}
    (wide : ∀ z,¬p.Beyond j j f.margin z → (r.widen (span p.step (j+1))).Inside z)
    (hi : t<T+(ticks d (j+1)+time (j+1) (j+1))) :
    ∀ i,i≤t → (r.widen (span p.step (j+1))).Inside (pathOf w i) := by
  intro i le
  by_cases before : i<T+ticks d (j+1)
  · apply wide
    apply f.past_bound hit zero
    rw [f.clocks hd law]
    exact before
  · exact f.partial_bound hit hd law sub part (by omega) (by omega)

end Certificate
end StripMotion
#print axioms StripMotion.Certificate.window
