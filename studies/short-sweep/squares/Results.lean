import Landings

/-!
# Two blank-start square builders

Both limits concern the full physical-time sequence. The walk is never
eventually periodic up to translation, even if the tape is discarded.
-/
namespace StripMotion

theorem Short14.all_times : OneEighth Short14.actual :=
  Certificate.eighth (T:=512319) (B:=64772) (by decide) (by decide) Short14.later_area

theorem Short15.all_times : OneEighth Short15.actual :=
  Certificate.eighth (T:=519304) (B:=64769) (by decide) (by decide) Short15.later_area

theorem Short14.no_highway : ¬ EventualTranslation (pathOf Short14.actual) :=
  Short14.escapes.1.no_translation

theorem Short15.no_highway : ¬ EventualTranslation (pathOf Short15.actual) :=
  Short15.escapes.1.no_translation

theorem Short14.density : DenseSquare Short14.actual :=
  Certificate.dense (T:=512319) (B:=64772) (by decide) (by decide)
    Short14.later_area Short14.exact_box (by
      intro k
      have := Short14.dimensions k
      omega)

theorem Short15.density : DenseSquare Short15.actual :=
  Certificate.dense (T:=519304) (B:=64769) (by decide) (by decide)
    Short15.later_area Short15.exact_box (by
      intro k
      have := Short15.dimensions k
      omega)

end StripMotion
#print axioms StripMotion.Short14.density
#print axioms StripMotion.Short15.density
#print axioms StripMotion.Short14.all_times
#print axioms StripMotion.Short15.all_times
#print axioms StripMotion.Short14.no_highway
#print axioms StripMotion.Short15.no_highway
