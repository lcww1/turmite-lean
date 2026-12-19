import TurmiteLean.Highways.SquareAtlas.Entry
import TurmiteLean.Highways.SquareAtlas.SharedPath
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLLLRRRLRRRL
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLLLRRRLRRRRL
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLLRRRLLRLLRR
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLRLLRRLLRLRR
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLRRLLRLLLRLL
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLRRLRLLLLLRL
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLRRLRLLLLRL
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLRRLRLLLLRRR
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLRRLRLLLRLL
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLRRRLLLLLLLR
import TurmiteLean.Highways.SquareAtlas.Cases.LRLLLRRRLLLLLLR
import TurmiteLean.Highways.SquareAtlas.Cases.LRRLRLRRRLRRLLLR

/-!
# Sharp expanding-square classes of the four-frontier atlas panel

Each entry records its physical clock, turn probes, first maximum departure
time and complete census of finite words through length 16. The head and
heading are shared for every suffix; cell colours use each word's own modulus.
-/
namespace TurmiteLean.Highways.SquareAtlas
open GrowingStrips SquareCircuit

namespace LRLLLLLRRRLRRRL

def entry : Entry := ⟨circuit,157,probe,[
  [.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right],
  [.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.left],
  [.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.left,.left],
  [.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.left,.right]],4⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRLLLLLRRRLRRRL

namespace LRLLLLLRRRLRRRRL

def entry : Entry := ⟨circuit,161,probe,[
  [.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.right],
  [.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.right,.left]],4⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRLLLLLRRRLRRRRL

namespace LRLLLLRRRLLRLLRR

def entry : Entry := ⟨circuit,217,probe,[
  [.left,.right,.left,.left,.left,.left,.right,.right,.right,.left,.left,.right,.left,.left,.right,.right]],4⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRLLLLRRRLLRLLRR

namespace LRLLLRLLRRLLRLRR

def entry : Entry := ⟨circuit,237,probe,[
  [.left,.right,.left,.left,.left,.right,.left,.left,.right,.right,.left,.left,.right,.left,.right,.right]],4⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRLLLRLLRRLLRLRR

namespace LRLLLRRLLRLLLRLL

def entry : Entry := ⟨circuit,181,probe,[
  [.left,.right,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left],
  [.left,.right,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.right,.left],
  [.left,.right,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left,.left,.right,.left,.left]],4⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRLLLRRLLRLLLRLL

namespace LRLLLRRLRLLLLLRL

def entry : Entry := ⟨circuit,213,probe,[
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left],
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.left,.right],
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.left,.right,.left]],4⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRLLLRRLRLLLLLRL

namespace LRLLLRRLRLLLLRL

def entry : Entry := ⟨circuit,177,probe,[
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left],
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.right],
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.right,.left],
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.right,.left,.left],
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.right,.left,.right]],4⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRLLLRRLRLLLLRL

namespace LRLLLRRLRLLLLRRR

def entry : Entry := ⟨circuit,217,probe,[
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.right,.right,.right]],4⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRLLLRRLRLLLLRRR

namespace LRLLLRRLRLLLRLL

def entry : Entry := ⟨circuit,209,probe,[
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left],
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left],
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left],
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left],
  [.left,.right,.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left,.right]],4⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRLLLRRLRLLLRLL

namespace LRLLLRRRLLLLLLLR

def entry : Entry := ⟨circuit,201,probe,[
  [.left,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.left],
  [.left,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right]],4⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRLLLRRRLLLLLLLR

namespace LRLLLRRRLLLLLLR

def entry : Entry := ⟨circuit,189,probe,[
  [.left,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left,.left],
  [.left,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.left,.right],
  [.left,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.left,.right,.left],
  [.left,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right]],4⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRLLLRRRLLLLLLR

namespace LRRLRLRRRLRRLLLR

def entry : Entry := ⟨circuit,209,probe,[
  [.left,.right,.right,.left,.right,.left,.right,.right,.right,.left,.right,.right,.left,.left],
  [.left,.right,.right,.left,.right,.left,.right,.right,.right,.left,.right,.right,.left,.left,.left,.right]],15⟩

theorem verified : Verified entry :=
  ⟨certified,sharp,probes,by decide,by decide +kernel,by decide +kernel⟩

end LRRLRLRRRLRRLLLR

def remaining : List Entry := [
  LRLLLLLRRRLRRRL.entry,
  LRLLLLLRRRLRRRRL.entry,
  LRLLLLRRRLLRLLRR.entry,
  LRLLLRLLRRLLRLRR.entry,
  LRLLLRRLLRLLLRLL.entry,
  LRLLLRRLRLLLLLRL.entry,
  LRLLLRRLRLLLLRL.entry,
  LRLLLRRLRLLLLRRR.entry,
  LRLLLRRRLLLLLLLR.entry,
  LRLLLRRRLLLLLLR.entry,
  LRRLRLRRRLRRLLLR.entry]
def catalogue : List Entry := LRLLLRRLRLLLRLL.entry::remaining

theorem catalogue_verified {e : Entry} (h : e∈catalogue) : Verified e := by
  simp only [catalogue,remaining,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact LRLLLRRLRLLLRLL.verified
  · exact LRLLLLLRRRLRRRL.verified
  · exact LRLLLLLRRRLRRRRL.verified
  · exact LRLLLLRRRLLRLLRR.verified
  · exact LRLLLRLLRRLLRLRR.verified
  · exact LRLLLRRLLRLLLRLL.verified
  · exact LRLLLRRLRLLLLLRL.verified
  · exact LRLLLRRLRLLLLRL.verified
  · exact LRLLLRRLRLLLLRRR.verified
  · exact LRLLLRRRLLLLLLLR.verified
  · exact LRLLLRRRLLLLLLR.verified
  · exact LRRLRLRRRLRRLLLR.verified

theorem coverage : remaining.length=11 ∧ (remaining.flatMap Entry.members).length=28 ∧
    catalogue.length=12 ∧ (catalogue.flatMap Entry.members).length=33 ∧
    (catalogue.flatMap Entry.members).Nodup := by decide +kernel

theorem mutually_exclusive : catalogue.Pairwise (fun a b => ∀ w : Word,
    ¬(Agrees a.circuit.opening w ∧ Agrees b.circuit.opening w)) := by
  have sep : catalogue.Pairwise (fun a b => conflicting a.circuit.opening b.circuit.opening=true) := by decide +kernel
  exact sep.imp (by intro a b h w agree; exact conflicting_disjoint h agree.1 agree.2)

theorem suffix_classes {e : Entry} (h : e∈catalogue) (suffix : List Rotor) :
    let w := extendWord e.circuit.opening suffix
    FourFrontiers (fun t => (orbit w t).cell) ∧
    (∀ t z, physicalDepartures w t z≤e.circuit.opening.turns.length) ∧
    ¬TranslatedTail (fun t => (orbit w t).cell) := by
  let v := (catalogue_verified h).dynamics
  have a := agrees_suffix e.circuit.opening suffix
  exact ⟨four_frontiers v a,departure_bound v a,no_highway v a⟩

def sharedCircuits : List (Entry × Entry) := [
  (LRLLLLLRRRLRRRL.entry,LRLLLLLRRRLRRRRL.entry),
  (LRLLLLRRRLLRLLRR.entry,LRLLLRRLRLLLLLRL.entry),
  (LRLLLRRLRLLLLRL.entry,LRLLLRRLRLLLLRRR.entry),
  (LRLLLRRRLLLLLLLR.entry,LRLLLRRRLLLLLLR.entry)]

/-- All later head positions and headings agree at the two listed entry times.
Each side may have any cyclic word compatible with its own opening. -/
theorem shared_paths {pair : Entry × Entry} (h : pair∈sharedCircuits) {w r : Word}
    (a : Agrees pair.1.circuit.opening w) (b : Agrees pair.2.circuit.opening r) (k : Nat) :
    (orbit w (pair.1.circuit.entry+k)).cell=(orbit r (pair.2.circuit.entry+k)).cell ∧
    (orbit w (pair.1.circuit.entry+k)).heading=(orbit r (pair.2.circuit.entry+k)).heading := by
  simp only [sharedCircuits,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact shared_path LRLLLLLRRRLRRRL.certified LRLLLLLRRRLRRRRL.certified rfl rfl a b k
  · exact shared_path LRLLLLRRRLLRLLRR.certified LRLLLRRLRLLLLLRL.certified rfl rfl a b k
  · exact shared_path LRLLLRRLRLLLLRL.certified LRLLLRRLRLLLLRRR.certified rfl rfl a b k
  · exact shared_path LRLLLRRRLLLLLLLR.certified LRLLLRRRLLLLLLR.certified rfl rfl a b k

end TurmiteLean.Highways.SquareAtlas
