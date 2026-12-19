import TurmiteLean.Highways.GrowingStrips.Exclusion

/-! A certified atlas word, with a finite opening shared by arbitrarily many
other turn words. All times and coordinates refer to physical ant steps. -/
namespace TurmiteLean.Highways.GrowingStrips

structure Family where
  word : Word
  lastRead : Nat
  strip : Case
  literal : strip.opening = prefixOf word lastRead
  checked : Verified strip

def Family.spelling (f : Family) : String :=
  String.ofList (f.word.turns.map (fun r => match r with | .left => 'L' | .right => 'R'))

def Family.withSuffix (f : Family) (tail : List Rotor) : Word := extendWord f.strip.opening tail

theorem Family.original (f : Family) : Agrees f.strip.opening f.word :=
  f.literal ▸ agrees_original f.word f.lastRead

theorem Family.frontier (f : Family) (n : Nat) :
    (view f.strip.front (orbit f.word (f.strip.time n)).cell).2 = f.strip.level n ∧
    ∀ t<f.strip.time n, (view f.strip.front (orbit f.word t).cell).2 < f.strip.level n :=
  ⟨reaches f.checked f.original n,first_reach f.checked f.original n⟩

theorem Family.noHighway (f : Family) :
    ¬ TranslatedTail (fun t => (orbit f.word t).cell) := no_highway f.checked f.original

theorem Family.suffix_path (f : Family) (suffix : List Rotor) (t : Nat) :
    (orbit (f.withSuffix suffix) t).cell=(orbit f.word t).cell ∧
    (orbit (f.withSuffix suffix) t).heading=(orbit f.word t).heading :=
  same_path f.checked (agrees_suffix _ _) f.original t

theorem Family.suffix_noHighway (f : Family) (suffix : List Rotor) :
    ¬ TranslatedTail (fun t => (orbit (f.withSuffix suffix) t).cell) :=
  no_highway f.checked (agrees_suffix _ _)

end TurmiteLean.Highways.GrowingStrips
