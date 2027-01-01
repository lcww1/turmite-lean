import AtlasWalker
import AtlasCases
open TurmiteLean TurmiteLean.Highways
namespace AtlasBridge
set_option maxHeartbeats 2000000

theorem atlas_LLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRR
#print axioms AtlasBridge.atlas_LLLRR

theorem atlas_LLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRR
#print axioms AtlasBridge.atlas_LLLLRR

theorem atlas_LLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRL
#print axioms AtlasBridge.atlas_LLLRRL

theorem atlas_LLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRR
#print axioms AtlasBridge.atlas_LLLLLRR

theorem atlas_LLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRL
#print axioms AtlasBridge.atlas_LLLLRRL

theorem atlas_LLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLL
#print axioms AtlasBridge.atlas_LLLRRLL

theorem atlas_LLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLRR

theorem atlas_LLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLRRL

theorem atlas_LLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLL
#print axioms AtlasBridge.atlas_LLLLRRLL

theorem atlas_LLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLL
#print axioms AtlasBridge.atlas_LLLRRLLL

theorem atlas_LLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLRR

theorem atlas_LLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLRRL

theorem atlas_LLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLRRLL

theorem atlas_LLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLRRLLL

theorem atlas_LLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLL

theorem atlas_LLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLRR

theorem atlas_LLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLRLR

theorem atlas_LLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLRRL

theorem atlas_LLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLRRLL

theorem atlas_LLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLL

theorem atlas_LLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLRRLRR

theorem atlas_LLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLL

theorem atlas_LLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLRR

theorem atlas_LLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLL

theorem atlas_LLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLRR

theorem atlas_LLLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLRR

theorem atlas_LLLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLLRLR

theorem atlas_LLLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLRRL

theorem atlas_LLLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRL
#print axioms AtlasBridge.atlas_LLLLLLLRLRL

theorem atlas_LLLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLL

theorem atlas_LLLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRRR
#print axioms AtlasBridge.atlas_LLLLLLLRRRR

theorem atlas_LLLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLL

theorem atlas_LLLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLLRRLRR

theorem atlas_LLLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLL

theorem atlas_LLLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLLRRLLRR

theorem atlas_LLLLLRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLRRL
#print axioms AtlasBridge.atlas_LLLLLRRLRRL

theorem atlas_LLLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLL

theorem atlas_LLLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLLRR

theorem atlas_LLLLRRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLRRL
#print axioms AtlasBridge.atlas_LLLLRRLLRRL

theorem atlas_LLLRRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLL

theorem atlas_LLLRRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLLRR

theorem atlas_LLLRRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLRRL
#print axioms AtlasBridge.atlas_LLLRRLLLRRL

theorem atlas_LLLLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLRR

theorem atlas_LLLLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLLLRLR

theorem atlas_LLLLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRL

theorem atlas_LLLLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLRL
#print axioms AtlasBridge.atlas_LLLLLLLLRLRL

theorem atlas_LLLLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLL

theorem atlas_LLLLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRRR
#print axioms AtlasBridge.atlas_LLLLLLLLRRRR

theorem atlas_LLLLLLLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRLL
#print axioms AtlasBridge.atlas_LLLLLLLRLRLL

theorem atlas_LLLLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLL

theorem atlas_LLLLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLLLRRLRR

theorem atlas_LLLLLLLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRRRL
#print axioms AtlasBridge.atlas_LLLLLLLRRRRL

theorem atlas_LLLLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLL

theorem atlas_LLLLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLLLRRLLRR

theorem atlas_LLLLLLRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLRRL
#print axioms AtlasBridge.atlas_LLLLLLRRLRRL

theorem atlas_LLLLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLL

theorem atlas_LLLLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLLLRRLLLRR

theorem atlas_LLLLLRRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLRRL
#print axioms AtlasBridge.atlas_LLLLLRRLLRRL

theorem atlas_LLLLLRRLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLRRLL
#print axioms AtlasBridge.atlas_LLLLLRRLRRLL

theorem atlas_LLLLRRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLL

theorem atlas_LLLLRRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLLLRR

theorem atlas_LLLLRRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLRRL
#print axioms AtlasBridge.atlas_LLLLRRLLLRRL

theorem atlas_LLLLRRLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLRRLL
#print axioms AtlasBridge.atlas_LLLLRRLLRRLL

theorem atlas_LLLRRLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLLL

theorem atlas_LLLRRLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLLLRR

theorem atlas_LLLRRLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLRRL
#print axioms AtlasBridge.atlas_LLLRRLLLLRRL

theorem atlas_LLLRRLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLRRLL
#print axioms AtlasBridge.atlas_LLLRRLLLRRLL

theorem atlas_LLLLLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRR

theorem atlas_LLLLLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLLLLRLR

theorem atlas_LLLLLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRL

theorem atlas_LLLLLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLRL
#print axioms AtlasBridge.atlas_LLLLLLLLLRLRL

theorem atlas_LLLLLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLL

theorem atlas_LLLLLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRRR
#print axioms AtlasBridge.atlas_LLLLLLLLLRRRR

theorem atlas_LLLLLLLLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLRLL
#print axioms AtlasBridge.atlas_LLLLLLLLRLRLL

theorem atlas_LLLLLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLL

theorem atlas_LLLLLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLLLLRRLRR

theorem atlas_LLLLLLLLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRRRL
#print axioms AtlasBridge.atlas_LLLLLLLLRRRRL

theorem atlas_LLLLLLLRLRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRLLL
#print axioms AtlasBridge.atlas_LLLLLLLRLRLLL

theorem atlas_LLLLLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLL

theorem atlas_LLLLLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLLLLRRLLRR

theorem atlas_LLLLLLLRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLRRL
#print axioms AtlasBridge.atlas_LLLLLLLRRLRRL

theorem atlas_LLLLLLLRRRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRRRLL
#print axioms AtlasBridge.atlas_LLLLLLLRRRRLL

theorem atlas_LLLLLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLL

theorem atlas_LLLLLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLLLLRRLLLRR

theorem atlas_LLLLLLRRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLRRL
#print axioms AtlasBridge.atlas_LLLLLLRRLLRRL

theorem atlas_LLLLLLRRLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLRRLL
#print axioms AtlasBridge.atlas_LLLLLLRRLRRLL

theorem atlas_LLLLLRRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLL

theorem atlas_LLLLLRRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLRR
#print axioms AtlasBridge.atlas_LLLLLRRLLLLRR

theorem atlas_LLLLLRRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLRRL
#print axioms AtlasBridge.atlas_LLLLLRRLLLRRL

theorem atlas_LLLLLRRLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLRRLL
#print axioms AtlasBridge.atlas_LLLLLRRLLRRLL

theorem atlas_LLLLLRRLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLRRLLL
#print axioms AtlasBridge.atlas_LLLLLRRLRRLLL

theorem atlas_LLLLRRLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLL

theorem atlas_LLLLRRLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLLLLRR

theorem atlas_LLLLRRLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLRRL
#print axioms AtlasBridge.atlas_LLLLRRLLLLRRL

theorem atlas_LLLLRRLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLRRLL
#print axioms AtlasBridge.atlas_LLLLRRLLLRRLL

theorem atlas_LLLLRRLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLRRLLL
#print axioms AtlasBridge.atlas_LLLLRRLLRRLLL

theorem atlas_LLLRRLLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLLLL

theorem atlas_LLLRRLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLLLLRR

theorem atlas_LLLRRLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLRRL
#print axioms AtlasBridge.atlas_LLLRRLLLLLRRL

theorem atlas_LLLRRLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLRRLL
#print axioms AtlasBridge.atlas_LLLRRLLLLRRLL

theorem atlas_LLLRRLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLRRLLL
#print axioms AtlasBridge.atlas_LLLRRLLLRRLLL

theorem atlas_LLLLLLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLLRR

theorem atlas_LLLLLLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRLR

theorem atlas_LLLLLLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRRL

theorem atlas_LLLLLLLLLLRLLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRLLR
#print axioms AtlasBridge.atlas_LLLLLLLLLLRLLR

theorem atlas_LLLLLLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRLRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRLRL

theorem atlas_LLLLLLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRLL

theorem atlas_LLLLLLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRRR

theorem atlas_LLLLLLLLLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLRLL
#print axioms AtlasBridge.atlas_LLLLLLLLLRLRLL

theorem atlas_LLLLLLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLLL

theorem atlas_LLLLLLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLRR

theorem atlas_LLLLLLLLLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRRRL

theorem atlas_LLLLLLLLRLRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLRLLL
#print axioms AtlasBridge.atlas_LLLLLLLLRLRLLL

theorem atlas_LLLLLLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLLL

theorem atlas_LLLLLLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLRR

theorem atlas_LLLLLLLLRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLRRL

theorem atlas_LLLLLLLLRRRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRRRLL
#print axioms AtlasBridge.atlas_LLLLLLLLRRRRLL

theorem atlas_LLLLLLLRLRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRLLLL
#print axioms AtlasBridge.atlas_LLLLLLLRLRLLLL

theorem atlas_LLLLLLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLLL

theorem atlas_LLLLLLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLRR

theorem atlas_LLLLLLLRRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLRRL

theorem atlas_LLLLLLLRRLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLRRLL

theorem atlas_LLLLLLLRRRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRRRLLL
#print axioms AtlasBridge.atlas_LLLLLLLRRRRLLL

theorem atlas_LLLLLLRRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLLL

theorem atlas_LLLLLLRRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLRR

theorem atlas_LLLLLLRRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLRRL

theorem atlas_LLLLLLRRLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLRRLL

theorem atlas_LLLLLLRRLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLRRLLL

theorem atlas_LLLLLRRLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLLL

theorem atlas_LLLLLRRLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLRR

theorem atlas_LLLLLRRLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLRRL

theorem atlas_LLLLLRRLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLRRLL

theorem atlas_LLLLLRRLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLRRLLL

theorem atlas_LLLLLRRLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLRRLLLL

theorem atlas_LLLLRRLLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLLL

theorem atlas_LLLLRRLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLRR

theorem atlas_LLLLRRLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLRRL

theorem atlas_LLLLRRLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLRRLL

theorem atlas_LLLLRRLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLRRLLL

theorem atlas_LLLLRRLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLRRLLLL

theorem atlas_LLLRRLLLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLLLLL

theorem atlas_LLLRRLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLLLLLRR

theorem atlas_LLLRRLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLRRLLLLLLRRL

theorem atlas_LLLRRLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLRRLL

theorem atlas_LLLRRLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLRRLLL

theorem atlas_LLLRRLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLRRLLLL

theorem atlas_LLLLLLLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLLLRR

theorem atlas_LLLLLLLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLLRLR

theorem atlas_LLLLLLLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLLLRRL

theorem atlas_LLLLLLLLLLLRLLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRLLR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRLLR

theorem atlas_LLLLLLLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRLRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRLRL

theorem atlas_LLLLLLLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRRLL

theorem atlas_LLLLLLLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRRRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRRRR

theorem atlas_LLLLLLLLLLRLLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRLLRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRLLRL

theorem atlas_LLLLLLLLLLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRLRLL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRLRLL

theorem atlas_LLLLLLLLLLRLRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRLRRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLRLRRR

theorem atlas_LLLLLLLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRLLL

theorem atlas_LLLLLLLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRLRR

theorem atlas_LLLLLLLLLLRRRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRRLR
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRRLR

theorem atlas_LLLLLLLLLLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRRRL

theorem atlas_LLLLLLLLLRLRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLRLLL
#print axioms AtlasBridge.atlas_LLLLLLLLLRLRLLL

theorem atlas_LLLLLLLLLRLRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLRLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLRLRLRR

theorem atlas_LLLLLLLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLLLL

theorem atlas_LLLLLLLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLLRR

theorem atlas_LLLLLLLLLRRLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLRLR
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLRLR

theorem atlas_LLLLLLLLLRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLRRL

theorem atlas_LLLLLLLLLRRRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRRRLL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRRRLL

theorem atlas_LLLLLLLLRLRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLRLLLL
#print axioms AtlasBridge.atlas_LLLLLLLLRLRLLLL

theorem atlas_LLLLLLLLRLRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLRLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLRLRLLRR

theorem atlas_LLLLLLLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLLLL

theorem atlas_LLLLLLLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLLRR

theorem atlas_LLLLLLLLRRLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLRLR

theorem atlas_LLLLLLLLRRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLRRL

theorem atlas_LLLLLLLLRRLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLRRLL

theorem atlas_LLLLLLLLRRRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRRRLLL
#print axioms AtlasBridge.atlas_LLLLLLLLRRRRLLL

theorem atlas_LLLLLLLRLRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRLLLLL
#print axioms AtlasBridge.atlas_LLLLLLLRLRLLLLL

theorem atlas_LLLLLLLRLRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLRLRLLLRR

theorem atlas_LLLLLLLRRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLLLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLLLL

theorem atlas_LLLLLLLRRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLLRR

theorem atlas_LLLLLLLRRLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLRLR

theorem atlas_LLLLLLLRRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLRRL

theorem atlas_LLLLLLLRRLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLRRLL

theorem atlas_LLLLLLLRRLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLRRLLL

theorem atlas_LLLLLLLRRLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLRRLRR
#print axioms AtlasBridge.atlas_LLLLLLLRRLRRLRR

theorem atlas_LLLLLLLRRRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRRRLLLL
#print axioms AtlasBridge.atlas_LLLLLLLRRRRLLLL

theorem atlas_LLLLLLRRLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLLLL

theorem atlas_LLLLLLRRLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLLRR

theorem atlas_LLLLLLRRLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLRLR

theorem atlas_LLLLLLRRLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLRRL

theorem atlas_LLLLLLRRLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLRRLL

theorem atlas_LLLLLLRRLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLRRLLL

theorem atlas_LLLLLLRRLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLLRRLLRRLRR

theorem atlas_LLLLLLRRLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLRRLLLL

theorem atlas_LLLLLLRRLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLRRLLRR
#print axioms AtlasBridge.atlas_LLLLLLRRLRRLLRR

theorem atlas_LLLLLRRLLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLLLL

theorem atlas_LLLLLRRLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLLRR

theorem atlas_LLLLLRRLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLRLR

theorem atlas_LLLLLRRLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLRRL

theorem atlas_LLLLLRRLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLRRLL

theorem atlas_LLLLLRRLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLRRLLL

theorem atlas_LLLLLRRLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLRRLLLRRLRR

theorem atlas_LLLLLRRLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLRRLLLL

theorem atlas_LLLLLRRLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLLRRLLRRLLRR

theorem atlas_LLLLLRRLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLRRLLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLRRLLLLL

theorem atlas_LLLLLRRLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLRRLLLRR
#print axioms AtlasBridge.atlas_LLLLLRRLRRLLLRR

theorem atlas_LLLLRRLLLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLLLL

theorem atlas_LLLLRRLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLLRR

theorem atlas_LLLLRRLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLRLR

theorem atlas_LLLLRRLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLRRL

theorem atlas_LLLLRRLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLRRLL

theorem atlas_LLLLRRLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLRRLLL

theorem atlas_LLLLRRLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLRRLLLLRRLRR

theorem atlas_LLLLRRLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLRRLLLL

theorem atlas_LLLLRRLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLLRRLLRR

theorem atlas_LLLLRRLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLRRLLLLL

theorem atlas_LLLLRRLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLRRLLLRR

theorem atlas_LLLRRLLLLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLLLLLL

theorem atlas_LLLRRLLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLLLLLLRR

theorem atlas_LLLRRLLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLRRLLLLLLLRRL

theorem atlas_LLLRRLLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLLRRLL

theorem atlas_LLLRRLLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLRRLLL

theorem atlas_LLLRRLLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLRRLLLLLRRLRR

theorem atlas_LLLRRLLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLRRLLLL

theorem atlas_LLLRRLLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLLRRLLRR

theorem atlas_LLLRRLLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLRRLLLLL

theorem atlas_LLLRRLLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLRRLLLRR

theorem atlas_LLLLLLLLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLLLLRR

theorem atlas_LLLLLLLLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLLLRLR

theorem atlas_LLLLLLLLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLLLLRRL

theorem atlas_LLLLLLLLLLLLRLLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLLRLLR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLLRLLR

theorem atlas_LLLLLLLLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLLRLRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLLLRLRL

theorem atlas_LLLLLLLLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLLLLLLRRLL

theorem atlas_LLLLLLLLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLLRRRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLLRRRR

theorem atlas_LLLLLLLLLLLRLLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRLLRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRLLRL

theorem atlas_LLLLLLLLLLLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRLRLL
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRLRLL

theorem atlas_LLLLLLLLLLLRLRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRLRRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRLRRR

theorem atlas_LLLLLLLLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRRLLL

theorem atlas_LLLLLLLLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRRLRR

theorem atlas_LLLLLLLLLLLRRRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRRRLR
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRRRLR

theorem atlas_LLLLLLLLLLLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLLRRRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLLRRRRL

theorem atlas_LLLLLLLLLLRLLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRLLRLL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRLLRLL

theorem atlas_LLLLLLLLLLRLRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRLRLLL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRLRLLL

theorem atlas_LLLLLLLLLLRLRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRLRLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLRLRLRR

theorem atlas_LLLLLLLLLLRLRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRLRRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRLRRRL

theorem atlas_LLLLLLLLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRLLLL

theorem atlas_LLLLLLLLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRLLRR

theorem atlas_LLLLLLLLLLRRLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRLRLR
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRLRLR

theorem atlas_LLLLLLLLLLRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRLRRL

theorem atlas_LLLLLLLLLLRRRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRRLRL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRRLRL

theorem atlas_LLLLLLLLLLRRRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRRRLL
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRRRLL

theorem atlas_LLLLLLLLLLRRRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLLRRRRRR
#print axioms AtlasBridge.atlas_LLLLLLLLLLRRRRRR

theorem atlas_LLLLLLLLLRLRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLRLLLL
#print axioms AtlasBridge.atlas_LLLLLLLLLRLRLLLL

theorem atlas_LLLLLLLLLRLRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLRLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLRLRLLRR

theorem atlas_LLLLLLLLLRLRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLRLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLRLRLRRL

theorem atlas_LLLLLLLLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLLLLL

theorem atlas_LLLLLLLLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLLLRR

theorem atlas_LLLLLLLLLRRLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLLRLR

theorem atlas_LLLLLLLLLRRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLLRRL

theorem atlas_LLLLLLLLLRRLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLRLRL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLRLRL

theorem atlas_LLLLLLLLLRRLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLRRLL

theorem atlas_LLLLLLLLLRRLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRLRRRR
#print axioms AtlasBridge.atlas_LLLLLLLLLRRLRRRR

theorem atlas_LLLLLLLLLRRRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRRRLLL
#print axioms AtlasBridge.atlas_LLLLLLLLLRRRRLLL

theorem atlas_LLLLLLLLLRRRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRRRLRR
#print axioms AtlasBridge.atlas_LLLLLLLLLRRRRLRR

theorem atlas_LLLLLLLLRLRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLRLLLLL
#print axioms AtlasBridge.atlas_LLLLLLLLRLRLLLLL

theorem atlas_LLLLLLLLRLRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLRLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLRLRLLLRR

theorem atlas_LLLLLLLLRLRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLRLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLRLRLLRRL

theorem atlas_LLLLLLLLRRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLLLLL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLLLLL

theorem atlas_LLLLLLLLRRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLLLRR

theorem atlas_LLLLLLLLRRLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLLRLR

theorem atlas_LLLLLLLLRRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLLRRL

theorem atlas_LLLLLLLLRRLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLRLRL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLRLRL

theorem atlas_LLLLLLLLRRLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLRRLL

theorem atlas_LLLLLLLLRRLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLLRRRR
#print axioms AtlasBridge.atlas_LLLLLLLLRRLLRRRR

theorem atlas_LLLLLLLLRRLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLLLRRLRRLLL

theorem atlas_LLLLLLLLRRLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLRRLRR
#print axioms AtlasBridge.atlas_LLLLLLLLRRLRRLRR

theorem atlas_LLLLLLLLRRRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRRRLLLL
#print axioms AtlasBridge.atlas_LLLLLLLLRRRRLLLL

theorem atlas_LLLLLLLLRRRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRRRLLRR
#print axioms AtlasBridge.atlas_LLLLLLLLRRRRLLRR

theorem atlas_LLLLLLLRLRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRLLLLLL
#print axioms AtlasBridge.atlas_LLLLLLLRLRLLLLLL

theorem atlas_LLLLLLLRLRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLRLRLLLLRR

theorem atlas_LLLLLLLRLRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLRLRLLLRRL

theorem atlas_LLLLLLLRRLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLLLLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLLLLL

theorem atlas_LLLLLLLRRLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLLLRR

theorem atlas_LLLLLLLRRLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLLRLR

theorem atlas_LLLLLLLRRLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLLRRL

theorem atlas_LLLLLLLRRLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLRLRL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLRLRL

theorem atlas_LLLLLLLRRLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLRRLL

theorem atlas_LLLLLLLRRLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLLRRRR
#print axioms AtlasBridge.atlas_LLLLLLLRRLLLRRRR

theorem atlas_LLLLLLLRRLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLLRRLLL

theorem atlas_LLLLLLLRRLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLLLRRLLRRLRR

theorem atlas_LLLLLLLRRLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLLLRRLRRLLLL

theorem atlas_LLLLLLLRRLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLRRLLRR
#print axioms AtlasBridge.atlas_LLLLLLLRRLRRLLRR

theorem atlas_LLLLLLLRRLRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLRRLRRL
#print axioms AtlasBridge.atlas_LLLLLLLRRLRRLRRL

theorem atlas_LLLLLLLRRRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRRRLLLLL
#print axioms AtlasBridge.atlas_LLLLLLLRRRRLLLLL

theorem atlas_LLLLLLLRRRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRRRLLLRR
#print axioms AtlasBridge.atlas_LLLLLLLRRRRLLLRR

theorem atlas_LLLLLLRRLLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLLLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLLLLL

theorem atlas_LLLLLLRRLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLLLRR

theorem atlas_LLLLLLRRLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLLRLR

theorem atlas_LLLLLLRRLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLLRRL

theorem atlas_LLLLLLRRLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLRLRL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLRLRL

theorem atlas_LLLLLLRRLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLRRLL

theorem atlas_LLLLLLRRLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLLRRRR
#print axioms AtlasBridge.atlas_LLLLLLRRLLLLRRRR

theorem atlas_LLLLLLRRLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLLRRLLL

theorem atlas_LLLLLLRRLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLLRRLLLRRLRR

theorem atlas_LLLLLLRRLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLLRRLLLL

theorem atlas_LLLLLLRRLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLLLRRLLRRLLRR

theorem atlas_LLLLLLRRLLRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLRRLRRL
#print axioms AtlasBridge.atlas_LLLLLLRRLLRRLRRL

theorem atlas_LLLLLLRRLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLRRLLLLL
#print axioms AtlasBridge.atlas_LLLLLLRRLRRLLLLL

theorem atlas_LLLLLLRRLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLRRLLLRR
#print axioms AtlasBridge.atlas_LLLLLLRRLRRLLLRR

theorem atlas_LLLLLLRRLRRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLRRLLRRL
#print axioms AtlasBridge.atlas_LLLLLLRRLRRLLRRL

theorem atlas_LLLLLRRLLLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLLLLL

theorem atlas_LLLLLRRLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLLLRR

theorem atlas_LLLLLRRLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLLRLR

theorem atlas_LLLLLRRLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLLRRL

theorem atlas_LLLLLRRLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLRLRL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLRLRL

theorem atlas_LLLLLRRLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLRRLL

theorem atlas_LLLLLRRLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLLRRRR
#print axioms AtlasBridge.atlas_LLLLLRRLLLLLRRRR

theorem atlas_LLLLLRRLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLLRRLLL

theorem atlas_LLLLLRRLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLLRRLLLLRRLRR

theorem atlas_LLLLLRRLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLLRRLLLL

theorem atlas_LLLLLRRLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLLRRLLLRRLLRR

theorem atlas_LLLLLRRLLLRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLRRLRRL
#print axioms AtlasBridge.atlas_LLLLLRRLLLRRLRRL

theorem atlas_LLLLLRRLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLLRRLLLLL

theorem atlas_LLLLLRRLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLLLRRLLRRLLLRR

theorem atlas_LLLLLRRLLRRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLRRLLRRL
#print axioms AtlasBridge.atlas_LLLLLRRLLRRLLRRL

theorem atlas_LLLLLRRLRRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLRRLLLLLL
#print axioms AtlasBridge.atlas_LLLLLRRLRRLLLLLL

theorem atlas_LLLLLRRLRRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLRRLLLLRR
#print axioms AtlasBridge.atlas_LLLLLRRLRRLLLLRR

theorem atlas_LLLLLRRLRRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLRRLLLRRL
#print axioms AtlasBridge.atlas_LLLLLRRLRRLLLRRL

theorem atlas_LLLLRRLLLLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLLLLL

theorem atlas_LLLLRRLLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLLLRR

theorem atlas_LLLLRRLLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLLRLR
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLLRLR

theorem atlas_LLLLRRLLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLLRRL

theorem atlas_LLLLRRLLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLRLRL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLRLRL

theorem atlas_LLLLRRLLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLRRLL

theorem atlas_LLLLRRLLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLLRRRR
#print axioms AtlasBridge.atlas_LLLLRRLLLLLLRRRR

theorem atlas_LLLLRRLLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLLRRLLL

theorem atlas_LLLLRRLLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLLRRLLLLLRRLRR

theorem atlas_LLLLRRLLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLLRRLLLL

theorem atlas_LLLLRRLLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLLLRRLLRR

theorem atlas_LLLLRRLLLLRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLRRLRRL
#print axioms AtlasBridge.atlas_LLLLRRLLLLRRLRRL

theorem atlas_LLLLRRLLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLLRRLLLLL

theorem atlas_LLLLRRLLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLLRRLLLRR

theorem atlas_LLLLRRLLLRRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLRRLLRRL
#print axioms AtlasBridge.atlas_LLLLRRLLLRRLLRRL

theorem atlas_LLLLRRLLRRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLRRLLLLLL
#print axioms AtlasBridge.atlas_LLLLRRLLRRLLLLLL

theorem atlas_LLLLRRLLRRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLRRLLLLRR
#print axioms AtlasBridge.atlas_LLLLRRLLRRLLLLRR

theorem atlas_LLLLRRLLRRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLRRLLLRRL
#print axioms AtlasBridge.atlas_LLLLRRLLRRLLLRRL

theorem atlas_LLLRRLLLLLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLLLLLLL

theorem atlas_LLLRRLLLLLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLLLLLLLRR

theorem atlas_LLLRRLLLLLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLLRRL
#print axioms AtlasBridge.atlas_LLLRRLLLLLLLLRRL

theorem atlas_LLLRRLLLLLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLRRLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLLLRRLL

theorem atlas_LLLRRLLLLLLRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLRRLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLLRRLLL

theorem atlas_LLLRRLLLLLLRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLRRLRR
#print axioms AtlasBridge.atlas_LLLRRLLLLLLRRLRR

theorem atlas_LLLRRLLLLLRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLRRLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLLRRLLLL

theorem atlas_LLLRRLLLLLRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLRRLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLLLRRLLRR

theorem atlas_LLLRRLLLLLRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLRRLRRL
#print axioms AtlasBridge.atlas_LLLRRLLLLLRRLRRL

theorem atlas_LLLRRLLLLRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLRRLLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLLRRLLLLL

theorem atlas_LLLRRLLLLRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLRRLLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLLRRLLLRR

theorem atlas_LLLRRLLLLRRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLRRLLRRL
#print axioms AtlasBridge.atlas_LLLRRLLLLRRLLRRL

theorem atlas_LLLRRLLLRRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLRRLLLLLL
#print axioms AtlasBridge.atlas_LLLRRLLLRRLLLLLL

theorem atlas_LLLRRLLLRRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLRRLLLLRR
#print axioms AtlasBridge.atlas_LLLRRLLLRRLLLLRR

theorem atlas_LLLRRLLLRRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLRRLLLRRL
#print axioms AtlasBridge.atlas_LLLRRLLLRRLLLRRL
end AtlasBridge
