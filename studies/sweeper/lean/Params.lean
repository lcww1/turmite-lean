import Replay
namespace Sweeper.Memory.Back
open Shape Band
def firstWord (q : Nat) := opening q ++ descent dropTile 0 9
def floorWord (q : Nat) := descent dropTile (-18) 9 ++ bottomWord q ++ ascent riseTile (-18) 9
def lastWord (q : Nat) := ascent riseTile 0 9 ++ closing q
def rowP (z : Int) : List Site := [(-1,z),(0,z),(1,z),(2,z)]
def rowR (z : Int) : List Site := [(1,z),(2,z)]
def rowL (z : Int) : List Site := [(-2,z),(-1,z)]
def rowM (z : Int) : List Site := rowL z ++ rowR z
def downPre := rowP 0 ++ rowR 1 ++ rowR 2
def downPost := rowM 0 ++ rowM 1 ++ rowP 2
def upPre := rowM 0 ++ rowM 1
def upPost := rowL 0 ++ rowL 1
def aSpec : Setup := ⟨top,-31,18,-3,40,40,19,15⟩
def dSpec (i p : Int) : Setup := ⟨mid,0,2,i-43,p,24,19,15⟩
def bSpec (i p : Int) : Setup := ⟨bottom,-18,19,i-144,p,24,40,40⟩
def uSpec (i p : Int) : Setup := ⟨mid,0,1,i-39,p,24,17,19⟩
def cSpec : Setup := ⟨top,-31,17,1,40,40,17,19⟩
end Sweeper.Memory.Back
