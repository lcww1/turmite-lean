import Catalogue
namespace Twelve

def rooms := expand blockRooms roomBlocks
def pairs := expand blockPairs pairBlocks

theorem roomBound (x : Row) (hx : x ∈ rooms) :
    999245 * (mixed x : Int) ≤ sum x := by
  obtain ⟨n,h,m⟩ := included hx
  exact checkSound (P := fun a => 999245 * (mixed a : Int) ≤ sum a)
    (f := roomTest) (read := four) (base := 100000000000000000000000000000000)
    (fun _ t => of_decide_eq_true t) 100 n h x m

theorem pairBound (x : Row) (hx : x ∈ pairs) : sum x ≤ 0 := by
  obtain ⟨n,h,m⟩ := included hx
  exact checkSound (P := fun a => sum a ≤ 0) (f := pairTest)
    (read := two) (base := 10000000000000000)
    (fun _ t => of_decide_eq_true t) 100 n h x m
end Twelve
