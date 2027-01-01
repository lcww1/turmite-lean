import Masks
namespace Parity
def index (p d c h : Nat) := ((p*2+d)*3+c)*6+h
def cls (k : Nat) := if k == 0 then 0 else 2 - k%2
def diff (a : Tally) := (a.far + 4*a.c)%6

structure Rule where
  p : Nat
  d : Nat
  c : Nat
  h : Nat
  parts : List (Nat × Nat)

def Rule.supports (a : Rule) (t : Tally) : Bool :=
  a.p == t.cost && a.d == t.opp && a.c == t.c && a.h == diff t

def Rule.sound (a : Rule) : Bool :=
  (List.range 9).all fun p => decide (p+a.p > 8) ||
    (List.range 2).all fun d => decide (d+a.d > 1) ||
      (List.range 3).all fun c => (List.range 6).all fun h =>
        let i := index p d c h
        let j := index (p+a.p) (d+a.d) (cls (c+a.c)) ((h+a.h)%6)
        a.parts.any fun part => part.1.testBit i && i+part.2 == j+18

def Rule.covers (a : Rule) (src dest : Nat) : Bool :=
  a.parts.all fun part =>
    let x := src &&& part.1
    ((x <<< part.2) &&& (dest <<< 18)) == (x <<< part.2)

-- Masks by index displacement. Verified independently of generation.
def r0 : Rule := ⟨3,0,1,4,[(0x30c00c30030c00c30030c00c30030c00c30030c00c30030c00c3,136),(0x3cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c,130),(0xc00030000c00030000c00030000c00030000c00030000c0003000,124),(0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c000,118)]⟩
def r1 : Rule := ⟨2,0,0,0,[(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,90)]⟩
def r2 : Rule := ⟨2,0,1,4,[(0x30c00c30030c00c30030c00c30030c00c30030c00c30030c00c30030c00c3,100),(0x3cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c,94),(0xc00030000c00030000c00030000c00030000c00030000c00030000c0003000,88),(0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000,82)]⟩
def r3 : Rule := ⟨0,0,1,4,[(0x30c00c30030c00c30030c00c30030c00c30030c00c30030c00c30030c00c30030c00c30030c00c3,28),(0x3cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c,22),(0xc00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c0003000,16),(0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000,10)]⟩
def r4 : Rule := ⟨1,0,0,0,[(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,54)]⟩
def r5 : Rule := ⟨1,0,1,5,[(0x1040041001040041001040041001040041001040041001040041001040041001040041,65),(0x3ef80fbe03ef80fbe03ef80fbe03ef80fbe03ef80fbe03ef80fbe03ef80fbe03ef80fbe,59),(0x40001000040001000040001000040001000040001000040001000040001000040001000,53),(0xf8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000,47)]⟩
def r6 : Rule := ⟨3,0,0,1,[(0x7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df,127),(0x820820820820820820820820820820820820820820820820820820,121)]⟩
def r7 : Rule := ⟨2,0,0,2,[(0x3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf3cf,92),(0xc30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30,86)]⟩
def r8 : Rule := ⟨2,0,1,0,[(0x3ffc0fff03ffc0fff03ffc0fff03ffc0fff03ffc0fff03ffc0fff03ffc0fff,96),(0xfc003f000fc003f000fc003f000fc003f000fc003f000fc003f000fc003f000,84)]⟩
def r9 : Rule := ⟨0,0,0,1,[(0x7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df,19),(0x820820820820820820820820820820820820820820820820820820820820820820820820820820820,13)]⟩
def r10 : Rule := ⟨4,0,0,0,[(0xfffffffffffffffffffffffffffffffffffffffffffff,162)]⟩
def r11 : Rule := ⟨0,1,0,0,[(0x3ffff00003ffff00003ffff00003ffff00003ffff00003ffff00003ffff00003ffff00003ffff,36)]⟩
def r12 : Rule := ⟨1,0,1,4,[(0x30c00c30030c00c30030c00c30030c00c30030c00c30030c00c30030c00c30030c00c3,64),(0x3cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c,58),(0xc00030000c00030000c00030000c00030000c00030000c00030000c00030000c0003000,52),(0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000,46)]⟩
def r13 : Rule := ⟨3,0,0,0,[(0xffffffffffffffffffffffffffffffffffffffffffffffffffffff,126)]⟩
def r14 : Rule := ⟨3,0,1,5,[(0x1040041001040041001040041001040041001040041001040041,137),(0x3ef80fbe03ef80fbe03ef80fbe03ef80fbe03ef80fbe03ef80fbe,131),(0x40001000040001000040001000040001000040001000040001000,125),(0xf8003e000f8003e000f8003e000f8003e000f8003e000f8003e000,119)]⟩
def r15 : Rule := ⟨2,0,0,1,[(0x7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df,91),(0x820820820820820820820820820820820820820820820820820820820820820,85)]⟩
def r16 : Rule := ⟨4,0,1,4,[(0x30c00c30030c00c30030c00c30030c00c30030c00c3,172),(0x3cf00f3c03cf00f3c03cf00f3c03cf00f3c03cf00f3c,166),(0xc00030000c00030000c00030000c00030000c0003000,160),(0xf0003c000f0003c000f0003c000f0003c000f0003c000,154)]⟩
def r17 : Rule := ⟨0,0,0,0,[(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,18)]⟩
def r18 : Rule := ⟨2,0,1,5,[(0x1040041001040041001040041001040041001040041001040041001040041,101),(0x3ef80fbe03ef80fbe03ef80fbe03ef80fbe03ef80fbe03ef80fbe03ef80fbe,95),(0x40001000040001000040001000040001000040001000040001000040001000,89),(0xf8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000,83)]⟩
def r19 : Rule := ⟨1,0,0,1,[(0x7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df7df,55),(0x820820820820820820820820820820820820820820820820820820820820820820820820,49)]⟩
def ruleAt (j : Nat) : Rule :=
  if j == 82 then r0 else
  if j == 48 then r1 else
  if j == 58 then r2 else
  if j == 10 then r3 else
  if j == 24 then r4 else
  if j == 35 then r5 else
  if j == 73 then r6 else
  if j == 50 then r7 else
  if j == 54 then r8 else
  if j == 1 then r9 else
  if j == 96 then r10 else
  if j == 12 then r11 else
  if j == 34 then r12 else
  if j == 72 then r13 else
  if j == 83 then r14 else
  if j == 49 then r15 else
  if j == 106 then r16 else
  if j == 0 then r17 else
  if j == 59 then r18 else
  r19

def ruleFor (t : Tally) := ruleAt (((t.cost*2+t.opp)*2+t.c)*6+diff t)
def checkEdge (m : Nat) (i : Nat) :=
  let e := group m i
  let r := ruleFor e.t
  e.done && valid e.m && decide (account m e.m e.t) &&
    r.supports e.t && r.covers (row m) (row e.m)

def checkRow (m : Nat) := !valid m || entries.all (checkEdge m)
end Parity
