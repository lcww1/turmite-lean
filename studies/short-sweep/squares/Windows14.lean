import Window
import Samples14

/-!
# Every extent change for LLLRLLLLLLLLLR from block 1

Window i lasts from the first point of face i until the first point
of the next face, excluding the latter. The order is N, E, S, W twice.
-/
namespace StripMotion.Short14
open StripGeometry

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def gate0 : Duration := fun _ _ => 0
def point0 := s0
def point8 := s17
theorem zero_gate : band.segment (.fixed NW) point0 point0 0=true := by decide +kernel
theorem start_gate :
    Checked layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      NW (Packed.inflate frame point0) gate0 := band.checked fits zero_gate

def point1 : Packed := ⟨⟨(11,6),(1,0)⟩,0x303000003030000030300000303000003030000000000000000040704040707040407070404070704040707040403000000000004090808080808080808080808080808080809070300000000000408090808080808080808080808080808090804000000000000010408090808080808080808080808080908040104030000000000040808090808080808080808080809080401050703000000000307080808090808080808080808090804010508040000000000030708080808090808080808080908040105080804000000000000040808080808090c0c0c0c0c0b04010508080807030000000000040808080808080d1a1a16140802050808080807030000000003070808080808080d1f3b30170e06080808080804000000000003070808080808080e1a3730151109080808080804000000000000040808080808080f171918160e08090808080807030000000000040808080808090d0f0f0e100b04070808080807030000000003070808080809080809090808060407080808080400000000000307080808090808080808080808080809080808040000000000000408080908080808080808080808080809080807030000000000040809080808080808080808080808080809080703000000000307090808080808080808080808080808080809060200000000030404040407070404070707070404070704040706020000000000000000000303000003030303000003030000030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def point2 : Packed := ⟨⟨(9,-11),(0,-1)⟩,0x303000003030000030300000303000003030000000000000000040704040707040407070404070704040707040403000000000004090808080808080808080808080808080809070300000000030708090808080808080808080808080808090804000000000003070808090808080808080808080808080908040104030000000004080808090808080808080808080809080401050703000000000408080808090808080808080808090804010508040000000003070808080808090808080808080908040105080804000000000307080808080808090c0c0c0c0c0b04010508080807030000000004080808080808080d1a1a16140802050808080807030000000004080808080808080d1f3b30170e06080808080804000000000307080808080808080e1a3730151109080808080804000000000307080808080808080f171918160e08090808080807030000000004080808080808090d0f0f0e100b04070808080807030000000004080808080809080809090808060407080808080400000000030708080808090808080808080808080809080808040000000003070808080908080808080808080808080809080807030000000004080809080808080808080808080808080809080703000000000408090808080808080808080808080808080809060200000003070504040407070404070707070404070704040706020000000304010000000303000003030303000003030000030300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def point3 : Packed := ⟨⟨(-12,-9),(-1,0)⟩,0x303000003030000030300000303000003030000000000000000040704040707040407070404070704040707040403000000000004090808080808080808080808080808080809070300000000030708090808080808080808080808080808090804000000000003070808090808080808080808080808080908040104030000000004080808090808080808080808080809080401050703000000000408080808090808080808080808090804010508040000000003070808080808090808080808080908040105080804000000000307080808080808090c0c0c0c0c0b04010508080807030000000004080808080808080d1a1a16140802050808080807030000000004080808080808080d1f3b30170e06080808080804000000000307080808080808080e1a3730151109080808080804000000000307080808080808080f171918160e08090808080807030000000004080808080808090d0f0f0e100b04070808080807030000000004080808080809080809090808060407080808080400000000030708080808090808080808080808080809080808040000000003070808080908080808080808080808080809080807030000000004080809080808080808080808080808080809080703000000000408090808080808080808080808080808080809060200000003070908080808080808080808080808080808080807030000000307070707040407070404040407070404070704040704000000000303030300000303000000000303000003030000030300000000000000000000000000000000000000000000000000000000⟩
def point4 : Packed := ⟨⟨(-9,11),(0,1)⟩,0x303000003030000030300000303000003030001040300000000040704040707040407070404070704040707040507030000000004090808080808080808080808080808080809080400000000030708090808080808080808080808080808090804010403000003070808090808080808080808080808080908040105070300000004080808090808080808080808080809080401050804000000000408080808090808080808080808090804010508080400000003070808080808090808080808080908040105080808070300000307080808080808090c0c0c0c0c0b04010508080808070300000004080808080808080d1a1a16140802050808080808040000000004080808080808080d1f3b30170e06080808080808040000000307080808080808080e1a3730151109080808080808070300000307080808080808080f171918160e08090808080808070300000004080808080808090d0f0f0e100b04070808080808040000000004080808080809080809090808060407080808080804000000030708080808090808080808080808080809080808080703000003070808080908080808080808080808080809080808070300000004080809080808080808080808080808080809080804000000000408090808080808080808080808080808080809080400000003070908080808080808080808080808080808080809050100000307070707040407070404040407070404070704040705010000000303030300000303000000000303000003030000030300000000000000000000000000000000000000000000000000000000⟩
def point5 : Packed := ⟨⟨(12,9),(1,0)⟩,0x303000003030000030300000303000003030000030300000000040704040707040407070404070704040707040407070300000001050808080808080808080808080808080808080907030000000004090808080808080808080808080808080809080400000000030708090808080808080808080808080808090804010403000003070808090808080808080808080808080908040105070300000004080808090808080808080808080809080401050804000000000408080808090808080808080808090804010508080400000003070808080808090808080808080908040105080808070300000307080808080808090c0c0c0c0c0b04010508080808070300000004080808080808080d1a1a16140802050808080808040000000004080808080808080d1f3b30170e06080808080808040000000307080808080808080e1a3730151109080808080808070300000307080808080808080f171918160e08090808080808070300000004080808080808090d0f0f0e100b04070808080808040000000004080808080809080809090808060407080808080804000000030708080808090808080808080808080809080808080703000003070808080908080808080808080808080809080808070300000004080809080808080808080808080808080809080804000000000408090808080808080808080808080808080809080400000003070908080808080808080808080808080808080809050100000307070707040407070404040407070404070704040705010000000303030300000303000000000303000003030000030300000000000000000000000000000000000000000000000000000000⟩
def point6 : Packed := ⟨⟨(6,-12),(0,-1)⟩,0x303000003030000030300000303000003030000030300000003070704040707040407070404070704040707040407070300000307090808080808080808080808080808080808080907030000000408090808080808080808080808080808080809080400000000040808090808080808080808080808080808090804010403000307080808090808080808080808080808080908040105070300030708080808090808080808080808080809080401050804000000040808080808090808080808080808090804010508080400000004080808080808090808080808080908040105080808070300030708080808080808090c0c0c0c0c0b04010508080808070300030708080808080808080d1a1a16140802050808080808040000000408080808080808080d1f3b30170e06080808080808040000000408080808080808080e1a3730151109080808080808070300030708080808080808080f171918160e08090808080808070300030708080808080808090d0f0f0e100b04070808080808040000000408080808080809080809090808060407080808080804000000040808080808090808080808080808080809080808080703000307080808080908080808080808080808080809080808070300030708080809080808080808080808080808080809080804000000040808090808080808080808080808080808080809080400000004080908080808080808080808080808080808080809050100030709080808040407070404040407070404070704040705010003040404040401000303000000000303000003030000030300000000000000000000000000000000000000000000000000000000⟩
def point7 : Packed := ⟨⟨(-13,-10),(-1,0)⟩,0x303000003030000030300000303000003030000030300000003070704040707040407070404070704040707040407070300000307090808080808080808080808080808080808080907030000000408090808080808080808080808080808080809080400000000040808090808080808080808080808080808090804010403000307080808090808080808080808080808080908040105070300030708080808090808080808080808080809080401050804000000040808080808090808080808080808090804010508080400000004080808080808090808080808080908040105080808070300030708080808080808090c0c0c0c0c0b04010508080808070300030708080808080808080d1a1a16140802050808080808040000000408080808080808080d1f3b30170e06080808080808040000000408080808080808080e1a3730151109080808080808070300030708080808080808080f171918160e08090808080808070300030708080808080808090d0f0f0e100b04070808080808040000000408080808080809080809090808060407080808080804000000040808080808090808080808080808080809080808080703000307080808080908080808080808080808080809080808070300030708080809080808080808080808080808080809080804000000040808090808080808080808080808080808080809080400000004080908080808080808080808080808080808080809050100030709080808080808080808080808080808080808080806020003040404040707040407070707040407070404070704040704000000000000030300000303030300000303000003030000030300⟩

def rect0 : Box := ⟨-11,10,-10,10⟩
def mask0 := band.tight rect0
theorem okay0 : ∀ i,i≤mask0.high → actual.cyclic i=mask0.v i := fits

def gate1 : Duration := fun a b => gate0 a b + 61 + (a+1)*32 + 52
theorem gate1_time (i : Nat) : gate1 i i=145+32*i := by
  unfold gate1
  unfold gate0
  omega

theorem depart0 : mask0.segment (.fixed NW) point0 s1 61=true := by decide +kernel
theorem strip0 : mask0.segment (.horizontal true true) s1 s2 32=true := by decide +kernel
theorem arrive0 : mask0.segment (.fixed ⟨true,true⟩) s2 point1 52=true := by decide +kernel
theorem cover0 :
    Checked layout mask0.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      ⟨true,true⟩ (Packed.inflate frame point1) gate1 := by
  have check := (Checked.seq (Checked.seq (Checked.seq (mask0.checked okay0 (q:=.fixed NW) (s:=point0) (t:=point0) (n:=0) (by decide +kernel)) (mask0.checked okay0 depart0)) (mask0.checked okay0 strip0)) (mask0.checked okay0 arrive0))
  exact check

theorem reached1 :
    Checked layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      ⟨true,true⟩ (Packed.inflate frame point1) gate1 :=
  Checked.weaken (band.loosen (r:=rect0)) cover0


def rect1 : Box := ⟨-11,11,-10,10⟩
def mask1 := band.tight rect1
theorem okay1 : ∀ i,i≤mask1.high → actual.cyclic i=mask1.v i := fits

def gate2 : Duration := fun a b => gate1 a b + 29 + (b+1)*32 + 80
theorem gate2_time (i : Nat) : gate2 i i=286+64*i := by
  unfold gate2
  rw [gate1_time]
  omega

theorem depart1 : mask1.segment (.fixed ⟨true,true⟩) point1 s3 29=true := by decide +kernel
theorem strip1 : mask1.segment (.vertical true false) s3 s4 32=true := by decide +kernel
theorem arrive1 : mask1.segment (.fixed SE) s4 point2 80=true := by decide +kernel
theorem nest1 : ∀ z,mask0.P z → mask1.P z :=
  band.nest (r:=rect0) (s:=rect1) (by
    intro z hz
    simp only [Box.Inside,rect0,rect1] at hz ⊢
    omega)
theorem cover1 :
    Checked layout mask1.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      SE (Packed.inflate frame point2) gate2 := by
  have check := (Checked.seq (Checked.seq (Checked.seq (Checked.weaken nest1 cover0) (mask1.checked okay1 depart1)) (mask1.checked okay1 strip1)) (mask1.checked okay1 arrive1))
  exact check

theorem reached2 :
    Checked layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      SE (Packed.inflate frame point2) gate2 :=
  Checked.weaken (band.loosen (r:=rect1)) cover1


def rect2 : Box := ⟨-11,11,-11,10⟩
def mask2 := band.tight rect2
theorem okay2 : ∀ i,i≤mask2.high → actual.cyclic i=mask2.v i := fits

def gate3 : Duration := fun a b => gate2 a b + 93 + (a+1)*32 + 48
theorem gate3_time (i : Nat) : gate3 i i=459+96*i := by
  unfold gate3
  rw [gate2_time]
  omega

theorem depart2 : mask2.segment (.fixed SE) point2 s5 93=true := by decide +kernel
theorem strip2 : mask2.segment (.horizontal false false) s5 s6 32=true := by decide +kernel
theorem arrive2 : mask2.segment (.fixed ⟨false,false⟩) s6 point3 48=true := by decide +kernel
theorem nest2 : ∀ z,mask1.P z → mask2.P z :=
  band.nest (r:=rect1) (s:=rect2) (by
    intro z hz
    simp only [Box.Inside,rect1,rect2] at hz ⊢
    omega)
theorem cover2 :
    Checked layout mask2.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      ⟨false,false⟩ (Packed.inflate frame point3) gate3 := by
  have check := (Checked.seq (Checked.seq (Checked.seq (Checked.weaken nest2 cover1) (mask2.checked okay2 depart2)) (mask2.checked okay2 strip2)) (mask2.checked okay2 arrive2))
  exact check

theorem reached3 :
    Checked layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      ⟨false,false⟩ (Packed.inflate frame point3) gate3 :=
  Checked.weaken (band.loosen (r:=rect2)) cover2


def rect3 : Box := ⟨-12,11,-11,10⟩
def mask3 := band.tight rect3
theorem okay3 : ∀ i,i≤mask3.high → actual.cyclic i=mask3.v i := fits

def gate4 : Duration := fun a b => gate3 a b + 45 + (b+1)*32 + 66
theorem gate4_time (i : Nat) : gate4 i i=602+128*i := by
  unfold gate4
  rw [gate3_time]
  omega

theorem depart3 : mask3.segment (.fixed ⟨false,false⟩) point3 s7 45=true := by decide +kernel
theorem strip3 : mask3.segment (.vertical false true) s7 s8 32=true := by decide +kernel
theorem arrive3 : mask3.segment (.fixed NW) s8 point4 66=true := by decide +kernel
theorem nest3 : ∀ z,mask2.P z → mask3.P z :=
  band.nest (r:=rect2) (s:=rect3) (by
    intro z hz
    simp only [Box.Inside,rect2,rect3] at hz ⊢
    omega)
theorem cover3 :
    Checked layout mask3.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      NW (Packed.inflate frame point4) gate4 := by
  have check := (Checked.seq (Checked.seq (Checked.seq (Checked.weaken nest3 cover2) (mask3.checked okay3 depart3)) (mask3.checked okay3 strip3)) (mask3.checked okay3 arrive3))
  exact check

theorem reached4 :
    Checked layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      NW (Packed.inflate frame point4) gate4 :=
  Checked.weaken (band.loosen (r:=rect3)) cover3


def rect4 : Box := ⟨-12,11,-11,11⟩
def mask4 := band.tight rect4
theorem okay4 : ∀ i,i≤mask4.high → actual.cyclic i=mask4.v i := fits

def gate5 : Duration := fun a b => gate4 a b + 91 + (a+1)*32 + 50
theorem gate5_time (i : Nat) : gate5 i i=775+160*i := by
  unfold gate5
  rw [gate4_time]
  omega

theorem depart4 : mask4.segment (.fixed NW) point4 s9 91=true := by decide +kernel
theorem strip4 : mask4.segment (.horizontal true true) s9 s10 32=true := by decide +kernel
theorem arrive4 : mask4.segment (.fixed ⟨true,true⟩) s10 point5 50=true := by decide +kernel
theorem nest4 : ∀ z,mask3.P z → mask4.P z :=
  band.nest (r:=rect3) (s:=rect4) (by
    intro z hz
    simp only [Box.Inside,rect3,rect4] at hz ⊢
    omega)
theorem cover4 :
    Checked layout mask4.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      ⟨true,true⟩ (Packed.inflate frame point5) gate5 := by
  have check := (Checked.seq (Checked.seq (Checked.seq (Checked.weaken nest4 cover3) (mask4.checked okay4 depart4)) (mask4.checked okay4 strip4)) (mask4.checked okay4 arrive4))
  exact check

theorem reached5 :
    Checked layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      ⟨true,true⟩ (Packed.inflate frame point5) gate5 :=
  Checked.weaken (band.loosen (r:=rect4)) cover4


def rect5 : Box := ⟨-12,12,-11,11⟩
def mask5 := band.tight rect5
theorem okay5 : ∀ i,i≤mask5.high → actual.cyclic i=mask5.v i := fits

def gate6 : Duration := fun a b => gate5 a b + 59 + (b+1)*32 + 90
theorem gate6_time (i : Nat) : gate6 i i=956+192*i := by
  unfold gate6
  rw [gate5_time]
  omega

theorem depart5 : mask5.segment (.fixed ⟨true,true⟩) point5 s11 59=true := by decide +kernel
theorem strip5 : mask5.segment (.vertical true false) s11 s12 32=true := by decide +kernel
theorem arrive5 : mask5.segment (.fixed SE) s12 point6 90=true := by decide +kernel
theorem nest5 : ∀ z,mask4.P z → mask5.P z :=
  band.nest (r:=rect4) (s:=rect5) (by
    intro z hz
    simp only [Box.Inside,rect4,rect5] at hz ⊢
    omega)
theorem cover5 :
    Checked layout mask5.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      SE (Packed.inflate frame point6) gate6 := by
  have check := (Checked.seq (Checked.seq (Checked.seq (Checked.weaken nest5 cover4) (mask5.checked okay5 depart5)) (mask5.checked okay5 strip5)) (mask5.checked okay5 arrive5))
  exact check

theorem reached6 :
    Checked layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      SE (Packed.inflate frame point6) gate6 :=
  Checked.weaken (band.loosen (r:=rect5)) cover5


def rect6 : Box := ⟨-12,12,-12,11⟩
def mask6 := band.tight rect6
theorem okay6 : ∀ i,i≤mask6.high → actual.cyclic i=mask6.v i := fits

def gate7 : Duration := fun a b => gate6 a b + 87 + (a+1)*32 + 50
theorem gate7_time (i : Nat) : gate7 i i=1125+224*i := by
  unfold gate7
  rw [gate6_time]
  omega

theorem depart6 : mask6.segment (.fixed SE) point6 s13 87=true := by decide +kernel
theorem strip6 : mask6.segment (.horizontal false false) s13 s14 32=true := by decide +kernel
theorem arrive6 : mask6.segment (.fixed ⟨false,false⟩) s14 point7 50=true := by decide +kernel
theorem nest6 : ∀ z,mask5.P z → mask6.P z :=
  band.nest (r:=rect5) (s:=rect6) (by
    intro z hz
    simp only [Box.Inside,rect5,rect6] at hz ⊢
    omega)
theorem cover6 :
    Checked layout mask6.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      ⟨false,false⟩ (Packed.inflate frame point7) gate7 := by
  have check := (Checked.seq (Checked.seq (Checked.seq (Checked.weaken nest6 cover5) (mask6.checked okay6 depart6)) (mask6.checked okay6 strip6)) (mask6.checked okay6 arrive6))
  exact check

theorem reached7 :
    Checked layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      ⟨false,false⟩ (Packed.inflate frame point7) gate7 :=
  Checked.weaken (band.loosen (r:=rect6)) cover6


def rect7 : Box := ⟨-13,12,-12,11⟩
def mask7 := band.tight rect7
theorem okay7 : ∀ i,i≤mask7.high → actual.cyclic i=mask7.v i := fits

def gate8 : Duration := fun a b => gate7 a b + 79 + (b+1)*32 + 72
theorem gate8_time (i : Nat) : gate8 i i=1308+256*i := by
  unfold gate8
  rw [gate7_time]
  omega

theorem depart7 : mask7.segment (.fixed ⟨false,false⟩) point7 s15 79=true := by decide +kernel
theorem strip7 : mask7.segment (.vertical false true) s15 s16 32=true := by decide +kernel
theorem arrive7 : mask7.segment (.fixed NW) s16 point8 72=true := by decide +kernel
theorem nest7 : ∀ z,mask6.P z → mask7.P z :=
  band.nest (r:=rect6) (s:=rect7) (by
    intro z hz
    simp only [Box.Inside,rect6,rect7] at hz ⊢
    omega)
theorem cover7 :
    Checked layout mask7.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      NW (Packed.inflate frame point8) gate8 := by
  have check := (Checked.seq (Checked.seq (Checked.seq (Checked.weaken nest7 cover6) (mask7.checked okay7 depart7)) (mask7.checked okay7 strip7)) (mask7.checked okay7 arrive7))
  exact check

theorem reached8 :
    Checked layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      NW (Packed.inflate frame point8) gate8 :=
  Checked.weaken (band.loosen (r:=rect7)) cover7

theorem window0 (k t : Nat)
    (lo : 3232+(Certificate.ticks 1308 (k+1)+(0+0*(k+1)))≤t)
    (hi : t<3232+(Certificate.ticks 1308 (k+1)+(145+32*(k+1)))) :
    Extent (pathOf actual) t (rect0.widen (span 2 (k+1))) := by
  have sub : ∀ z,mask0.P z → (witness fits).P z ∧ rect0.Inside z :=
    fun _ hz => band.tight_of hz
  refine ⟨(witness fits).window arrived rfl (by decide : 128≤1308) duration sub
    cover0 (j:=k) ?_ ?_,?_,?_,?_,?_⟩
  · intro z hz
    change ¬layout.Beyond k k 5 z at hz
    simp only [Plan.Beyond,layout,span] at hz
    simp only [Box.Inside,Box.widen,layout,rect0,span]
    omega
  · rw [gate1_time]
    exact hi
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached7 Prod.fst k ?_ ?_
    · rw [gate7_time]
      rw [Certificate.ticks_next (by decide : 128≤1308)] at lo
      omega
    · change (Pose.shift ⟨(-13,-10),(-1,0)⟩
        (Corner.shift ⟨false,false⟩ layout k k)).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect0] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached5 Prod.fst k ?_ ?_
    · rw [gate5_time]
      rw [Certificate.ticks_next (by decide : 128≤1308)] at lo
      omega
    · change (Pose.shift ⟨(12,9),(1,0)⟩
        (Corner.shift ⟨true,true⟩ layout k k)).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect0] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached6 Prod.snd k ?_ ?_
    · rw [gate6_time]
      rw [Certificate.ticks_next (by decide : 128≤1308)] at lo
      omega
    · change (Pose.shift ⟨(6,-12),(0,-1)⟩
        (Corner.shift SE layout k k)).loc.2=_
      simp [Pose.shift,SE,Corner.shift,layout,signed,span,add,Box.widen,rect0] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      start_gate Prod.snd (k+1) ?_ ?_
    · unfold gate0
      omega
    · change (Pose.shift ⟨(-6,10),(0,1)⟩
        (Corner.shift NW layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,NW,Corner.shift,layout,signed,span,add,Box.widen,rect0] <;> omega

theorem window1 (k t : Nat)
    (lo : 3232+(Certificate.ticks 1308 (k+1)+(145+32*(k+1)))≤t)
    (hi : t<3232+(Certificate.ticks 1308 (k+1)+(286+64*(k+1)))) :
    Extent (pathOf actual) t (rect1.widen (span 2 (k+1))) := by
  have sub : ∀ z,mask1.P z → (witness fits).P z ∧ rect1.Inside z :=
    fun _ hz => band.tight_of hz
  refine ⟨(witness fits).window arrived rfl (by decide : 128≤1308) duration sub
    cover1 (j:=k) ?_ ?_,?_,?_,?_,?_⟩
  · intro z hz
    change ¬layout.Beyond k k 5 z at hz
    simp only [Plan.Beyond,layout,span] at hz
    simp only [Box.Inside,Box.widen,layout,rect1,span]
    omega
  · rw [gate2_time]
    exact hi
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached7 Prod.fst k ?_ ?_
    · rw [gate7_time]
      rw [Certificate.ticks_next (by decide : 128≤1308)] at lo
      omega
    · change (Pose.shift ⟨(-13,-10),(-1,0)⟩
        (Corner.shift ⟨false,false⟩ layout k k)).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect1] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached1 Prod.fst (k+1) ?_ ?_
    · rw [gate1_time]
      omega
    · change (Pose.shift ⟨(11,6),(1,0)⟩
        (Corner.shift ⟨true,true⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect1] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached6 Prod.snd k ?_ ?_
    · rw [gate6_time]
      rw [Certificate.ticks_next (by decide : 128≤1308)] at lo
      omega
    · change (Pose.shift ⟨(6,-12),(0,-1)⟩
        (Corner.shift SE layout k k)).loc.2=_
      simp [Pose.shift,SE,Corner.shift,layout,signed,span,add,Box.widen,rect1] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      start_gate Prod.snd (k+1) ?_ ?_
    · unfold gate0
      omega
    · change (Pose.shift ⟨(-6,10),(0,1)⟩
        (Corner.shift NW layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,NW,Corner.shift,layout,signed,span,add,Box.widen,rect1] <;> omega

theorem window2 (k t : Nat)
    (lo : 3232+(Certificate.ticks 1308 (k+1)+(286+64*(k+1)))≤t)
    (hi : t<3232+(Certificate.ticks 1308 (k+1)+(459+96*(k+1)))) :
    Extent (pathOf actual) t (rect2.widen (span 2 (k+1))) := by
  have sub : ∀ z,mask2.P z → (witness fits).P z ∧ rect2.Inside z :=
    fun _ hz => band.tight_of hz
  refine ⟨(witness fits).window arrived rfl (by decide : 128≤1308) duration sub
    cover2 (j:=k) ?_ ?_,?_,?_,?_,?_⟩
  · intro z hz
    change ¬layout.Beyond k k 5 z at hz
    simp only [Plan.Beyond,layout,span] at hz
    simp only [Box.Inside,Box.widen,layout,rect2,span]
    omega
  · rw [gate3_time]
    exact hi
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached7 Prod.fst k ?_ ?_
    · rw [gate7_time]
      rw [Certificate.ticks_next (by decide : 128≤1308)] at lo
      omega
    · change (Pose.shift ⟨(-13,-10),(-1,0)⟩
        (Corner.shift ⟨false,false⟩ layout k k)).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect2] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached1 Prod.fst (k+1) ?_ ?_
    · rw [gate1_time]
      omega
    · change (Pose.shift ⟨(11,6),(1,0)⟩
        (Corner.shift ⟨true,true⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect2] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached2 Prod.snd (k+1) ?_ ?_
    · rw [gate2_time]
      omega
    · change (Pose.shift ⟨(9,-11),(0,-1)⟩
        (Corner.shift SE layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,SE,Corner.shift,layout,signed,span,add,Box.widen,rect2] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      start_gate Prod.snd (k+1) ?_ ?_
    · unfold gate0
      omega
    · change (Pose.shift ⟨(-6,10),(0,1)⟩
        (Corner.shift NW layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,NW,Corner.shift,layout,signed,span,add,Box.widen,rect2] <;> omega

theorem window3 (k t : Nat)
    (lo : 3232+(Certificate.ticks 1308 (k+1)+(459+96*(k+1)))≤t)
    (hi : t<3232+(Certificate.ticks 1308 (k+1)+(602+128*(k+1)))) :
    Extent (pathOf actual) t (rect3.widen (span 2 (k+1))) := by
  have sub : ∀ z,mask3.P z → (witness fits).P z ∧ rect3.Inside z :=
    fun _ hz => band.tight_of hz
  refine ⟨(witness fits).window arrived rfl (by decide : 128≤1308) duration sub
    cover3 (j:=k) ?_ ?_,?_,?_,?_,?_⟩
  · intro z hz
    change ¬layout.Beyond k k 5 z at hz
    simp only [Plan.Beyond,layout,span] at hz
    simp only [Box.Inside,Box.widen,layout,rect3,span]
    omega
  · rw [gate4_time]
    exact hi
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached3 Prod.fst (k+1) ?_ ?_
    · rw [gate3_time]
      omega
    · change (Pose.shift ⟨(-12,-9),(-1,0)⟩
        (Corner.shift ⟨false,false⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect3] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached1 Prod.fst (k+1) ?_ ?_
    · rw [gate1_time]
      omega
    · change (Pose.shift ⟨(11,6),(1,0)⟩
        (Corner.shift ⟨true,true⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect3] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached2 Prod.snd (k+1) ?_ ?_
    · rw [gate2_time]
      omega
    · change (Pose.shift ⟨(9,-11),(0,-1)⟩
        (Corner.shift SE layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,SE,Corner.shift,layout,signed,span,add,Box.widen,rect3] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      start_gate Prod.snd (k+1) ?_ ?_
    · unfold gate0
      omega
    · change (Pose.shift ⟨(-6,10),(0,1)⟩
        (Corner.shift NW layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,NW,Corner.shift,layout,signed,span,add,Box.widen,rect3] <;> omega

theorem window4 (k t : Nat)
    (lo : 3232+(Certificate.ticks 1308 (k+1)+(602+128*(k+1)))≤t)
    (hi : t<3232+(Certificate.ticks 1308 (k+1)+(775+160*(k+1)))) :
    Extent (pathOf actual) t (rect4.widen (span 2 (k+1))) := by
  have sub : ∀ z,mask4.P z → (witness fits).P z ∧ rect4.Inside z :=
    fun _ hz => band.tight_of hz
  refine ⟨(witness fits).window arrived rfl (by decide : 128≤1308) duration sub
    cover4 (j:=k) ?_ ?_,?_,?_,?_,?_⟩
  · intro z hz
    change ¬layout.Beyond k k 5 z at hz
    simp only [Plan.Beyond,layout,span] at hz
    simp only [Box.Inside,Box.widen,layout,rect4,span]
    omega
  · rw [gate5_time]
    exact hi
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached3 Prod.fst (k+1) ?_ ?_
    · rw [gate3_time]
      omega
    · change (Pose.shift ⟨(-12,-9),(-1,0)⟩
        (Corner.shift ⟨false,false⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect4] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached1 Prod.fst (k+1) ?_ ?_
    · rw [gate1_time]
      omega
    · change (Pose.shift ⟨(11,6),(1,0)⟩
        (Corner.shift ⟨true,true⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect4] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached2 Prod.snd (k+1) ?_ ?_
    · rw [gate2_time]
      omega
    · change (Pose.shift ⟨(9,-11),(0,-1)⟩
        (Corner.shift SE layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,SE,Corner.shift,layout,signed,span,add,Box.widen,rect4] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached4 Prod.snd (k+1) ?_ ?_
    · rw [gate4_time]
      omega
    · change (Pose.shift ⟨(-9,11),(0,1)⟩
        (Corner.shift NW layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,NW,Corner.shift,layout,signed,span,add,Box.widen,rect4] <;> omega

theorem window5 (k t : Nat)
    (lo : 3232+(Certificate.ticks 1308 (k+1)+(775+160*(k+1)))≤t)
    (hi : t<3232+(Certificate.ticks 1308 (k+1)+(956+192*(k+1)))) :
    Extent (pathOf actual) t (rect5.widen (span 2 (k+1))) := by
  have sub : ∀ z,mask5.P z → (witness fits).P z ∧ rect5.Inside z :=
    fun _ hz => band.tight_of hz
  refine ⟨(witness fits).window arrived rfl (by decide : 128≤1308) duration sub
    cover5 (j:=k) ?_ ?_,?_,?_,?_,?_⟩
  · intro z hz
    change ¬layout.Beyond k k 5 z at hz
    simp only [Plan.Beyond,layout,span] at hz
    simp only [Box.Inside,Box.widen,layout,rect5,span]
    omega
  · rw [gate6_time]
    exact hi
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached3 Prod.fst (k+1) ?_ ?_
    · rw [gate3_time]
      omega
    · change (Pose.shift ⟨(-12,-9),(-1,0)⟩
        (Corner.shift ⟨false,false⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect5] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached5 Prod.fst (k+1) ?_ ?_
    · rw [gate5_time]
      omega
    · change (Pose.shift ⟨(12,9),(1,0)⟩
        (Corner.shift ⟨true,true⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect5] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached2 Prod.snd (k+1) ?_ ?_
    · rw [gate2_time]
      omega
    · change (Pose.shift ⟨(9,-11),(0,-1)⟩
        (Corner.shift SE layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,SE,Corner.shift,layout,signed,span,add,Box.widen,rect5] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached4 Prod.snd (k+1) ?_ ?_
    · rw [gate4_time]
      omega
    · change (Pose.shift ⟨(-9,11),(0,1)⟩
        (Corner.shift NW layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,NW,Corner.shift,layout,signed,span,add,Box.widen,rect5] <;> omega

theorem window6 (k t : Nat)
    (lo : 3232+(Certificate.ticks 1308 (k+1)+(956+192*(k+1)))≤t)
    (hi : t<3232+(Certificate.ticks 1308 (k+1)+(1125+224*(k+1)))) :
    Extent (pathOf actual) t (rect6.widen (span 2 (k+1))) := by
  have sub : ∀ z,mask6.P z → (witness fits).P z ∧ rect6.Inside z :=
    fun _ hz => band.tight_of hz
  refine ⟨(witness fits).window arrived rfl (by decide : 128≤1308) duration sub
    cover6 (j:=k) ?_ ?_,?_,?_,?_,?_⟩
  · intro z hz
    change ¬layout.Beyond k k 5 z at hz
    simp only [Plan.Beyond,layout,span] at hz
    simp only [Box.Inside,Box.widen,layout,rect6,span]
    omega
  · rw [gate7_time]
    exact hi
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached3 Prod.fst (k+1) ?_ ?_
    · rw [gate3_time]
      omega
    · change (Pose.shift ⟨(-12,-9),(-1,0)⟩
        (Corner.shift ⟨false,false⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect6] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached5 Prod.fst (k+1) ?_ ?_
    · rw [gate5_time]
      omega
    · change (Pose.shift ⟨(12,9),(1,0)⟩
        (Corner.shift ⟨true,true⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect6] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached6 Prod.snd (k+1) ?_ ?_
    · rw [gate6_time]
      omega
    · change (Pose.shift ⟨(6,-12),(0,-1)⟩
        (Corner.shift SE layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,SE,Corner.shift,layout,signed,span,add,Box.widen,rect6] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached4 Prod.snd (k+1) ?_ ?_
    · rw [gate4_time]
      omega
    · change (Pose.shift ⟨(-9,11),(0,1)⟩
        (Corner.shift NW layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,NW,Corner.shift,layout,signed,span,add,Box.widen,rect6] <;> omega

theorem window7 (k t : Nat)
    (lo : 3232+(Certificate.ticks 1308 (k+1)+(1125+224*(k+1)))≤t)
    (hi : t<3232+(Certificate.ticks 1308 (k+1)+(1308+256*(k+1)))) :
    Extent (pathOf actual) t (rect7.widen (span 2 (k+1))) := by
  have sub : ∀ z,mask7.P z → (witness fits).P z ∧ rect7.Inside z :=
    fun _ hz => band.tight_of hz
  refine ⟨(witness fits).window arrived rfl (by decide : 128≤1308) duration sub
    cover7 (j:=k) ?_ ?_,?_,?_,?_,?_⟩
  · intro z hz
    change ¬layout.Beyond k k 5 z at hz
    simp only [Plan.Beyond,layout,span] at hz
    simp only [Box.Inside,Box.widen,layout,rect7,span]
    omega
  · rw [gate8_time]
    exact hi
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached7 Prod.fst (k+1) ?_ ?_
    · rw [gate7_time]
      omega
    · change (Pose.shift ⟨(-13,-10),(-1,0)⟩
        (Corner.shift ⟨false,false⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect7] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached5 Prod.fst (k+1) ?_ ?_
    · rw [gate5_time]
      omega
    · change (Pose.shift ⟨(12,9),(1,0)⟩
        (Corner.shift ⟨true,true⟩ layout (k+1) (k+1))).loc.1=_
      simp [Pose.shift,Corner.shift,layout,signed,span,add,Box.widen,rect7] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached6 Prod.snd (k+1) ?_ ?_
    · rw [gate6_time]
      omega
    · change (Pose.shift ⟨(6,-12),(0,-1)⟩
        (Corner.shift SE layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,SE,Corner.shift,layout,signed,span,add,Box.widen,rect7] <;> omega
  · refine (witness fits).touches arrived (by decide : 128≤1308) duration
      reached4 Prod.snd (k+1) ?_ ?_
    · rw [gate4_time]
      omega
    · change (Pose.shift ⟨(-9,11),(0,1)⟩
        (Corner.shift NW layout (k+1) (k+1))).loc.2=_
      simp [Pose.shift,NW,Corner.shift,layout,signed,span,add,Box.widen,rect7] <;> omega

theorem snapshot1000000 :
    Sample actual 1000000 126045 ⟨(158,-176),(0,1)⟩ 6 ∧
    Extent (pathOf actual) 1000000 ⟨-178,178,-178,177⟩ ∧
    Box.width ⟨-178,178,-178,177⟩=357 ∧ Box.height ⟨-178,178,-178,177⟩=356 := by
  exact ⟨sample1000000,window6 82 1000000 (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

theorem snapshot10000000 :
    Sample actual 10000000 1253434 ⟨(-560,-408),(0,-1)⟩ 4 ∧
    Extent (pathOf actual) 10000000 ⟨-561,560,-560,559⟩ ∧
    Box.width ⟨-561,560,-560,559⟩=1122 ∧ Box.height ⟨-561,560,-560,559⟩=1120 := by
  exact ⟨sample10000000,window7 273 10000000 (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

theorem snapshot100000000 :
    Sample actual 100000000 12510987 ⟨(1148,-1768),(0,-1)⟩ 3 ∧
    Extent (pathOf actual) 100000000 ⟨-1769,1769,-1769,1768⟩ ∧
    Box.width ⟨-1769,1769,-1769,1768⟩=3539 ∧ Box.height ⟨-1769,1769,-1769,1768⟩=3538 := by
  exact ⟨sample100000000,window2 878 100000000 (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

theorem snapshot1000000000 :
    Sample actual 1000000000 125034876 ⟨(-5590,3346),(0,1)⟩ 7 ∧
    Extent (pathOf actual) 1000000000 ⟨-5592,5591,-5591,5590⟩ ∧
    Box.width ⟨-5592,5591,-5591,5590⟩=11184 ∧ Box.height ⟨-5592,5591,-5591,5590⟩=11182 := by
  exact ⟨sample1000000000,window3 2789 1000000000 (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

theorem snapshot10000000000 :
    Sample actual 10000000000 1250110424 ⟨(17678,-10654),(0,1)⟩ 6 ∧
    Extent (pathOf actual) 10000000000 ⟨-17679,17679,-17678,17678⟩ ∧
    Box.width ⟨-17679,17679,-17678,17678⟩=35359 ∧ Box.height ⟨-17679,17679,-17678,17678⟩=35357 := by
  exact ⟨sample10000000000,window1 8833 10000000000 (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

theorem snapshot100000000000 :
    Sample actual 100000000000 12500349324 ⟨(55902,-47202),(0,1)⟩ 6 ∧
    Extent (pathOf actual) 100000000000 ⟨-55903,55903,-55902,55902⟩ ∧
    Box.width ⟨-55903,55903,-55902,55902⟩=111807 ∧ Box.height ⟨-55903,55903,-55902,55902⟩=111805 := by
  exact ⟨sample100000000000,window1 27945 100000000000 (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

theorem snapshot1000000000000 :
    Sample actual 1000000000000 125001104794 ⟨(176776,-143546),(0,-1)⟩ 6 ∧
    Extent (pathOf actual) 1000000000000 ⟨-176778,176778,-176777,176777⟩ ∧
    Box.width ⟨-176778,176778,-176777,176777⟩=353557 ∧ Box.height ⟨-176778,176778,-176777,176777⟩=353555 := by
  exact ⟨sample1000000000000,window5 88382 1000000000000 (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

theorem snapshot8000000000000 :
    Sample actual 8000000000000 1000003124940 ⟨(-500000,-375062),(0,1)⟩ 5 ∧
    Extent (pathOf actual) 8000000000000 ⟨-500002,500001,-500001,500000⟩ ∧
    Box.width ⟨-500002,500001,-500001,500000⟩=1000004 ∧ Box.height ⟨-500002,500001,-500001,500000⟩=1000002 := by
  exact ⟨sample8000000000000,window3 249994 8000000000000 (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

end StripMotion.Short14
#print axioms StripMotion.Short14.snapshot1000000
#print axioms StripMotion.Short14.snapshot10000000
#print axioms StripMotion.Short14.snapshot100000000
#print axioms StripMotion.Short14.snapshot1000000000
#print axioms StripMotion.Short14.snapshot10000000000
#print axioms StripMotion.Short14.snapshot100000000000
#print axioms StripMotion.Short14.snapshot1000000000000
#print axioms StripMotion.Short14.snapshot8000000000000
