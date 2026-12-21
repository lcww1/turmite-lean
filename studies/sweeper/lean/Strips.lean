import Stripes
namespace Sweeper.Memory.Back

theorem outerDown {n q k : Nat} (hn : 60≤n) (hq : q<3) (lo : 9≤k) (hi : k+10≤n) :
    Outer n k (dSpec (northB q).length (northP q)) (outerD n q k) := by
  obtain ⟨d,b,p,m,_⟩:=northOK hq
  obtain ⟨c,e,f,g⟩:=botOK n south1
  have rl:=joinSize (rightSize (l:=2*k+3) (r:=2*n-17) (by omega)) c (by
    intro x z h r;have:=e x z r;rw [rightE] at h;omega)
  have u:=joinSize (bothSize (l:=18) (r:=2*k) (by omega)) rl (by
    rintro x z h (r|r) <;> rw [bothE] at h
    · rw [rightE] at r;omega
    · have:=e x z r;omega)
  refine ⟨by simp [dSpec];omega,?_,?_,?_,.inr ?_,.inr ?_⟩
  · refine ⟨_,joinSize d u ?_,?_⟩
    · rintro x z a (r|r|r) <;> have h:=b x z a
      · rw [bothE] at r;omega
      · rw [rightE] at r;omega
      · have:=e x z r;omega
    · simp only [dSpec];omega
  · rintro x z (a|a|a|a) <;> simp only [dSpec]
    · have:=b x z a;omega
    · rw [bothE] at a;omega
    · rw [rightE] at a;omega
    · have:=e x z a;omega
  · rintro x z (a|a|a|a) <;> simp only [dSpec]
    · have:=b x z a;omega
    · rw [bothE] at a;unfold northP;omega
    · rw [rightE] at a;unfold northP;omega
    · have:=e x z a;unfold northP;omega
  · obtain ⟨x,z,i,r⟩:=p
    obtain ⟨y,w,j,s⟩:=m
    exact ⟨⟨x,z,.inl i,r⟩,y,w,.inl j,s⟩
  · obtain ⟨x,z,i,r⟩:=f
    obtain ⟨y,w,j,s⟩:=g
    exact ⟨⟨x,z,.inr (.inr (.inr i)),r⟩,y,w,.inr (.inr (.inr j)),s⟩

theorem outerUp {n q k : Nat} (hn : 60≤n) (hq : q<3) (lo : 9≤k) (hi : k+10≤n) :
    Outer n k (uSpec (northB q).length (northP q)) (outerU n q k) := by
  obtain ⟨d,b,p,m,_⟩:=northOK hq
  obtain ⟨c,e,f,g⟩:=botOK n south2
  have rl:=joinSize (leftSize (l:=2*k+2) (r:=2*n-18) (by omega)) c (by
    intro x z h r;have:=e x z r;rw [leftE] at h;omega)
  have u:=joinSize (bothSize (l:=18) (r:=2*k) (by omega)) rl (by
    rintro x z h (r|r) <;> rw [bothE] at h
    · rw [leftE] at r;omega
    · have:=e x z r;omega)
  refine ⟨by simp [uSpec];omega,?_,?_,?_,.inr ?_,.inr ?_⟩
  · refine ⟨_,joinSize d u ?_,?_⟩
    · rintro x z a (r|r|r) <;> have h:=b x z a
      · rw [bothE] at r;omega
      · rw [leftE] at r;omega
      · have:=e x z r;omega
    · simp only [uSpec];omega
  · rintro x z (a|a|a|a) <;> simp only [uSpec]
    · have:=b x z a;omega
    · rw [bothE] at a;omega
    · rw [leftE] at a;omega
    · have:=e x z a;omega
  · rintro x z (a|a|a|a) <;> simp only [uSpec]
    · have:=b x z a;omega
    · rw [bothE] at a;unfold northP;omega
    · rw [leftE] at a;unfold northP;omega
    · have:=e x z a;unfold northP;omega
  · obtain ⟨x,z,i,r⟩:=p
    obtain ⟨y,w,j,s⟩:=m
    exact ⟨⟨x,z,.inl i,r⟩,y,w,.inl j,s⟩
  · obtain ⟨x,z,i,r⟩:=f
    obtain ⟨y,w,j,s⟩:=g
    exact ⟨⟨x,z,.inr (.inr (.inr i)),r⟩,y,w,.inr (.inr (.inr j)),s⟩

end Sweeper.Memory.Back
