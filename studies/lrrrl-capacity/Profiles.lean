import Profile
namespace Corners
set_option maxRecDepth 8192
def f0 : Profile := ⟨21,16,21,16,13,12,13,12,true,3⟩
theorem exact0 : Exact f0 0 :=
  certify _ _ [0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 2, 2, 2, 2, 3] (by decide +kernel) (by decide +kernel)
#print axioms exact0
def f1 : Profile := ⟨21,11,21,16,8,9,8,9,true,3⟩
theorem exact1 : Exact f1 4 :=
  certify _ _ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 3, 3, 3, 1, 2, 2, 1, 2, 2, 2, 2, 3, 2, 2] (by decide +kernel) (by decide +kernel)
#print axioms exact1
def f2 : Profile := ⟨16,11,16,11,8,9,8,9,false,2⟩
theorem exact2 : Exact f2 1 :=
  certify _ _ [2, 1, 0, 0, 0, 0, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 3, 3, 0, 0] (by decide +kernel) (by decide +kernel)
#print axioms exact2
def f3 : Profile := ⟨16,11,16,11,8,7,8,7,true,2⟩
theorem exact3 : Exact f3 1 :=
  certify _ _ [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 2, 2, 2, 3, 2, 1, 2, 2, 2, 3, 2, 3] (by decide +kernel) (by decide +kernel)
#print axioms exact3
def f4 : Profile := ⟨16,16,16,16,8,9,8,9,true,2⟩
theorem exact4 : Exact f4 3 :=
  certify _ _ [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 3, 3, 2, 1, 1, 1, 2, 3, 3, 3, 1, 2, 2, 2, 3, 2, 3] (by decide +kernel) (by decide +kernel)
#print axioms exact4
def f5 : Profile := ⟨16,11,11,11,8,7,8,7,false,2⟩
theorem exact5 : Exact f5 0 :=
  certify _ _ [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 2, 3, 1, 2, 3, 2, 3] (by decide +kernel) (by decide +kernel)
#print axioms exact5
def f6 : Profile := ⟨21,16,21,16,12,13,12,13,true,3⟩
theorem exact6 : Exact f6 1 :=
  certify _ _ [0, 0, 3, 2, 2, 2, 2, 0, 1, 3, 2, 0, 1, 2, 3, 3, 0, 0, 0, 0, 1, 1, 2, 2] (by decide +kernel) (by decide +kernel)
#print axioms exact6
def f7 : Profile := ⟨21,11,21,16,9,8,9,8,true,3⟩
theorem exact7 : Exact f7 3 :=
  certify _ _ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 2, 1, 2, 2, 2, 3, 2, 3] (by decide +kernel) (by decide +kernel)
#print axioms exact7
def f8 : Profile := ⟨16,11,11,11,7,8,7,8,false,3⟩
theorem exact8 : Exact f8 1 :=
  certify _ _ [0, 0, 0, 1, 3, 0, 0, 0, 1, 0, 0, 3, 3, 1, 1, 2, 3, 2, 2] (by decide +kernel) (by decide +kernel)
#print axioms exact8
def f9 : Profile := ⟨16,16,16,16,9,8,9,8,true,3⟩
theorem exact9 : Exact f9 3 :=
  certify _ _ [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 1, 2, 3, 2, 3] (by decide +kernel) (by decide +kernel)
#print axioms exact9
def f10 : Profile := ⟨16,11,16,16,8,9,8,9,true,2⟩
theorem exact10 : Exact f10 2 :=
  certify _ _ [0, 0, 0, 0, 2, 0, 2, 2, 3, 3, 3, 3, 1, 0, 0, 2, 3, 3, 3, 1, 1, 2, 3, 2, 2] (by decide +kernel) (by decide +kernel)
#print axioms exact10
end Corners
