import generate as g
from direct import optimum
profiles=[((11,11,16,11),(8,7,6,9)),((16,16,11,16),(10,7,8,9)),((11,16,16,16),(8,7,6,9))]
side=[-int(j in (5,10)) for j in range(16)]
central=[v+int(1<=j<=3) for j,v in enumerate(side)]
W=[[[],[],central,[]],[central,side,[],side],[[],side,[],side]]
if __name__=='__main__':
    g.W=g.W[:5]+W
    with open('SmallWords.lean','w') as o:
        print('import Small\nnamespace Five',file=o)
        for f,p,w,c in zip('fgh',profiles,W,[0,5,3],strict=True):
            arr=g.search(*p,f)
            val,word=optimum(*p,w)
            assert val+sum(max(-r,0) for a in w for r in a)==arr[-1][1]-1==c
            print(f,len(arr),c,word)
            with open('Face'+f.upper()+'.lean','w') as h:g.emit(h,f,arr)
            print(f'def word{f} : List Nat := {list(word)}',file=o)
            del arr
        print("end Five",file=o)
