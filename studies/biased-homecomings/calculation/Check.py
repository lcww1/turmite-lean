from Bounds import boxes,plus,F
import Strip
for w,h in boxes:
    if w%2:continue
    for k in range(1,2*w*h+3):
        p=F(k,k+1)
        assert plus((w,h),p)==Strip.plus(w,h,p)
    print('Exact rational identity checked by interpolation',w,h)
print(sum(2**(w*h) for w,h in boxes),'assignments')
