"""Direct pre-move records, independent arbitrary signature subsets and holdouts."""
import json
from collections import Counter
from itertools import product
from check import decode, expand, extrapolate, walk

TABLE = {'RR':['AB'], 'RL':['AB','ABa','ABb','ABab'],
         'LR':['A','AaB','AbaB'], 'LL':['A','AaB','Ab','AaBb']}
K=(1,2,3,5,4,6,7,8,9,10,11,12,13,17)
HEADING='NESW'

def aligned(word):
    e=int(any(word[i]!=word[i+1] for i in range(0,len(word),2)))
    w=word[-1]+word[:-1] if e else word
    assert all(w[i]==w[i+1] for i in range(0,len(w),2))
    return w,e

def cat(w):
    ans={}
    for i,s in enumerate(w):
        for j,t in enumerate(w):
            for u in TABLE[s+t]:
                if ('a' in u and i%2) or ('B' in u and 'b' in u and j%2): continue
                if u=='Ab' and i%2!=j%2: continue
                sig=i,j,len(u.replace('B','').replace('b','')),int('B' in u)+int('b' in u)
                assert sig not in ans
                ans[sig]=u
    return ans

def one(w,H,actual=None):
    data={}
    for k in K:
        predicted=expand(w,H,k)
        if actual is not None:
            assert predicted==actual[k],(w,k)
        if k==2:
            assert decode(w,predicted,False)==H==decode(w,predicted,True)
        d=Counter()
        for key,count in predicted.items():
            d[key[0],count]+=1
            d[key[0],0]+=1
        data[k]=d
    for key in set().union(*data.values()):
        col={k:d[key] for k,d in data.items()}
        for k in K[4:]:
            assert extrapolate(col,k)==4*col[k],(w,H,key,k)
    return {str(k):[d[h,0] for h in HEADING] for k,d in data.items()}

def main():
    if not __debug__: raise ValueError('Assertions are required')
    words=set()
    for n in range(1,7):
        for pair in product('LR',repeat=n):
            w=''.join(c*2 for c in pair)
            words.update((w,w[1:]+w[:1]))
    direct=[]
    bases=set()
    all_signatures=0
    for u in sorted(words,key=lambda z:(len(z),z)):
        w,e=aligned(u)
        bases.add(w)
        T,_,_=walk(u,1,5000,e)
        assert T>0
        t,H,_=walk(u,1,T,e)
        assert t==T and H.keys() <= cat(w).keys()
        actual={}
        for k in K:
            end,_,actual[k]=walk(u,k,k*T,e)
            assert end==k*T
        data=one(w,H,actual)
        direct.append(dict(word=u,offset=e,T=T,laps=sum(H.values()),support=len(H),
                           totals=[sum(data[str(k)]) for k in K]))
    extra={}
    for w in sorted(bases):
        keys=sorted(cat(w))
        all_signatures+=len(keys)
        for a in range(3):
            H=Counter({z:(1 if a==0 else 1+(5*i+3*a)%7)
                       for i,z in enumerate(keys) if a==0 or (7*i+a)%5>a-1})
            d=one(w,H)
            if a==0 and w in ('RRLLLL','RRRRLLLLLL','RRLLRRLLLL','RRLL'):
                extra[w]=d
    partial=one('RRLL',Counter({(0,2,1,1):1,(0,2,2,2):1}))
    for k in K: assert partial[str(k)][0]==2*k-(k+1)//2
    return dict(words=len(words),shifted=sum(r['offset'] for r in direct),
        spellings_with_pairs=len(bases),signatures_in_catalogues=all_signatures,
        catalogue_histograms=3*len(bases),direct_traces=len(words)*len(K),
        holdout_traces=len(words)*(len(K)-4),k=K,
        moves=sum(r['T'] for r in direct)*sum(K),partial=partial,
        examples=extra,results=direct)
if __name__=='__main__': print(json.dumps(main(),indent=1))
