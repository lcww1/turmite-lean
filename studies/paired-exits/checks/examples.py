"""Literal finite examples for Figure 1 and the later-lap caution.
Python 3.9+, standard library. Assertions required. No simulation used in the Lean proof."""
import json

WORD='RRLL'
HOME=(0,0,0)
D=((0,1),(1,0),(0,-1),(-1,0))

def play(draws):
    board={}; laps=[]
    for redraw in draws:
        seen=set()
        p=HOME
        route=[]; exits=[]; turns=[]
        for i in range(100):
            x,y,d=p
            x0,y0=x,max(y,-1-y)
            u=(x0,y0); l=(x0,-1-y0)
            if u not in seen:
                seen.add(u)
                old=board.get(u,0)
                assert old==board.get(l,0)
                new=redraw.get(u,old)
                assert old%2==new%2 and (old%2==0 or WORD[old]==WORD[new])
                board[u]=board[l]=new
            c=board[x,y]
            route.append(p)
            turns.append(WORD[c])
            d=(d+(1 if WORD[c]=='R' else -1))%4
            board[x,y]=(c+1)%4
            dx,dy=D[d]
            p=(x+dx,y+dy,d)
            if y==0 and d==2:exits.append((x,i+1))
            if p==HOME:break
        assert p==HOME and len(route)==len(set(route))
        assert len(exits)==1 and 2*exits[0][1]==len(route)
        laps.append(dict(length=len(route),exit=exits[0][0],upper=''.join(turns[:exits[0][1]])))
    return laps

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    # Keep the original index on each fresh draw except at tile (1,0) on lap one.
    # That tile is read twice, so its index has returned to 0 by the second lap.
    shortcut=play([{(1,0):2},{}])
    assert [(d['length'],d['exit'],d['upper']) for d in shortcut]==[(12,1,'RLRRRL'),(4,1,'RR')]
    # On lap three select slot zero at the origin. Keep every other drawn slot.
    later=play([{(1,0):2},{},{(0,0):0},{}])
    assert later[:2]==shortcut and [d['length'] for d in later]==[12,4,4,12]
    assert all(d['exit']==1 for d in later)
    print(json.dumps(dict(figure=shortcut,continuation=later),indent=2))
