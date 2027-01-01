"""Regenerate the four-mark candidates by first contact. No five-mark input."""
from probe import move, samples

def explore(seed):
    ink = set(seed)
    seen = set()
    fresh = []
    p, h = (0, 0), 0
    trace = []
    for t in range(5608):
        if t and p[0] == 0:
            return fresh, None
        if t and p not in seen and seed <= seen:
            fresh.append(p)
        seen.add(p)
        trace.append((p,h,p in ink))
        p,h = move(ink,p,h)
    (x,y),_,_ = trace[-105]
    (u,v),_,_ = trace[-1]
    d = (u-x,v-y)
    assert d in [(2,2),(2,-2)] and seed <= seen
    def matches(i):
        (x,y),h,b = trace[i]
        return trace[i+104] == ((x+d[0],y+d[1]),h,b)
    onset = 1+max(i for i in range(len(trace)-104) if not matches(i))
    assert onset+208 < len(trace)
    return [], (onset,d[1],seed)

def main():
    level = {frozenset()}
    for k in range(5):
        following, survivors = set(),set()
        for seed in level:
            choices, parent = explore(seed)
            if parent is not None:
                survivors.add(parent)
            if k<4:
                following.update(seed | {p} for p in choices)
        print('marks, candidates, beyond 5607:',k,len(level),len(survivors))
        assert not survivors or k==4
        level=following
    assert survivors == {(t,dy,frozenset(seed)) for _,t,dy,seed in samples()}
    assert len(survivors)==68
if __name__=='__main__':
    main()
