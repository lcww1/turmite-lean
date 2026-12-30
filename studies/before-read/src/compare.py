"""Compare the AMD replay transcript and the Apple transcript, omitting only timings."""
from pathlib import Path
E=Path(__file__).resolve().parent.parent/'evidence'
if not __debug__:raise RuntimeError('use assertions')
def entries(p):
 for r in p.read_text().splitlines():
    x,sep,duration=r.partition(' matched ')
    assert sep and duration.endswith('s') and float(duration[:-1])>=0
    yield x
a=list(entries(E/'lrrll/replay.txt'))
b=list(entries(E/'metal.txt'))
assert len(a)==5588 and a==b
print('All',len(a),'stage summaries agree.')
