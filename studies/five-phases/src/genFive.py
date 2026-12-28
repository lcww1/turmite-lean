"""Adapt the pinned LRRLL monitor to the other three literal phases."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text().replace("1<<18","1<<21").replace("262144","2097152")
s=s.replace("params.x==1?(k==2||k==3):(k==1||k==2)","(k+params.x)%5>=3")
s=s.replace('return L(19600)*(2*p)*r+350;', 'int w[]={0,2,4,6,3};return L(19600)*w[p]*r+350;')
s=s.replace('const char *word=c.phase==1?"LLRRL":"LRRLL";','const char *word=(const char*[]){"LLLRR","LLRRL","LRRLL","RRLLL","RLLLR"}[c.phase];')
s=s.replace('assert(p==1||p==2);','assert(p>=0&&p<5);')
s=s[:s.index('  if(c.hits[21].n<=')]+s[s.index('  Seed s=c.last;int peak=0;'):]
Path(sys.argv[2]).write_text(s)
