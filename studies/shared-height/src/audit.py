from pathlib import Path
import re,sys
a=Path(sys.argv[1]).read_text()
names=re.findall(r'^#print axioms (.+)$',Path(sys.argv[2]).read_text(),re.M)
assert len(names)==len(set(names))==a.count('depends on axioms')+a.count('does not depend on any axioms')
for n in names:assert "'"+n+"'" in a,n
for ax in re.findall(r'\[([^\]]+)\]',a):
 assert set(s.strip() for s in ax.split(','))<=set(['propext','Classical.choice','Quot.sound']),ax
print('Checked',len(names),'theorems, standard axioms only')
