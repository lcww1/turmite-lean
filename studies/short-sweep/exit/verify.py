"""Check release hashes, regenerate the numeric certificates and audit build logs."""
import re,sys,subprocess
from hashlib import sha256
from pathlib import Path

root=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Enable Python assertions.')
if len(sys.argv)==1:
    for row in (root/'SHA256SUMS').read_text().splitlines():
        expected,name=row.split('  ',1)
        assert sha256((root/name).read_bytes()).hexdigest()==expected,name
    for script in ['generate.py','early.py']:
        subprocess.run([sys.executable,'-B',script,'--check'],cwd=root,check=True)
    print('Hashes and regeneration of both concrete proofs passed.')
else:
    log=Path(sys.argv[1]).read_text()
    assert 'version 4.34.1' in log and log.endswith('Kernel replay complete\n')
    assert not any(problem in log for problem in ['warning:','sorryAx','error:'])
    built=re.findall(r'^Checking (\w+)$',log,re.M)
    assert set(built)=={p.stem for p in root.glob('*.lean')} and len(built)==14
    expected={n for p in root.glob('*.lean') for n in
              re.findall(r'^#print axioms (\S+)$',p.read_text(),re.M)}
    reports=dict(re.findall(r"'(\S+)' depends on axioms: \[(.*?)\]",log,re.S))
    reports.update({name:'' for name in re.findall(r"'(\S+)' does not depend on any axioms",log)})
    assert expected<=set(reports),expected-set(reports)
    for name in expected:
        deps={v.strip() for v in reports[name].split(',') if v.strip()}
        assert deps<={'propext','Classical.choice','Quot.sound'},(name,deps)
    print(f'Checked {len(built)} proof modules and {len(expected)} axiom reports.')
