"""Check hashes, rebuild generated sources in memory and inspect a Lean build log."""
from pathlib import Path
from hashlib import sha256
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Enable Python assertions.')
if len(sys.argv) == 1:
    for line in (root / 'SHA256SUMS').read_text().splitlines():
        expected, name = line.split('  ', 1)
        assert sha256((root / name).read_bytes()).hexdigest() == expected, name
    for script in ('generate', 'measure', 'sample', 'window', 'landing'):
        subprocess.run([sys.executable, '-B', script + '.py', '--check'], cwd=root, check=True)
    print('Manifest and nine generated Lean modules checked.')
else:
    log = Path(sys.argv[1]).read_text()
    assert 'version 4.34.1' in log
    assert log.endswith('Kernel replay complete\n')
    assert all(x not in log for x in ('sorryAx', 'warning:', 'error:'))
    built = re.findall(r'^Elaborating (\w+)$', log, re.M)
    assert len(built) == 32 and set(built) == {f.stem for f in root.glob('*.lean')}
    expected = {match for p in root.glob('*.lean')
                for match in re.findall(r'^#print axioms (\S+)$', p.read_text(), re.M)}
    reports = dict(re.findall(r"'(\S+)' depends on axioms: \[(.*?)\]", log, re.S))
    reports.update({key: '' for key in re.findall(r"'(\S+)' does not depend on any axioms", log)})
    assert expected == set(reports), expected ^ set(reports)
    for name, text in reports.items():
        axioms = {x.strip() for x in text.split(',') if x.strip()}
        assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
    print(f'Checked {len(reports)} axiom reports across {len(built)} modules.')
