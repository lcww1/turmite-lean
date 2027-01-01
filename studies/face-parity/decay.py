"""Enumerate the short-test words, verify the published rows and replay Lean."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import csv
import io
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = ROOT / "TurmiteLean/Highways/FaceParity/Examples.lean"
NS = "TurmiteLean.Highways.FaceParity.LocalDecay"


def prices(v):
    # R-first orientation. Pair by literal index without a cyclic rotation.
    idx = [i for i, c in enumerate(v) if c == 'L']
    if not idx or len(idx) % 2:
        return None
    pairs = list(zip(idx[::2], idx[1::2]))
    separate = all(j == i+1 and v[(j+1) % len(v)] == 'R' for i, j in pairs)
    u = F(22, 9) if separate else F(5, 2)
    costs = [[0]*len(v) for _ in range(3)]
    inside = 0
    passes = True
    for k, (i, j) in enumerate(pairs, 1):
        inside += j-i-1
        outside = j+1-2*k-inside
        passes &= outside > 3*inside + 5*k
        for row, (x, y) in zip(costs, [(4, 3), (3, 4), (u, u)]):
            row[i], row[j] = x, y
            row[i+1:j] = [4]*(j-i-1)
    welsh, short, main = (max(F(sum(c[:n]), n) for n in range(1, len(v)+1)) for c in costs)
    assert (welsh < 1) == passes == (short < 1)
    if passes:
        assert welsh == short and main < short
    return welsh, main


def radius(a, d, limit):
    need = i = 0
    while need <= limit:
        i += 1
        need = (d*(need+4) + (3*d-a)*i + a-1)//a
    return i-1


def enumerate_rows():
    with (HERE / 'theorems.csv').open() as f:
        old = {x['mirror']: int(x['rate']) for x in csv.DictReader(f)}
    rows = []
    main_count = 0
    for n in range(2, 17):
        for suffix in product('RL', repeat=n-1):
            v = 'R' + ''.join(suffix)
            fees = prices(v)
            if fees is None:
                continue
            eta, theta = fees
            main_count += theta < 1
            if eta >= 1:
                continue
            w = v.translate(str.maketrans('RL','LR'))
            a, d = eta.numerator, eta.denominator
            rows.append((w, v, a, d, str(1-eta), str(theta), old.get(v, ''),
                         radius(a, d, 10**12)))
    assert len(rows) == 80 and main_count == 360
    assert {v for _, v, *_ in rows} >= old.keys() and len(old) == 21
    assert all(r == (d + (d-a)-1)//(d-a) for _, _, a, d, _, _, r, _ in rows if r)
    assert sum(r*(d-a) > d for _, _, a, d, _, _, r, _ in rows if r) == 10
    print('Verified 80 short-test pairs, 360 main-test pairs and all 21 earlier rates.')
    return rows


def examples(rows):
    code = """import TurmiteLean.Highways.FaceParity.Record
import TurmiteLean.Highways.FaceParity.Witnesses

/- Generated from literal words by studies/face-parity/decay.py.
   The kernel checks the spelling, reflection and prefix test for each pair. -/
namespace TurmiteLean.Highways.FaceParity.LocalDecay
open TurmiteLean TurmiteLean.Highways Credit
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def Checked (l r : String) (a d : Nat) : Prop :=
  ∃ w v, Witnesses.spelling w = l ∧ Witnesses.spelling v = r ∧ Bounds w v a d

"""
    def literal(word):
        turns = ', '.join('.left' if c == 'L' else '.right' for c in word)
        return '⟨[' + turns + '], by decide⟩'
    results = []
    for w, v, a, d, *_ in rows:
        statement = f'Checked "{w}" "{v}" {a} {d}'
        results.append(statement)
        code += f"""theorem pair_{w} : {statement} := by
  let w : Word := {literal(w)}
  let v : Word := {literal(v)}
  exact ⟨w, v, rfl, rfl, full (by decide) (by decide +kernel) ⟨rfl, by decide +kernel⟩⟩

"""
    code += 'theorem allEighty :\n    ' + ' ∧\n    '.join(results) + ' :=\n'
    code += '  ⟨' + ',\n   '.join('pair_'+r[0] for r in rows) + '⟩\n\n'
    return code + 'end TurmiteLean.Highways.FaceParity.LocalDecay\n'


def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    rows = enumerate_rows()
    out = io.StringIO()
    writer = csv.writer(out, lineterminator='\n')
    writer.writerow(['word','mirror','a','d','home_fraction','Miller_theta','earlier_r',
                     'room_radius_cap_at_1_trillion'])
    writer.writerows(rows)
    files = [(SOURCE, examples(rows)), (HERE / 'decay.csv', out.getvalue())]
    if sys.argv[1:] == ['--generate']:
        for path, data in files:
            path.write_text(data)
        return
    for path, data in files:
        assert path.read_text() == data, path
    module = 'TurmiteLean.Highways.FaceParity.Examples'
    def run(*args, **kwargs):
        return subprocess.run(args, cwd=ROOT, check=True, text=True, **kwargs)
    run('lake', 'build', module)
    names = ['layer', 'ofPass', 'recordLayer', 'byTime', 'full', 'allEighty']
    audit = 'import '+module+'\n'+''.join('#print axioms '+NS+'.'+n+'\n' for n in names)
    result = run('lake', 'env', 'lean', '--stdin', input=audit, stdout=subprocess.PIPE).stdout
    print(result, end='')
    expected = ''.join(f"'{NS}.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                       for n in names)
    assert result.split() == expected.split()
    run('lake', 'env', 'leanchecker', '--fresh', module)
    print('Fresh kernel replay passed for all 80 mirror pairs.')


if __name__ == '__main__':
    main()
