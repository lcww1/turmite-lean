"""Build the shared import tree once, including the grouping commands."""
from pathlib import Path
import os
import sys
from plan import ROOT, SEVEN, build, check, proposed, save, sha, must, rows


def prepare(work):
    os.environ['LEAN_NUM_THREADS'] = '1'
    core = work/'core'
    core.mkdir()
    env, objects = build.prepare(core, None)
    deps = {str(f.relative_to(objects)): sha(f) for f in objects.rglob('*.olean')}
    must('TurmiteLean/Highways/SingleRight/Grouping.olean' in deps, 'missing Grouping')
    save(work/'imports.json', deps)
    propose = check.compiler(work, 'propose', ROOT/'scripts/single_right_classification/finite.cpp')
    literal = check.compiler(work, 'literal', SEVEN/'literal.cpp')
    for n in (39, 54):
        a, _, grids, tape = proposed(n)
        check.check_grids(work, propose, a, grids)
        print(f'{n} compressed endpoint, {len(grids)} grids matched', flush=True)
        check.check_literal(literal, a, tape)
        print(f'{n} literal tape matched {tape}', flush=True)


if __name__ == '__main__':
    prepare(Path(sys.argv[1]).resolve())
