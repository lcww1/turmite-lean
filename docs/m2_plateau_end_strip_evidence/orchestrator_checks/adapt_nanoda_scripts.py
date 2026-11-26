#!/usr/bin/env python3
"""Orchestrator (plateau end strip): make this round's nanoda driver from the previous round's, by exact textual
replacements, each of which must apply the stated number of times. Writes SP/review_pes/nanoda_scripts (must not
exist). Runs nothing. usage: python3 -I adapt_nanoda_scripts.py"""
import pathlib

SP = pathlib.Path('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad')
SRC = SP / 'review_pr/nanoda_scripts'
DST = SP / 'review_pes/nanoda_scripts'
assert not DST.exists()
DST.mkdir()


def patch(name, reps, out_name=None):
    t = (SRC / name).read_text(encoding='utf-8')
    for old, new, count in reps:
        assert t.count(old) == count, (name, old[:60], t.count(old), count)
        t = t.replace(old, new)
    (DST / (out_name or name)).write_text(t, encoding='utf-8')
    print('%-28s %d replacement(s)' % (out_name or name, len(reps)))


patch('common.py', [
    ('(plateau reduction; adapted from the growth-clock driver)', '(plateau end strip; adapted from the plateau-reduction driver)', 1),
    ("W = SP / 'pr_nanoda' ", "W = SP / 'pes_nanoda'", 1),
    ("NEW_PREFIX = 'TurmiteLean.Highways.Plateau'\n", "NEW_PREFIX = 'TurmiteLean.Highways.PlateauSeparation'\n"
     "PLATEAU = {'TurmiteLean.Highways.Plateau.' + x for x in ('Geometry', 'Exponential', 'Polynomial')}\n"
     "GROWTH = {'TurmiteLean.Highways.' + x for x in ('WordWalker', 'FourLeftFourRight', 'GrowthClock', 'AreaClock', 'ZeroTours',\n"
     "                                                 'TourStarts', 'Clock', 'EdgeClock', 'VisitedBridge')}\n"
     "PRINCIPAL = ['TurmiteLean.Highways.PlateauSeparation.' + x for x in ('visited_shadow', 'end_strip_records_ne',\n"
     "                                                                    'end_strip_isolated', 'infinitely_many_isolated_odd_returns')]\n", 1),
])
patch('s01_snapshot.py', [
    ('every TurmiteLean/Highways/Plateau module', 'every TurmiteLean/Highways/PlateauSeparation module', 1),
    ("(REPO / 'TurmiteLean/Highways/Plateau').glob('*.lean')", "(REPO / 'TurmiteLean/Highways/PlateauSeparation').glob('*.lean')", 1),
    ("assert new, 'no Plateau modules'", "assert new, 'no PlateauSeparation modules'", 1),
    ("leaves = sorted(m for m in graph if m.startswith(NEW_PREFIX) and", "leaves = sorted(m for m in graph if m.startswith(NEW_PREFIX + '.') and", 1),
    ("n_new = sum(1 for m in graph if m.startswith(NEW_PREFIX))", "n_new = sum(1 for m in graph if m.startswith(NEW_PREFIX + '.'))", 1),
    ("(new Plateau modules %d, other modules %d)", "(new PlateauSeparation modules %d, other modules %d)", 1),
    ("print('growth-clock modules in the closure: %d | closed Replay modules in the closure (names only): %s' % (sum(1 for m in graph if m.startswith('TurmiteLean.Highways.') and not m.startswith(NEW_PREFIX)), sorted(closed_in_closure)))",
     "print('plateau-reduction modules in the closure: %d | growth-clock modules in the closure: %d | closed Replay modules in the closure (names only): %s' % (len(PLATEAU & set(graph)), len(GROWTH & set(graph)), sorted(closed_in_closure)))", 1),
])
patch('s02_build.py', [])
patch('s03_inventory_select.py', [])
patch('s04_export_check.py', [
    ("principal = [l for l in (W / 'coverage/principal-roots.txt').read_text().splitlines() if l] if (W / 'coverage/principal-roots.txt').exists() else []",
     "(W / 'coverage/principal-roots.txt').write_text(''.join(n + '\\n' for n in PRINCIPAL))\n"
     "assert set(PRINCIPAL) <= set(names), sorted(set(PRINCIPAL) - set(names))\n"
     "principal = list(PRINCIPAL)", 1),
])
patch('s05_index.py', [])
patch('s06_readback_controls.py', [])
patch('s07_mutation_control.py', [
    ("this step does the same to ONE REAL record of this audit's export: the theorem\n`TurmiteLean.Highways.Plateau.zeroGap_lt` gets its own statement expression as body. Exactly one line of the\nexport changes.",
     "this step does the same to ONE REAL record of this audit's export at a time: the theorem\nnamed on the command line (one of the four principal theorems) gets its own statement expression as body. Exactly\none line of the export changes.", 1),
    ("TARGET = 'TurmiteLean.Highways.Plateau.zeroGap_lt'\n", "TARGET = sys.argv[1]\nassert TARGET in PRINCIPAL, TARGET\nSHORT = TARGET.rsplit('.', 1)[1]\n", 1),
    ("dst = W / 'controls/mutated-zeroGap_lt.ndjson'", "dst = W / 'controls' / ('mutated-' + SHORT + '.ndjson')\nassert not dst.exists()", 1),
    ("cfg.update(export_file_path=str(dst), pp_declars=[], pp_output_path=str(W / 'controls/mutated-pretty.txt'))",
     "cfg.update(export_file_path=str(dst), pp_declars=[], pp_output_path=str(W / 'controls' / ('mutated-' + SHORT + '-pretty.txt')))", 1),
    ("(W / 'configs/mutated.json').write_text(json.dumps(cfg, indent=2) + '\\n')", "(W / 'configs' / ('mutated-' + SHORT + '.json')).write_text(json.dumps(cfg, indent=2) + '\\n')", 1),
    ("(W / 'controls/mutated-pretty.txt').write_text('')", "(W / 'controls' / ('mutated-' + SHORT + '-pretty.txt')).write_text('')", 1),
    ("rc = run('control-mutated', [NANODA, W / 'configs/mutated.json'], W, dict(os.environ, RUST_BACKTRACE='1'), limit=600)",
     "rc = run('control-mutated-' + SHORT, [NANODA, W / 'configs' / ('mutated-' + SHORT + '.json')], W, dict(os.environ, RUST_BACKTRACE='1'), limit=600)", 1),
    ("so = (W / 'logs/control-mutated.stdout').read_text().strip()", "so = (W / 'logs' / ('control-mutated-' + SHORT + '.stdout')).read_text().strip()", 1),
    ("se = (W / 'logs/control-mutated.stderr').read_text().strip()", "se = (W / 'logs' / ('control-mutated-' + SHORT + '.stderr')).read_text().strip()", 1),
    ("res['mutated-zeroGap_lt'] = dict(", "res['mutated-' + SHORT] = dict(", 1),
])
patch('s08_defining_modules.py', [
    ("each record of the focused export is then placed as: defined by one of the new Plateau modules / by one of the nine\ngrowth-clock modules / by another module of this project / by no project module (Lean's core library).",
     "each record of the focused export is then placed as: defined by one of the new PlateauSeparation modules / by one of\nthe three plateau-reduction modules / by one of the nine growth-clock modules / by another module of this project /\nby no project module (Lean's core library).", 1),
    ("GROWTH = {'TurmiteLean.Highways.' + x for x in ('WordWalker', 'FourLeftFourRight', 'GrowthClock', 'AreaClock', 'ZeroTours',\n                                                 'TourStarts', 'Clock', 'EdgeClock', 'VisitedBridge')}\n", "", 1),
    ("    elif m.startswith(NEW_PREFIX):\n        c = 'new Plateau modules'\n    elif m in GROWTH:",
     "    elif m.startswith(NEW_PREFIX + '.'):\n        c = 'new PlateauSeparation modules'\n    elif m in PLATEAU:\n        c = 'plateau-reduction modules'\n    elif m in GROWTH:", 1),
    ("print('records per growth-clock module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(GROWTH) if bymod[m]})",
     "print('records per growth-clock module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(GROWTH) if bymod[m]})\n"
     "print('records per plateau-reduction module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(PLATEAU) if bymod[m]})\n"
     "print('records per new module:', {m.rsplit('.', 1)[-1]: bymod[m] for m in sorted(bymod) if m.startswith(NEW_PREFIX + '.')})", 1),
])
patch('Inventory.lean', [
    ('one of the new `TurmiteLean.Highways.Plateau` modules', 'one of the new `TurmiteLean.Highways.PlateauSeparation` modules', 1),
    ('(`TurmiteLean.Highways.Plateau` instead of `TurmiteLean`)', '(`TurmiteLean.Highways.PlateauSeparation` instead of `TurmiteLean`)', 1),
    ('if (`TurmiteLean.Highways.Plateau).isPrefixOf mod then', 'if (`TurmiteLean.Highways.PlateauSeparation).isPrefixOf mod then', 1),
])
patch('DefiningModules.lean', [])
print(sorted(p.name for p in DST.iterdir()))
