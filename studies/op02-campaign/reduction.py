"""Generate a candidate reduction for checking only after the full blank case passes."""
import json
import re
import shutil
from plan import NS, PACKAGE, REFERENCE, SEVEN, library, must, proposed, read, relative, save, sha
from runtime import GIB, lean_env, run
from jobs import audit, link, replay, validate


def source():
    text = (REFERENCE/'After39.lean').read_text()
    lists = {}
    for key, length in [('outstanding', 558), ('low', 18)]:
        match, = re.findall(r'\b'+key+r' = (\[.*?\]) := by', text, re.S)
        previous = json.loads(match)
        must(len(previous) == len(set(previous)) == length and 54 in previous, key)
        lists[key] = [i for i in previous if i != 54]
        text = text.replace(match, json.dumps(lists[key]), 1)
    must(lists['low'] == [i for i in lists['outstanding'] if i < 65], 'low list')
    for old, new in [('After39', 'After54'), ('AfterSeven', 'After39'), ('Case39', 'Case54'),
                     ('length 39', 'length 54'), ('[39]', '[54]'), ('n = 39', 'n = 54'),
                     ('length = 558', 'length = 557'), ('length = 18', 'length = 17')]:
        must(old in text, old)
        text = text.replace(old, new)
    return text


def join(m, root, ident):
    from jobs import statement
    m.guard(8*GIB, 32*GIB)
    must(m.host['nofile'] >= 32768, 'need 32768 file descriptors')
    case = m.work/'case54'
    complete = read(case/'complete.json')
    must(complete['identity'] == ident and complete['audit_sha256'] == sha(case/'case-audit.log'),
         'case seal')
    _, tasks, _, _ = proposed(54)
    must(complete['receipts'] == [validate(case, t) for t in tasks], 'changed case')
    root.mkdir()
    objects = root/'objects'
    env = lean_env(objects)
    with m.watch(root/'telemetry.json'):
        for name, (rel, size, digest) in library().items():
            f = m.work/'library'/rel
            must(f.resolve() == f and f.stat().st_size == size and sha(f) == digest, name)
            link(f, objects/rel)
        for t in tasks:
            rel = relative(PACKAGE+'.'+t[1])
            link(case/'objects'/rel, objects/rel)
        for name, directory in [('AfterSeven', SEVEN), ('After39', REFERENCE), ('After54', None)]:
            src = name+'.lean'
            if directory is None:
                (root/src).write_text(source())
            else:
                shutil.copyfile(directory/src, root/src)
            text, _ = run(root, env, root/(name+'-build.log'), 'lean', '-j1',
                          '-o', objects/(name+'.olean'), src)
            must(not text.strip(), text[:300])
            replay(run(root, env, root/(name+'-replay.log'), 'leanchecker', '--verbose', name)[0], name)
        audit_src = statement(54, joint=True)
        (root/'Audit.lean').write_text(audit_src)
        output, _ = run(root, env, root/'audit.log', 'lean', '-j1', 'Audit.lean')
        names = [NS+l.split()[-1] for l in audit_src.splitlines() if l.startswith('#print axioms')]
        must(len(names) == 18, 'joint audit')
        audit(output, names)
    save(root/'result.json', dict(identity=ident, case=sha(case/'complete.json'),
         source=sha(root/'After54.lean'), object=sha(objects/'After54.olean'), audit=sha(root/'audit.log')))
    print('Local candidate checked. Independent review required before any reclassification.')
