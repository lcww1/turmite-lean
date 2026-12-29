"""Small regression checks. No length-54 chain is dispatched."""
import io
import os
from pathlib import Path
import sys
import tarfile
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from jobs import audit, build_one, replay, statement, validate
from plan import PACKAGE, STEP, check, library, proposed, read, relative, sample_ids, save, trial
import reduction
from run import admit
from runtime import GIB, Monitor, locked
from transfer import batches, receive


def stream(names, body):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode='w') as tar:
        for name in names:
            a = tarfile.TarInfo(name)
            a.size = len(body)
            tar.addfile(a, io.BytesIO(body))
    buf.seek(0)
    return buf


class Checks(unittest.TestCase):
    def setUp(self):
        self.scratch = TemporaryDirectory()
        self.addCleanup(self.scratch.cleanup)
        self.root = Path(self.scratch.name).resolve()

    def test_plan(self):
        a, tasks, _, _ = proposed(54)
        self.assertEqual([t[0] for t in tasks], ['part']*176+['group']*22+['entrance', 'join', 'case'])
        self.assertEqual(tasks[175][4]['end']-tasks[175][4]['start'], 158464)
        self.assertIn('Horizontal.confirm', tasks[-2][2])
        self.assertIn('9352001986', statement(54))
        self.assertIn('HasPeriod 52 2972', statement(54))
        self.assertIn('(-2, 2)', statement(54))
        text = reduction.source()
        self.assertIn('import After39\n', text)
        self.assertIn('outstanding.length = 557', text)
        self.assertIn('low.length = 17', text)
        self.assertIn('exact christmasCase54', text)

    def test_trials(self):
        tasks = proposed(39)[1]
        for n in [4, 8, 16, 32]:
            ids = sample_ids(n)
            self.assertEqual(len(set(ids)), n)
            self.assertEqual((ids[0], ids[-1]), (0, 160))
            for i in ids:
                t = tasks[i]
                self.assertEqual(t[4]['end']-t[4]['start'], STEP)
                self.assertEqual(trial(t, 8192), t)
                self.assertEqual(trial(t, 32768)[2].replace('" 32768 ', '" 8192 '), t[2])

    def test_batch_partition(self):
        parts = list(batches())
        self.assertEqual(len(parts[0][1]), 1)
        self.assertEqual(parts[0][1][0][0].name, 'Part000.olean')
        self.assertEqual(sorted(item for _, batch in parts for item in batch),
                         sorted(library().values()))

    def test_transfer(self):
        root = self.root
        p = Path('Sub/A.olean')
        records = [(p, 3, check.digest(b'abc'))]
        (root/p).parent.mkdir()
        marker = (root/p).with_suffix('.incoming')
        marker.write_bytes(b'stale')
        for names, blob in [(['../bad'], b'abc'), ([str(p)], b'bad'), ([str(p)], b'0')]:
            with self.assertRaises(ValueError):
                receive(root, records, stream(names, blob))
            self.assertFalse((root/p).exists())
        receive(root, records, stream([str(p)], b'abc'))
        receive(root, records, stream([str(p)], b'abc'))
        self.assertEqual((root/p).read_bytes(), b'abc')
        self.assertEqual(marker.read_bytes(), b'stale')
        with self.assertRaises(ValueError):
            receive(root, records, stream([str(p), 'extra'], b'abc'))

    def test_names(self):
        for name in ['../A', '/bad', 'T..B', 'T.opts/foo']:
            with self.assertRaises(ValueError):
                relative(name)

    def test_gate(self):
        m = SimpleNamespace(work=self.root, host=dict(os='Linux', arch='x86_64'))
        with self.assertRaises(FileNotFoundError):
            admit(m, {}, 4, 1)
        d = self.root/'qualified'
        d.mkdir()
        save(d/'result.json', dict(identity={}, objects=3807, receipts={}))
        with self.assertRaises(ValueError):
            admit(m, {}, 4, 1)

    def test_target_lock_inherited(self):
        import runtime
        with locked(self.root):
            fd, = runtime._lock_fds
            # A worker must keep a live reference to the lock without its driver.
            runtime.run(self.root, os.environ, self.root/'child.log', sys.executable, '-B', '-c',
                        f'import os; assert os.path.samestat(os.fstat({fd}), os.stat(".op02.lock"))')

    def test_decision(self):
        from run import authorization
        opts = SimpleNamespace(command='start54', samples=4, workers=2)
        m = SimpleNamespace(work=self.root)
        with patch('run.admit', return_value={'records': ['test']}) as gate, patch('run.campaign') as campaign:
            with self.assertRaises(FileNotFoundError):
                authorization(m, {}, opts)
            opts.command = 'approve54'
            opts.note = 'test fixture for matching receipts'
            authorization(m, {}, opts)
            campaign.assert_not_called()
            opts.command = 'start54'
            gate.return_value = {'records': ['altered']}
            with self.assertRaises(ValueError):
                authorization(m, {}, opts)
            campaign.assert_not_called()
            gate.return_value = {'records': ['test']}
            authorization(m, {}, opts)
            campaign.assert_called_once()
            opts.workers = 1
            with self.assertRaises(FileNotFoundError):
                authorization(m, {}, opts)

    def test_memory_gate(self):
        from run import reviewed_trial
        from plan import sha
        info = dict(max_rss_bytes=GIB)
        receipt = dict(build=info, replay=info)
        data = dict(available=7*GIB, group_swap=0)
        f = self.root/'telemetry.json'

        def test():
            save(f, [data, data])
            save(self.root/'result.json', dict(identity={}, telemetry_sha256=sha(f), receipts=[receipt]))
            return reviewed_trial(self.root, {}, [None])

        with patch('run.validate', return_value=receipt):
            self.assertEqual(len(test()), 64)
            for swap in [None, 1]:
                data['group_swap'] = swap
                with self.assertRaises(ValueError):
                    test()
            data['group_swap'] = 0
            info['max_rss_bytes'] = 7*GIB
            with self.assertRaises(ValueError):
                test()

    def test_capacity(self):
        m = Monitor(self.root, GIB)
        with patch.object(m, 'capture', return_value={'free': 2*GIB, 'available': GIB}):
            with self.assertRaises(ValueError):
                m.guard(2*GIB, 0)
            with self.assertRaises(ValueError):
                m.guard(GIB, 2*GIB)
            with self.assertRaises(ValueError):
                m.guard(GIB, GIB, m.host['cpu_limit']+1)

    def test_reserve(self):
        import shutil
        size = shutil.disk_usage(self.root).total
        with patch.dict(os.environ, OP02_RESERVE_PERCENT='20'), locked(self.root) as m:
            self.assertEqual(m.reserve, max(16*GIB, (size+4)//5))
        with patch.dict(os.environ, OP02_RESERVE_PERCENT='100'), self.assertRaises(ValueError):
            with locked(self.root):
                self.fail('invalid reserve')

    def test_historical_dependency(self):
        from jobs import inherited
        rel = 'TurmiteLean/A.olean'
        f = self.root/'library'/rel
        f.parent.mkdir(parents=True)
        f.write_bytes(b'old')
        record = (Path(rel), 3, check.digest(b'old'))
        with patch('jobs.library', return_value={'A': record}):
            self.assertEqual(inherited(self.root, [rel]), self.root/'library')
            f.write_bytes(b'new')
            with self.assertRaises(ValueError):
                inherited(self.root, [rel])

    def test_joint_statement(self):
        from plan import REFERENCE
        text = statement(54, joint=True)
        self.assertTrue(text.startswith('import After54\n'))
        self.assertIn('orbit (word 52) (9352001986 + i)) 2972 (-2, 2)', text)
        self.assertIn('HasPeriod 52 2972 := christmasCase54', text)
        names = [line.split()[-1] for line in text.splitlines() if line.startswith('#print axioms')]
        reference = (REFERENCE/'Audit.lean').read_text().replace('39', '54')
        self.assertEqual(len(set(names)), 18)
        self.assertEqual(names, [l.split()[-1] for l in reference.splitlines() if l.startswith('#print axioms')])

    def test_lock(self):
        with locked(self.root):
            with self.assertRaises(BlockingIOError):
                with locked(self.root):
                    self.fail('concurrent writer')

    def test_exact_replay_and_axioms(self):
        replay('replaying A\n', 'A')
        for text in ['', 'replaying B', 'replaying A\nreplaying A']:
            with self.assertRaises(ValueError):
                replay(text, 'A')
        audit("'a' does not depend on any axioms\n", ['a'])
        for text in ["'b' depends on axioms: [propext]", "'a' depends on axioms: [unexpected]", ""]:
            with self.assertRaises(ValueError):
                audit(text, ['a'])

    @unittest.skipUnless(os.environ.get('OP02_TEST_LEAN') == '1', 'optional Lean test')
    def test_kernel_resume(self):
        t = ('part', 'SmallCheck', 'theorem tinyCheck : True := True.intro\n#print axioms tinyCheck\n',
             ['tinyCheck'], {})
        a = build_one(self.root, t)
        self.assertEqual(a, build_one(self.root, t))
        folder = self.root/'logs'/t[1]
        (folder/'passed.json').unlink()
        self.assertEqual(a['sha256'], build_one(self.root, t)['sha256'])
        with (folder/'replay.log').open('a') as f:
            f.write('unexpected')
        with self.assertRaises(ValueError):
            build_one(self.root, t)
        (folder/'passed.json').unlink()
        build_one(self.root, t)
        (self.root/'objects'/relative(PACKAGE+'.'+t[1])).write_bytes(b'bad')
        with self.assertRaises(ValueError):
            validate(self.root, t)


if __name__ == '__main__':
    unittest.main()
