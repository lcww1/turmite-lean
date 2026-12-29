"""List, receive and verify batches of the published historical object library."""
import argparse
from pathlib import Path
import shutil
import tempfile
import sys
import tarfile

from plan import library, must, sha, verify_pins
from runtime import GIB, locked


def batches():
    records = list(library().values())
    prior, case = records[:3621], records[3621:]
    yield 'case', case[:1]
    for source, group in [('case', case[1:]), ('prior', prior)]:
        for i in range(0, len(group), 32):
            yield source, group[i:i+32]


def checked(root, entry):
    rel, size, digest = entry
    file = root/rel
    must(file.resolve() == file, f'unexpected link {file}')
    if not file.exists():
        return False
    must(file.is_file() and file.stat().st_size == size and sha(file) == digest,
         f'bad existing file, isolate before retrying: {file}')
    return True


def receive(root, expected, stream):
    # No path, permissions, node type or link supplied by the tar stream is installed.
    with tarfile.open(fileobj=stream, mode='r|') as archive:
        for item in expected:
            rel, size, digest = item
            entry = archive.next()
            must(entry and entry.isfile() and entry.name == rel.as_posix() and entry.size == size,
                 f'expected {rel}')
            if checked(root, item):
                continue
            file = root/rel
            file.parent.mkdir(parents=True, exist_ok=True)
            dest = tempfile.NamedTemporaryFile(dir=file.parent, suffix='.incoming', delete=False)
            tmp = Path(dest.name)
            try:
                with dest, archive.extractfile(entry) as src:
                    shutil.copyfileobj(src, dest, 2**20)
                must(tmp.stat().st_size == size and sha(tmp) == digest, str(rel))
                tmp.chmod(0o400)
                tmp.replace(file)
            finally:
                tmp.unlink(missing_ok=True)
        must(archive.next() is None, 'unexpected extra member')
    # Consume padding so an upstream tar writer can finish cleanly.
    while stream.read(2**20):
        pass


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action', choices=('list', 'missing', 'receive'))
    p.add_argument('--batch', type=int)
    p.add_argument('--work', type=Path)
    p.add_argument('--reserve-gib', type=int, default=16)
    a = p.parse_args()
    verify_pins()
    parts = list(batches())
    if a.action != 'missing':
        must(a.batch is not None and 0 <= a.batch < len(parts), 'invalid batch')
        _, entries = parts[a.batch]
    if a.action == 'list':
        for rel, _, _ in entries:
            print(rel.as_posix())
        return
    must(a.work, 'provide --work')
    with locked(a.work, a.reserve_gib) as monitor:
        root = monitor.work/'library'
        root.mkdir(exist_ok=True, mode=0o700)
        if a.action == 'missing':
            missing = []
            need = 0
            for num, (source, batch) in enumerate(parts):
                pending = [item for item in batch if not checked(root, item)]
                if pending:
                    missing.append((num, source))
                    need += sum(x[1] for x in pending)
            monitor.guard(need+40*GIB, 2*GIB)
            for num, source in missing:
                print(num, source)
        else:
            monitor.guard(sum(item[1] for item in entries)+32*GIB, 2*GIB)
            receive(root, entries, sys.stdin.buffer)
            print(f'{a.batch} verified {len(entries)} files')


if __name__ == '__main__':
    main()
