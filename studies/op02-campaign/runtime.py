"""Runtime limits, process receipts and a single-writer workspace."""
import contextlib
import fcntl
import os
from pathlib import Path
import platform
import resource
import shutil
import subprocess as sp
import sys
import threading
import time

from plan import COMMIT, ROOT, check, must, save, sha

GIB = 2**30
# One workspace per CLI process. Workers retain the flock if the driver dies.
_lock_fds = ()
_bin = None


def contents(path, default=''):
    try:
        return Path(path).read_text().strip()
    except OSError:
        return default


def topology():
    logical = sorted(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else []
    physical = set()
    for cpu in logical:
        node = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology')
        physical.add((contents(node/'physical_package_id'), contents(node/'core_id')))
    model = next((l.split(':', 1)[-1].strip() for l in contents('/proc/cpuinfo').splitlines()
                  if l.startswith('model name')), platform.machine())
    node = Path('/sys/fs/cgroup')
    # Respect the narrowest cgroup v2 CPU and RAM limits, including ancestor slices.
    group = next((l[3:] for l in contents('/proc/self/cgroup').splitlines()
                  if l.startswith('0::')), '')
    cg = node/group.lstrip('/')
    cpu_limit = len(physical) or 1
    limits = []
    for d in (cg, *cg.parents):
        if not d.is_relative_to(node):
            break
        quota = contents(d/'cpu.max').split()
        if len(quota) == 2 and quota[0] != 'max':
            cpu_limit = min(cpu_limit, int(quota[0]) // int(quota[1]))
        limit = contents(d/'memory.max')
        if limit.isdigit():
            limits.append((d, int(limit)))
    return dict(os=platform.system(), arch=platform.machine(), model=model,
                logical=len(logical) or os.cpu_count(), physical=len(physical) or None,
                cpu_limit=cpu_limit, nofile=resource.getrlimit(resource.RLIMIT_NOFILE)[0],
                ram_bytes=os.sysconf('SC_PHYS_PAGES')*os.sysconf('SC_PAGE_SIZE'),
                memory_limit=min((x for _, x in limits), default=None)), limits


def sample(work, limits):
    mem = {l.split(':')[0]: int(l.split()[1])*1024 for l in contents('/proc/meminfo').splitlines()
           if l.startswith(('MemAvailable:', 'SwapFree:'))}
    headrooms = [mem['MemAvailable']] if mem else []
    for folder, limit in limits:
        used = contents(folder/'memory.current')
        file_cache = [int(x.split()[1]) for x in contents(folder/'memory.stat').splitlines()
                      if x.startswith('inactive_file ')]
        if used.isdigit():
            headrooms.append(limit-int(used)+sum(file_cache))
    temps = []
    for sensor in Path('/sys/class/hwmon').glob('hwmon*'):
        if contents(sensor/'name') in ('k10temp', 'coretemp', 'zenpower'):
            for f in sensor.glob('temp*_input'):
                t = contents(f)
                if t.isdigit():
                    temps.append(int(t)/1000)
    current = next((l[3:] for l in contents('/proc/self/cgroup').splitlines()
                    if l.startswith('0::')), '')
    cg = Path('/sys/fs/cgroup')/current.lstrip('/')
    def counter(file):
        value = contents(cg/file)
        return int(value) if value.isdigit() else None
    writes = [int(field[7:]) for field in contents(cg/'io.stat').split() if field.startswith('wbytes=')]
    return dict(utc=time.strftime('%FT%TZ', time.gmtime()), free=shutil.disk_usage(work).free,
                available=min(headrooms, default=None), swap_free=mem.get('SwapFree'),
                cpu_c=max(temps, default=None), load1=os.getloadavg()[0], write_bytes=sum(writes) if writes else None,
                group_ram=counter('memory.current'), group_peak=counter('memory.peak'),
                group_swap=counter('memory.swap.current'))


class Monitor:
    def __init__(self, work, reserve):
        self.work = work
        self.host, self.limits = topology()
        self.reserve = reserve
        self.snapshots = []

    def capture(self):
        data = sample(self.work, self.limits)
        self.snapshots.append(data)
        return data

    def guard(self, disk, ram, workers=1):
        point = self.capture()
        must(workers <= self.host['cpu_limit'], 'requested workers exceed available physical cores or quota')
        must(point['free'] >= self.reserve+disk, 'insufficient scratch space above reserve')
        if self.host['os'] == 'Linux':
            must(point['available'] is not None, 'missing Linux memory telemetry')
        must(point['available'] is None or point['available'] >= ram, 'insufficient RAM headroom')

    @contextlib.contextmanager
    def watch(self, path):
        done = threading.Event()
        self.snapshots.clear()
        self.capture()

        def observe():
            while not done.wait(5):
                self.capture()

        thread = threading.Thread(target=observe, daemon=True)
        thread.start()
        try:
            yield
        finally:
            done.set()
            thread.join()
            self.capture()
            save(path, self.snapshots)


@contextlib.contextmanager
def locked(path, reserve_gib=0):
    must(reserve_gib >= 0, 'negative reserve')
    global _lock_fds
    work = path.resolve()
    percent = int(os.environ.get('OP02_RESERVE_PERCENT', '0'))
    must(0 <= percent < 100, 'invalid disk reserve percentage')
    must(not work.is_relative_to(ROOT) and not ROOT.is_relative_to(work),
         'use a dedicated directory separate from the source tree')
    work.mkdir(parents=True, exist_ok=True)
    with (work/'.op02.lock').open('a') as handle:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        disk = shutil.disk_usage(work)
        old, _lock_fds = _lock_fds, (handle.fileno(),)
        try:
            floor = max(16*GIB, (disk.total*percent+99)//100)
            yield Monitor(work, max(reserve_gib*GIB, floor))
        finally:
            _lock_fds = old


def lean_env(objects):
    env = dict(os.environ, LEAN_NUM_THREADS='1', ELAN_TOOLCHAIN=check.TOOLCHAIN)
    for name in ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT']:
        env.pop(name, None)
    if objects is not None:
        env['LEAN_PATH'] = str(objects)
    return env


def toolchain():
    global _bin
    env = lean_env(None)
    for command in ('lean', 'lake', 'leanchecker', 'c++'):
        must(shutil.which(command), f'missing {command}')
    version = sp.check_output(['lean', '--version'], text=True, env=env)
    must('version 4.34.1,' in version and COMMIT in version, version)
    _bin = Path(sp.check_output(['lean', '--print-prefix'], text=True, env=env).strip())/'bin'
    for binary in ['lean', 'leanchecker', 'lake']:
        must((_bin/binary).is_file(), binary)
    return version.strip()


def run(root, env, log, *args):
    start = time.monotonic()
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open('wb') as stream:
        if _bin and args[0] in ('lean', 'leanchecker'):
            args = (_bin/args[0], *args[1:])
        proc = sp.Popen(args, env=env, cwd=root, stdout=stream, stderr=sp.STDOUT,
                        pass_fds=_lock_fds)
        try:
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        except BaseException:
            proc.terminate()
            proc.wait()
            raise
        os.fsync(stream.fileno())
    stats = dict(exit=proc.returncode, seconds=round(time.monotonic()-start, 3),
                 cpu_s=round(usage.ru_utime+usage.ru_stime, 3),
                 max_rss_bytes=usage.ru_maxrss*(1 if sys.platform == 'darwin' else 1024),
                 log_sha256=sha(log))
    save(log.with_suffix('.json'), stats)
    text = log.read_text(errors='replace')
    must(not proc.returncode, f'{log} failed ({proc.returncode})\n{text[-600:]}')
    return text, stats
