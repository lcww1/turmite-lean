"""cs_mode_nfa.py -- step 4, mode CS: create a disposable case-sensitive APFS disk image under IMAGE_DIR, attach it at
the empty directory IMAGE_DIR/mnt (-nobrowse), run guard_controls_nfa.py with its WORKDIR ON THE IMAGE (so the whole
replica, its docs/ included, lives on the case-sensitive volume) and its OUTDIR on the scratch volume, and detach the
image at the end -- also when the guard script fails or raises.

Usage:
  python3 -I cs_mode_nfa.py IMAGE_DIR OUTDIR -- GUARD_SCRIPT GUARD_OPTIONS...
  (the guard script is called as: GUARD_SCRIPT IMAGE_DIR/mnt/work OUTDIR/guard GUARD_OPTIONS...)

IMAGE_DIR and OUTDIR must not exist yet. Writes ONLY: IMAGE_DIR/nfa_cs.dmg (the image file), IMAGE_DIR/mnt (the mount
point; an empty directory once detached), OUTDIR/hdiutil_log.txt (every hdiutil command with its exit status and its
complete output), OUTDIR/guard/ (what the guard script writes), and whatever the guard script writes on the image.
Processes: hdiutil (create, attach, detach; no privileges), the guard script. Exit status: the guard script's, or 3
when the image cannot be created or attached (nothing else is tried), or 4 when it cannot be detached.
"""
import os, subprocess, sys, time

img_dir, out_dir = (os.path.realpath(os.path.abspath(p)) for p in sys.argv[1:3])
assert sys.argv[3] == '--', 'usage: IMAGE_DIR OUTDIR -- GUARD_SCRIPT GUARD_OPTIONS...'
guard, guard_options = sys.argv[4], sys.argv[5:]
assert not os.path.lexists(img_dir) and not os.path.lexists(out_dir), 'IMAGE_DIR and OUTDIR must not exist yet'
os.makedirs(img_dir)
mnt = os.path.join(img_dir, 'mnt')
os.makedirs(mnt)
os.makedirs(out_dir)
image = os.path.join(img_dir, 'nfa_cs.dmg')
LOG = open(os.path.join(out_dir, 'hdiutil_log.txt'), 'x', encoding='utf-8')


def stamp():
    return time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime())


def say(line):
    LOG.write(line + '\n')
    LOG.flush()
    print(line, flush=True)


def hdiutil(*argv):
    t = time.time()
    r = subprocess.run(['hdiutil', *argv], capture_output=True, text=True)
    say(f'$ hdiutil {" ".join(argv)}\n  exit {r.returncode} ({time.time() - t:.1f} s) [{stamp()}]\n  stdout: {r.stdout!r}\n'
        f'  stderr: {r.stderr!r}')
    return r


say(f'cs_mode_nfa.py -- {stamp()}; image {image}; mount point {mnt} (empty: {not os.listdir(mnt)})')
r = hdiutil('create', '-size', '64m', '-fs', 'Case-sensitive APFS', '-volname', 'NFA_CS', image)
if r.returncode != 0 or not os.path.isfile(image):
    say('STOP: hdiutil create failed; nothing else is tried')
    sys.exit(3)
r = hdiutil('attach', image, '-mountpoint', mnt, '-nobrowse')
if r.returncode != 0 or not os.path.ismount(mnt):
    say(f'STOP: hdiutil attach failed (mount point is a mount point: {os.path.ismount(mnt)}); nothing else is tried')
    if os.path.ismount(mnt):
        hdiutil('detach', mnt)
    sys.exit(3)
say(f'attached: {mnt} is a mount point; device {os.stat(mnt).st_dev} (the scratch directory: {os.stat(img_dir).st_dev})')
code = None
try:
    p = subprocess.run([sys.executable, '-I', guard, os.path.join(mnt, 'work'), os.path.join(out_dir, 'guard'),
                        *guard_options])
    code = p.returncode
    say(f'guard script exit status {code} [{stamp()}]')
finally:
    r = hdiutil('detach', mnt)
    if r.returncode != 0:
        time.sleep(3)
        r = hdiutil('detach', mnt)
    detached = not os.path.ismount(mnt)
    say(f'after detach: {mnt} is a mount point: {not detached}; the directory holds {os.listdir(mnt)}; '
        f'image file {image} {"present" if os.path.isfile(image) else "ABSENT"} '
        f'({os.path.getsize(image) if os.path.isfile(image) else 0} bytes)')
    LOG.close()
if not detached:
    sys.exit(4)
sys.exit(code if code is not None else 1)
