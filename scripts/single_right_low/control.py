"""Shared optional checkpoints for the low-length proof and replay processes."""
import os
from pathlib import Path
import subprocess
import sys
import time


def pressure():
    if sys.platform != "darwin" or os.environ.get("SINGLE_RIGHT_MEMORY_GUARD") != "1":
        return False
    return int(subprocess.check_output(
        ["/usr/sbin/sysctl", "-n", "kern.memorystatus_vm_pressure_level"])) > 1


def wait():
    """Pause or stop at a module boundary. No child proof process is killed."""
    stop = os.environ.get("SINGLE_RIGHT_STOP")
    pause = os.environ.get("SINGLE_RIGHT_PAUSE")
    while True:
        if stop and Path(stop).exists():
            print("Stopping at a module boundary", flush=True)
            raise SystemExit(75)
        if (not pause or not Path(pause).exists()) and not pressure():
            return
        time.sleep(30)
