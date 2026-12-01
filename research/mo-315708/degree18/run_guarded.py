"""Run a checkpointed job under a wall limit, AC-power and free-space checks."""

import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
from time import monotonic


MINIMUM_FREE = 30 * 1024**3


def stop_reason():
    if shutil.disk_usage(Path.cwd()).free < MINIMUM_FREE:
        return 'free space dropped below 30 GiB'
    supply = subprocess.run(
        ['/usr/bin/pmset', '-g', 'batt'], capture_output=True, text=True, timeout=5)
    if supply.returncode or not supply.stdout.startswith("Now drawing from 'AC Power'"):
        return 'AC power unavailable'
    return None


def stop(child, reason):
    print(f'Stopping checkpointed job because {reason}.', file=sys.stderr, flush=True)
    os.killpg(child.pid, signal.SIGTERM)
    try:
        child.wait(timeout=5)
    except subprocess.TimeoutExpired:
        os.killpg(child.pid, signal.SIGKILL)
        child.wait()


def run(seconds, command):
    start = monotonic()
    if reason := stop_reason():
        print(f'Checkpointed job cannot start because {reason}.', file=sys.stderr)
        return 125
    with subprocess.Popen(command, start_new_session=True) as child:
        try:
            while True:
                remaining = seconds - (monotonic() - start)
                if remaining <= 0:
                    stop(child, 'the time limit arrived')
                    return 124
                try:
                    return child.wait(timeout=min(10, remaining))
                except subprocess.TimeoutExpired:
                    if reason := stop_reason():
                        stop(child, reason)
                        return 125
        except BaseException:
            if child.poll() is None:
                stop(child, 'the guard was interrupted')
            raise


def interrupted(signum, _frame):
    raise SystemExit(128 + signum)


if __name__ == '__main__':
    signal.signal(signal.SIGTERM, interrupted)
    raise SystemExit(run(int(sys.argv[1]), sys.argv[2:]))
