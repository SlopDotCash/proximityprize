
import sys as _sys

if len(_sys.argv) < 2 or (__name__ == "__main__" and len(_sys.argv) > 2):
    _sys.exit("usage: run_order128_boards.py PROBE_DIR")

import sys, time
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
sys.path.insert(0, sys.argv[1])
import probe_rotated_locator_union as r
cases = [(64, 8, 4), (64, 4, 4), (64, 2, 4), (128, 8, 3), (128, 2, 3), (128, 4, 3), (128, 8, 4)]
with TemporaryDirectory() as t:
    exe = Path(t) / 'ov'
    run(['c++', '-O3', '-std=c++20', str(r.SOURCE), '-o', str(exe)], check=True)
    for order, reserved, size in cases:
        t0 = time.time()
        r.check_small_board(exe, order, reserved, size)
        print('  time', round(time.time() - t0, 1), flush=True)
    print('order-64/128 boards OK')
