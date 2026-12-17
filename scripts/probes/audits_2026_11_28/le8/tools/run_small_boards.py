
import sys as _sys

if len(_sys.argv) < 2 or (__name__ == "__main__" and len(_sys.argv) > 2):
    _sys.exit("usage: run_small_boards.py PROBE_DIR")

import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
sys.path.insert(0, sys.argv[1])
import probe_rotated_locator_union as r
with TemporaryDirectory() as t:
    exe = Path(t) / 'ov'
    run(['c++', '-O3', '-std=c++20', str(r.SOURCE), '-o', str(exe)], check=True)
    r.check_small_board(exe, 8, 2, 3)
    r.check_small_board(exe, 16, 4, 5, expand=True)
    r.check_small_board(exe, 32, 8, 5)
    # extra: 32-board with two antipodal anchors (reserved=2), as used for the extra-anchor pair
    r.check_small_board(exe, 32, 2, 5)
    r.check_small_board(exe, 32, 4, 5)
    print('small boards OK')
