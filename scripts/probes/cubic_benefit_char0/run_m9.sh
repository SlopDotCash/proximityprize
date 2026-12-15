#!/bin/bash
# n = 32, m = 9: one-full profiles with |A1| = 9 (full), |A2| = 8, |A3| >= 6, i.e. (9,8,6),
# (9,8,7), (9,8,8).  (Timing tests: the |A2| = 7 branch, profile (9,7,7), costs ~5.3 s per
# representative (~82 CPU-hours) and the zero-full branch (8,8,7+) more than 30 s per
# representative; neither was run.)
if [ "$#" -ne 0 ]; then
  echo "Usage: run_m9.sh" >&2
  exit 2
fi
cd "$(dirname "$0")"
./run_chunks4.sh 32 9 23 reps_32_9.txt 12 j32m9a8 8 8
echo "M9 ALL DONE"
