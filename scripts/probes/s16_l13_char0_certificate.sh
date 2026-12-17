#!/bin/bash
# Lane 13: rigorous characteristic-0 certificate for the non-generic triples of a census dump.
#
# usage: s16_l13_char0_certificate.sh <census-binary> n d dumpfile
#
# The dump lists every triple with delta1 below generic at one prime p0 (with that delta1).
#  (1) delta1 over Q(zeta_n) >= delta1 mod p for every p = 1 mod n: a syzygy over the number field
#      can be scaled to be integral and primitive at a prime above p, and reduces to a nonzero
#      syzygy of the same product degree.  So triples absent from the dump are generic in
#      characteristic 0, and listed triples have delta1(char 0) >= the listed value.
#  (2) "delta1 <= D mod p" says that all maximal minors of a matrix with c = 3 (D - d + 1)
#      columns vanish modulo a prime above p.  The entries are elementary symmetric functions of
#      d roots of unity, of absolute value <= B = binom(d, d/2) in every embedding, so each
#      minor has absolute norm <= (sqrt(c) B)^(c phi(n)) (Hadamard).  If the minors vanish
#      modulo primes above K distinct rational primes whose product exceeds that bound, they
#      vanish in characteristic 0.
# The script picks K primes just below 2^31 with product above the bound for the worst case
# c = 3 (floor(3d/2) - d) (D = generic - 1), and reruns the census binary in verify mode at each.
# The certificate holds iff every line reports same = listed.
set -euo pipefail
if [[ $# != 4 || ! -s "$4" ]]; then
    echo "Usage: $0 census-binary n d nonempty-dumpfile" >&2
    exit 2
fi
BIN=$1; N=$2; D=$3; DUMP=$4
primes=$(python3 - "$N" "$D" <<'PY'
import sys
from math import comb, log2, gcd
n, d = int(sys.argv[1]), int(sys.argv[2])
if not (2 <= d and 3 * d <= n <= 31):
    sys.exit("Expected 2 <= d, 3d <= n <= 31")
phi = sum(1 for a in range(1, n + 1) if gcd(a, n) == 1)
c = 3 * ((3 * d) // 2 - d)
bits = c * phi * log2(c ** 0.5 * comb(d, d // 2))
def isp(m):
    if m % 2 == 0: return False
    i = 3
    while i * i <= m:
        if m % i == 0: return False
        i += 2
    return True
ps, tot, p = [], 0.0, ((2**31 - 2) // n) * n + 1
while tot <= bits + 1:
    if isp(p): ps.append(p); tot += log2(p)
    p -= n
print("# n=%d d=%d phi=%d columns=%d norm bound 2^%.1f, %d primes with product 2^%.1f" % (n, d, phi, c, bits, len(ps), tot), file=sys.stderr)
print(*ps)
PY
)
listed=$(awk 'END {print NR}' "$DUMP")
echo "certificate n=$N d=$D dump=$(basename "$DUMP") listed=$listed"
for p in $primes; do
    report=$("$BIN" verify "$N" "$D" "$p" "$DUMP")
    echo "$report"
    if [[ "$report" != *" listed=$listed same=$listed lower=0 higher=0 "* ]]; then
        echo "Verification failed at p=$p" >&2
        exit 1
    fi
done
