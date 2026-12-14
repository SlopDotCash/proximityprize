# Signed comparisons at 722,400,000 hits

In the [packed half-rate setting](primary-7224.md), fix one primitive
irreducible fourth-order equation of jet degree $d$, derivative weight
$w$ and last degree $q$. With $n=2^{30}$, $k=2^{29}$, $D=k-1$ and
$A=722400000$, the following bounds apply to distinct regular
trajectories of degree at most $D$ hitting the centre at least $A$ times.

| $w$ | $q$ | $d$ | Uniform upper bound |
|---:|---:|---:|---:|
| 9 | 1 | 24 | 7757159263955670273527207422825267248 |
| 10 | 1 | 22–25 | 3483333523781768938314996249002120584 |
| 10 | 2 | 22–25 | 6966667047563537876629992498004241117 |

Use the [coefficient, moments and signed quotient](signed-7225.md#one-coefficient-and-the-moment-rows)
with $\alpha=A/n$ and $\gamma=A-D+4=185529093$. The lower cutoff
requires fresh comparisons. In particular the old grade test for
$(w,d)=(10,25)$ is omitted. Both last degrees must cover grades
94 and 95 whenever allowed by the coefficient.

For retained degree $d_0\le21$ use the same 722,000,000-hit
subsets and charge at actual degree. For $22\le d_0\le25$ keep the
eight-interval support and curvature bounds from 722,000,000 hits.
The displacement decreases and the surplus increases by
$320000\cdot400000 Z$. Recheck the moment prices and successive
intervals with the new $A,\alpha,\gamma$, including the weakened
constant $(d_0-1)D+A-6$. The replay checks 1,208 partitions and
567,386 local states, using at most six sections per partition.

In addition to the previous signed patterns in this range, send
$r=8$ with sixteen ones, $r=5$ with four fives, and every remaining
$r=10$ partition of 15 without singleton groups to the signed test.
Restore all admissible singleton groups. For each resulting partition
$\pi$, test every integer grade from
$\max(3d,3(r+\sum\pi)+2r)$ through $3d+2w$ inclusive. Recompute
both $F_0$ and the full-fibre budget $n-A+D+E_i$ at the new cutoff.
The 108 [price rows](../../../scripts/probes/fourth_order_lists/signed_7224.json)
use the [same format and normalization](signed-7225.md#signed-rows-and-population).
The table counts both alternatives whenever a centred charge is used.

| $w$ | $d$ | Signed comparisons | Minimum rounded margin |
|---:|---:|---:|---:|
| 9 | 24 | 32 | 17288032 |
| 10 | 22 | 0 | — |
| 10 | 23 | 20 | 51412749 |
| 10 | 24 | 98 | 6160726 |
| 10 | 25 | 330 | 1314386 |

All signed supports fit the original moment caps. Retaining the
previous section allowances of 59 and 19 and the $2d$ exceptional
trajectories gives the population bounds above. This is a written
reduction with an exact arithmetic [verifier](../../../scripts/probes/fourth_order_lists/signed_7224.py)
for these triples only. Run from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/signed_7224.py
