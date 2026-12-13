# Linear terminals at weights eight and ten after the W comparison

Use the [primary and W reduction](primary-w-half.md) at $n=2^{30}$,
$k=2^{29}$, $A=723060000$, $D=k-1$, $\gamma=A-D+4=186189093$.
The grid is injective over a prime field with $p\ge P_{\rm BLS}$.
Positive interleaving widths are handled by scalar packing.
Suppose the surviving primitive irreducible factor has last degree
one. This note excludes the following cases from an overflow.

| Weight $w$ | Total degree $d$ |
|---:|---|
| 8 | 17 through 20 |
| 10 | 8 through 10 |

Only these seven terminal cases are proved here. They need neither
the additional grade restrictions nor lower bounds on hit contact
from W. We treat all regular solutions of the given factor having
at least $A$ hits. Write $\Delta=dD-w+e$ for discounted degree with
weights $1,D,D-1,\ldots,D-4$ on $X,Y_0,\ldots,Y_4$ and $e\ge0$.
The forward order $g$ at a site is between zero and $d+w$ by
[primitivity](top-jet-contact.md#two-applications-and-the-formal-boundary).
The [separant estimate](dual-sixteenth.md#the-dual-comparison) gives
a sum at most $\Delta+\gamma$ on any $A$ selected hits.

## Six single comparisons

Use the [signed test](repriced-half.md#signed-tests) with caps
$(W,v,c,C)$ on weight, jet degree $t$, last exponent and grade
$3t+2x$ where $x$ counts positive slots. For each exact grade
$3d\le\mu\le\min(5d,3d+2w)$ use the multiplier caps
$(W-w,v-d,c-1,C-\mu)$. The range follows from $x\le t,w$.
Write $Z,P,U$ for source count and sums of degrees and weights,
$R$ for the [exact enlarged rank](triangular-contact.md#formula)
and use primes for the multiplier support.

The physical parameters are as follows. For the first five rows
use [the earlier profiles](nine-moment-half.md#signed-comparisons)
with their original reference agreement counts. The last row uses
a smaller support directly at $A$.

| $d$ | $w$ | $(m,W,v,c,C)$ | Centre $j$ | Reference $A_0$ | Floor at $A$ |
|---:|---:|---|---:|---:|---:|
| 18 | 8 | $(2513750,1965150,3400000,385650,11970050)$ | 14 | 723080000 | 38146 |
| 19 | 8 | $(2517750,1947150,3400000,385650,11910050)$ | 14 | 723120000 | 91401 |
| 20 | 8 | $(2517750,1947150,3400000,385650,11910050)$ | 15 | 723080000 | 200322 |
| 8 | 10 | $(2504000,1550000,3400000,285000,11987500)$ | 6 | 723120000 | 285684 |
| 9 | 10 | $(2504000,1550000,3400000,285000,11987500)$ | 7 | 723080000 | 228923 |
| 10 | 10 | $(7825,4843,10625,890,37460)$ | 8 | 723060000 | 60653 |

Select the price $\alpha$ by the linked rule at $A_0$ and zero
excess, with $b=m+j\alpha$. Check $0<\alpha\le\lfloor Z'/(Z-Z')\rfloor$
and $b>(\alpha+1)(d+w)$. At orders $b-\alpha g$ the signed surplus is
$$
 F(A,e)=(bA-\alpha(\Delta+\gamma))(Z-Z')-D(P-P')+U-U'
 +\Delta Z'-n\max_{0\le g\le d+w}
 \big(R(b-\alpha g)-R'(b-(\alpha+1)g)\big).
$$
With these prices fixed, the excess slope $Z'-\alpha(Z-Z')$ is
nonnegative. The slope in agreements $(b-\alpha)(Z-Z')$ is the
normalization denominator, so the floor at zero excess changes
by exactly $A-A_0$. The verifier recomputes 108 grades and 2572
integer contacts. The last row has minimum at
$(\mu,g,\alpha,b)=(45,9,111,8713)$.

Thus in each case one auxiliary cuts the irreducible factor properly
on all regular trajectories. Its degree and weight fit the allowed
aggregate pair $(260000000,156000000)$ with no exceptions.

## Degree seventeen at weight eight

Apply the [degree-seventeen argument](seventeen-linear.md) directly
at the smaller of its two agreement counts. For $e\ge600000000$ the
signed chain gives a minimum normalized floor of 5494. For smaller
excess, 303 duals with 665099 local states give minimum floor 470525.
The non-tight and weighted floors are 8955 and 15956 for lower
grade 51 and 2324 and 4618 for lower grade 56. The two half supports
together have degree and weight caps $(6897440,3748800)$, and at most
14 excluded roots fit the exception allowance. The large-excess
alternative uses one full support. Its regular population and that of
the small-excess alternative are each at most
$4256121536016157611667414901888778254$, including any exclusions,
strictly below the remaining population required by W.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/linear_w_half.py)
from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/linear_w_half.py
