# Half-rate safety at 722,500,000 agreements

For **every** injective grid of size $n=2^{30}$ over a prime field
of size $p\ge P_{\rm BLS}$, dimension $k=2^{29}$, arbitrary received
word and any positive interleaving width, the list through
**351,241,824 errors** contains at most $\lfloor p/2^{128}\rfloor$
messages. The first failure is therefore at least **351,241,825**.
This improves the [previous written bound](combined-7228.md) by
300,000. The exact first failure and end-to-end Lean proof remain open.

## Using two agreement counts

A list with 722500000 hits per message also qualifies at 722000000.
The [smaller marking](residual-synthesis.md) lets us compare different
factors of the same interpolant using unequal powers. After excluding
the split cases we can ask a different question of the larger marking.
Does even one of the surviving trajectories escape a chosen cofactor
section? If it does, we get a degree test on the factor. That test
keeps the whole population, including the trajectories on the section.

Suppose the list exceeds its budget. The [primary reduction](primary-7225.md)
using these two steps forces a single irreducible fourth-order equation
with at least
$$
 R=146759943553630590310599705471681762236
$$
distinct regular solutions from this list. Its last degree $q$,
derivative weight $w$ and total jet degree $d$ belong to the
following 36 triples. Each maximum includes the exceptional roots
from the indicated comparison.

| $q$ | $w$ | $d$ | Proof | Regular population at most |
|---:|---:|---|---|---:|
| 1 | 8 | 21–33 | [Affine orders and Newton polygons](eight-ungraded.md) | 91284449783346545738035165805226683 |
| 1 | 9 | 24–27 | [Signed and moment tests](signed-7225.md) | 8753543108467532390229449244686745654 |
| 1 | 9 | 28–30 | Affine orders below | 26144453923923397110647251048833024 |
| 1 | 10 | 22–27 | [Signed and moment tests](signed-7225.md) | 3770150273819465109511321220407956876 |
| 2 | 10 | 22–27 | [Signed and moment tests](signed-7225.md) | 7540300547638930219022642440815913697 |
| 1, 2 | 11 | 22–23 | [Retained degree and grade](eleven-middle.md) | 2337029014807832018086640180936048660 |

## Three final linear cases

Use [the affine orders](eight-ungraded.md#the-affine-orders) at
**weight nine**. Put $A=722500000$, $D=k-1$, $\gamma=A-D+4$.
Write $\Delta=dD-9+e$ with $e\ge0$. At each site of contact $g$
use order $b-\rho g$ with $b=m+\rho j$. Use caps
$(m,W,v,c)=(140000,120492,188109,24727)$.
Write $Z,T,U,R_0$ for the count, degree sum, weight sum and rank
on $(W,v,c)$ and prime them on the multiplier support
$(W-9,v-d,c-1)$. Set $z=Z-Z'$. The signed comparison at $e=0$ is
$$
 \begin{aligned}
 L&=(Ab-\rho(dD-9+\gamma))z-D(T-T')+U-U'+(dD-9)Z',\\
 L&>n\max_{0\le g\le d+9}
 [R_0(b-\rho g)-R_0'(b-(\rho+1)g)] .
 \end{aligned}
$$
The right side covers every contact by primitivity. Each row has
$b>(\rho+1)(d+9)$ and $Z'-\rho z>0$, the slope in $e$.
Thus the test gives a proper section for every discounted degree.
The final column rounds down the margin divided by $(b-\rho)z$.

| $d$ | $j$ | $\rho$ | Maximizing $g$ | Floor |
|---:|---:|---:|---:|---:|
| 28 | 21 | 1989 | 21 | 675630 |
| 29 | 22 | 1999 | 21 | 843354 |
| 30 | 22 | 1942 | 22 | 1009940 |

Use the [linear population bound](linear-last-half.md#population-charge-and-replay)
with filtration $(d-1,6)$ and the one section of caps $(188109,120492)$.
The largest charge is at degree 30. This completes the table.
Its maximum is smaller than $R$ by
$138006400445163057920370256226995016582$. This contradiction proves
the claimed safety.

## Reproduction

The [combined checker](../../../scripts/probes/fourth_order_lists/combined_7225.py)
replays all three new affine rows and checks equality of the case sets,
charges and radius arithmetic. The second command additionally runs
the residual census, primary reduction and three new terminal verifiers.
The earlier results cited in the residual census have separate checks.

    python3 -B scripts/probes/fourth_order_lists/combined_7225.py
    python3 -B scripts/probes/fourth_order_lists/combined_7225.py --full
