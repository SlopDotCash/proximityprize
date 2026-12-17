# Parallel matchings in a longest-line pencil

Under the [line-pencil assumptions](affine-line-pencils.md), suppose
the field has characteristic different from two and five. A longest
line of at least four sites in a noncollinear 32-site configuration
forces **$D=1376-M\ge15$**. This includes the odd-characteristic
budget range $1128\le\lfloor q/2^{128}\rfloor\le1412$ since no
power of five occurs there. The argument through $D\ge10$ needs
only odd characteristic.

## Four directions on six affine sites

Six distinct affine sites cannot support four edge-disjoint perfect
matchings in four different directions. Indeed two such matchings
form an alternating six-cycle. By an affine change the vertices in
order are
$$
(0,0),\ (0,1),\ (1,1),\ (1,y),\ (x,y),\ (x,0).
$$
In particular $x\ne0$. Every perfect matching on the remaining edges
is either the three opposite pairs or a cyclic relabelling of
$02,35,14$. In the second case start the normalization at the
corresponding cycle vertex. Parallelism gives $-y=x-1$ and $y-1=x$,
hence $2x=0$. Thus only the three opposite pairs can form a third
matching. The remaining edges form two disjoint triangles.

## Local census

For a plane with $x$ sites through a longest line of size $d\ge4$,
normalize its lower charge by multiplying by $(32-d)/(x-d)$.
The [checker](../../../scripts/probes/probe_plane_long_matchings.py)
repeats the original profile enumeration. The only rows of normalized
cost at most fourteen have $(x,d,a)$ in the table, where $a$ counts
full triple lines.

| $x$ | $d$ | $a$ | Normalized lower bound |
|---:|---:|---:|---:|
| 10 | 4 | 12 | $38/3$ |
| 11 | 4 | 14 | $32/5$ |
| 11 | 4 | 15 | $17/2$ |
| 11 | 5 | 14 | $257/20$ |
| 11 | 5 | 15 | $121/16$ |

Send the longest line of this plane to infinity. If $r$ triples
meet it and $q$ lie entirely among the $n=x-d$ affine sites,
$$
r+q=a,\qquad r\le d\lfloor n/2\rfloor,\qquad r+3q\le\binom n2.
$$
Indeed each infinity site supplies a matching of affine pairs,
with all matchings and the wholly affine triples using disjoint
pairs.

For $(10,4,12)$ we have $q\le1$. At $q=0$ four perfect matchings
are required. At $q=1$ three perfect matchings leave two disjoint
triangles. The affine triple consumes one and the remaining
triangle cannot supply the two disjoint pairs required in the
fourth direction. For $(11,5,14)$ and $(11,5,15)$ we have $q=0$,
so at least four directions again supply perfect matchings.

For $(11,4,14)$ the table rows have all eleven sites covered by
triples, and $q=2$ or $3$. The four infinity degrees are at most
three and sum to $r$, while the seven affine degrees are at most
five and sum to $2r+3q$. Over positive degrees the maximum sum of
their binomial coefficients $\binom{d_i}2$ is 68 or 70 respectively.
This improves the normalized price to at least $83/5$.

## Fifteen triples on eleven sites

For $(11,4,15)$ we have $q=3$, $r=12$, with every affine pair
used. Each affine site is on at most four matching edges, so it
is on at least one affine triple. Three triples covering seven
sites either have a common center or form a chain, with the
middle triple meeting the two others in distinct sites. In the
first case all matchings are perfect on the six noncentral points,
already impossible.

In the chain the two intersection sites have triple degree four,
the other five affine sites degree five and the four infinity sites
degree three. Thus the intersection sum is 74, improving the
normalized bound to $51/5$. In particular this already exceeds
nine, regardless of characteristic five.

For the stronger result label the affine triples $012,034,156$.
There are only two partitions of the remaining twelve edges into
four matchings, interchanged by swapping 3 and 4. The checker
enumerates them. Use the representative
$$
(05,23,46),\quad(06,24,35),\quad
(13,26,45),\quad(14,25,36).
$$
Normalize $0=(0,0)$, $1=(1,0)$, $2=(a,0)$, $3=(0,1)$,
$4=(0,b)$, $5=(x,y)$, $6=(u,v)$. Here $a,b$ are different
from zero and one, and $0,1,3$ are noncollinear since $012$
is a full triple. The first two directions imply
$$
x+ay=0,\quad u+av=ab,\quad bu+av=0,\quad bx+ay=a.
$$
Hence $(x,y,u,v)=(a,-1,-ab,b^2)/(b-1)$. The third direction
implies $x+y=b$ and $u+v=a$, so
$$
a=b^2-b+1,\qquad b^2=a(2b-1).
$$
The fourth implies $bu+v=1$, giving $b^2(1-a)=b-1$.
Substitution yields $b^3=-1$. Since
$(b+1)(b^2-b+1)=0$ and $a\ne0$, we get $b=-1$ and $a=3$.
Now $b^2=a(2b-1)$ gives $10=0$, impossible in the stated
characteristics.

This removes every row of normalized charge at most fourteen.
The planes through the longest line partition the $32-d$ sites
off it. Summing the normalized inequalities gives $D>14$, as
claimed.

## Replay

    python3 -B scripts/probes/probe_plane_long_matchings.py
    python3 -BO scripts/probes/probe_plane_long_matchings.py

The script checks the inventory, matchings and degree extrema.
[PlaneParallelMatchings.lean](../../../ArkLib/Research/ProximityGap/Frontier/PlaneParallelMatchings.lean)
verifies the alternating-cycle contradiction and the characteristic
obstruction from the seven chain equations. The normalizations and
their application to the pencil remain written.
