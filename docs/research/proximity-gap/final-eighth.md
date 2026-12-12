# Separating reducible cubics at eighth rate

At $n=2^{30}$ and $k=2^{27}$ on every injective grid over a prime
field $p\ge P_{\rm BLS}$ and at every positive interleaving width,
at most $\lfloor p/2^{128}\rfloor$ words have **310,710,570 agreements**
or more with a fixed centre. Thus **763,031,254 errors** are safe
and the first failure is at least **763,031,255**. This improves
[the strict graph profile](strict-graph.md) by one error.
This is a computer-assisted written proof. The exact crossing remains open.

## Which products need the final auxiliary?

Use $A=310710570$ throughout, $D=k-1$ and $\gamma=A-D+4$.
Keep the packed scalar argument, primary support and
[deletion tests through Middle](decreasing-cap.md#three-stages-of-deletion).
The minimum primary agreement parameter is $310689521$. The primary
cutoff at $A$ exceeds the required cutoff by $49993654$.
The weakest Early and Middle margins are $200605882381432413212$
and $9772032750573455141205232039832$. The remaining degree triples
$(d,w,q)$ consist of 2,557 ordinary cells and two additional cells
$(28,18,3)$ and $(29,18,3)$, as before.

In either additional cell stop immediately if the squarefree product
is reducible. Each constituent involves the last slot. A proper
partition of three therefore has a linear constituent. Let $T$ be
the [finite Taylor graph charge](finite-taylor-graph.md#eighth-rate-certificate)
for an individual constituent and $P$ the maximum sum of such charges
over all feasible partitions. Bound the regular population by
$$
 \max_{b,i}\left(T(i,b,1)+P(d-i,18-b,2)\right),\qquad
 4\le b\le10,\quad
 \lceil b/4\rceil\le i\le d-\lceil(18-b)/4\rceil .
$$
These ranges include every possible split by additivity of the
three degrees. Intersections of distinct constituents are already
covered by the initial singular charge.

| $d$ | Regular ceiling | Ceiling with other costs |
|---:|---:|---:|
| 28 | 39527945914409417115869471168088275083 | 40677666966049947509360551585592267188 |
| 29 | 41372009586192897464782003041875253743 | 42514942679632932592625868505962213676 |

For an irreducible cubic of degree 28 with positive-slot degree
$x(G)\le10$ retain the [strict graph bound](strict-graph.md#base-subtraction).
The ceiling including the other costs is
$152060078988022001742420265325391763288$.
In every remaining case a successful Final comparison removes the
entire product. Thus only the empty terminal cell needs to pay
for this cut.

## The enlarged Final support

Take
$$
 (m,W,v,c,x)=(410000000,494264430,951200000,77233340,426310210).
$$
Here $x$ caps positive-slot degree. Use $(d,\mu)=(28,11)$ when
$d=28$ and $x(G)\ge11$, and $(29,0)$ throughout degree 29.
The [clipped quotient calculation](decreasing-cap.md#decreasing-the-cap)
applies with the [affine checks](strict-graph.md#numerical-application)
for both pairs. Explicitly, put
$$
 h_j=W+1-18j,\quad r_j=c+1-3j,\quad x_j=x-\mu j,\quad
 L_j=mA+W-j(dD+\gamma).
$$
At both ends of $1\le j\le\lfloor c/3\rfloor$ the verifier checks
$$
 h_j>4r_j>0,\quad h_j-1\le2x_j,\quad h_j-x_j-1-3r_j\le0,
 \qquad D(h_j-1)\le L_j\le L_j+\gamma\le D(v-dj).
$$
Thus only the sign change of $h_j-x_j-1$ requires a split.
With $Z_j$ the positive-slot count and $X_j$ its number-of-parts
moment, sum $Z_j,jZ_j,X_j$ on each side by residues modulo twelve.
Subtract the upper loss
$$
 \gamma\sum_j\left[(1+(L_j+\gamma/2)/D)Z_j-X_j\right]
$$
from the corrected source surplus. The resulting lower margins
in order of increasing $d$ are
$$
 \frac{188863325848844231938416303523900556262003213746653291874}{134217727},
 \qquad
 \frac{8309820480281690730200117249328048425717714689847131966072190}{19173961}.
$$
Both are positive. At one fewer agreement the upper margin in
the degree-28 test is
$-3854000212980670438377128696578796755597809462678148605536/134217727$.
This is a limitation of the specified comparison.

## Population and characteristic

Use [the previous charge formula](decreasing-cap.md#population-and-characteristic)
with the Final term replaced by
$\mathbf1_{q=0}J_{\rm Final}(29,18)$.
The aggregate chart caps $(29,19)$ cover both irreducible cases
by the nonnegative mixed-degree coefficients. Even the individual
charts have both caps at least nineteen, so the enlarged equation
has [starting level](differential-cuts.md#which-charts-have-these-level-bounds)
at most $\lceil951200000/19\rceil=50063158<k-2600$.
The earlier raw caps including twice the primary caps are also
below $k-2600$. The verifier checks $6A\ge n$, $7(A-k)\ge n$,
$0<A-D<n/4$, the interpolation characteristic bounds, the
159,548 cofactor comparisons and all four graph polarizations.
The selected charges are below $10^{44}$ with $7^4\cdot10^{44}<2^{250}<p$.

| Maximizing triple by last degree | Rounded ceiling |
|---|---:|
| $(0,0,0)$ | 150998967054193673664274981367870423701 |
| $(72,16,1)$ | 150830177944089649512013184274275493733 |
| $(49,16,2)$ | 152068056171006029568575581539122416769 |
| $(23,19,3)$ | 152486489623170883456861106523299044836 |
| $(32,17,4)$ | 150957150945532860688214845365369325096 |

The largest ceiling leaves $1608697998787772971961048003602479649$
below the minimum sponsor budget. Run the
[verifier](../../../scripts/probes/fourth_order_lists/final_eighth.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/final_eighth.py
~~~
