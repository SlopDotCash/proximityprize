# Compatible exchanges at lengths 64 and 128

Let $p$ be prime, $n\mid p-1$ and $B=\lfloor p/2^{128}\rfloor$.
Evaluate degree-below-$k$ messages on any multiplicative coset of order
$n$ in $\mathbb F_p$, in any coordinate order, with any positive
interleaving width. At rate $1/r$ take $k=n/r$. Each rate column gives
the **first integer error count** at which some closed ball contains
more than $B$ codewords. Both budget endpoints are inclusive.

| Length | Minimum budget | Maximum budget | $1/2$ | $1/4$ | $1/8$ | $1/16$ |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 152206384667572 | 488526937079579 | 31 | 48 | 57 | 61 |
| 64 | 488526937079580 | 27767032438524098 | 31 | 49 | 57 | 61 |
| 128 | 209614415175833911804383272254913 | 184239584937908329739504521356773474 | 63 | 97 | 113 | 121 |

This extends [the three-hit exchange argument](exchanged-hits.md),
whose minimum budgets were 172485915256866 and
218670697233063495179375049609398. The improvement uses a new
allocation of charges and the requirement that the third new hit avoid
every removed mark of the same base message. This is a written proof
with finite arithmetic checks. The exact maximum list size at $n/2+2$
hits and the production-length threshold remain open.

## Fixing an outside pair

Normalize the sites to $G=\mu_n$ by scaling the variable. Pack the
components of each message and received value as coefficients of
successive powers of an indeterminate over $\mathbb F_p$. This preserves
joint agreements and distinctness over the rational function field.
Scalar examples embed by setting the remaining components to zero.

Take $k=h=n/2$, $t=h+2$, $e=n-t$. For an arbitrary received word $y$,
mark exactly $t$ hits of each message having at least that many.
Two different messages share at most $h-1=t-3$ marks by the root
bound. Call them neighbors at equality. Fix a base member $f$ with
marks $A$ and exterior $E=G\setminus A$. For a neighbor $g$ marked
on $A'$, write $C=A\cap A'$, $D=A\setminus A'$ and $T=A'\setminus A$.
The latter two sets are triples.

With $L_S(X)=\prod_{a\in S}(X-a)$ we have $g-f=\lambda L_C$ for
some nonzero $\lambda$. For any two sites $u,v\in T$ the residuals
$r_x=y(x)-f(x)$ at these sites are nonzero, and
$$
 \prod_{a\in D}\frac{a-u}{a-v}
 =\frac{L_D(u)}{L_D(v)}
 =\frac{L_A(u)r_v}{L_A(v)r_u}.
$$
Hence all removed triples for this outside pair share a product.
Each such triple gives at most one neighbor, since $D$ fixes $C$
and $r_u$ determines $\lambda$.

## Six units per neighbor

Call a pair reflected if its product lies in $\Pi(D)$, the set of
products of distinct pairs in $D$. For each pair $u,v$ in $T$, take
the first applicable preliminary charge below. Charges are directed
from the base member.

| Condition | Charge |
|---|---:|
| $v=-u$ | 0 |
| $D$ contains antipodes | 3 |
| Reflected and $-u,-v\in D$ | 2 |
| Other reflected | 0 |
| Some distinct $a,b\in D$ have $a/b\in\{u/v,v/u\}$ or $ab=-uv$ | 6 |
| Otherwise | 3 |

If $D$ contains antipodes, at least two pairs in $T$ earn three
each. Otherwise call a pair eligible if it is nonantipodal and
nonreflected. Two eligible pairs suffice even if each six is reduced
to three.

Suppose $T$ has no antipodes and only $u,v$ is eligible. For the
third member $w$, distinct products $uw,vw$ arise from two edges
of $D$ sharing a vertex. Dividing the products gives the ratio test
for six units. If no pair is eligible, match edges of the two triangles
by equal product, matching opposite vertices accordingly. The ratios
of corresponding vertices have pairwise products one, hence are a
common sign. Disjointness forces $D=-T$, giving two units per pair.
If $T$ contains antipodes, its other two products differ by a sign.
Both cannot occur in $\Pi(D)$ since that would force antipodes in $D$.
If just one occurs, the other pair earns six by the negative-product
test.

For a fixed outside pair let $\mathcal D$ consist of all its actual
positive-charge triples. Put
$$
 U=\{u,v\}\cup\bigcup_{D\in\mathcal D}D .
$$
Every third new hit lies outside $U$ since all removed marks lie in
$A$. Reduce a six to three if there is no $w\in G\setminus U$ with
$$
 (w=-u\ \lor\ uw\in\Pi(D))\quad\land\quad
 (w=-v\ \lor\ vw\in\Pi(D)).
$$
Indeed the only time six was required was for a sole eligible pair,
and its actual third hit then witnesses this test. Hence the total
remains at least six per neighbor.

An unconditional reduction to three would fail. In exponents take
$D=\{2,3,4\}$ and $T=\{0,1,5\}$. Their pair sums are $5,6,7$ and
$1,5,6$, respectively. Only $\{0,1\}$ earns a positive charge.
Choose $A$ containing $D$ and disjoint from $T$, prescribe zero on
$A$ and $L_{A\setminus D}$ on $T$, and take these two polynomials
as messages to realize the exchange.

## Transfer and compatible subsets

Divide by $u$ and use exponents relative to a primitive root $z$, so
the pair has exponents $0,\delta$. Compare two triples with equal
products of $(z^i-1)/(z^i-z^\delta)$. Clearing denominators gives
an integer polynomial vanishing at $z$ and $z^{-1}$ since inversion
multiplies each factor by $z^\delta$. As in
[the transfer proof](exchanged-hits.md#3-transfer-and-finite-charge-maxima),
these evaluations give independent null vectors on the left of the
multiplication matrix modulo $p$ in the power basis modulo $\Phi_n$.
Its determinant is divisible by $p^2$ by Smith normal form. At every
primitive complex root each cleared product has six factors of
absolute value at most two. The absolute determinant is at most
$2^{7n/2}<p^2$, using $2^{128}B>2^{7n/4}$. Thus the determinant
vanishes and irreducibility gives divisibility by $\Phi_n$ over
the integers. All comparisons survive at every primitive auxiliary
root, with denominators nonzero.

Use $P=167772161$ and $z_n=370529^{128/n}\bmod P$, with
$z_n^{n/2}=-1$. For $d=2^{\nu_2(\delta)}$, choose the odd inverse
of $\delta/d$ modulo $n/d$. Multiplying every exponent by it selects
another primitive root and sends $\delta$ to $d$ modulo $n$. This
bijection preserves negation, product comparisons, ratios and
membership in the excluded union. The case $d=h$ costs zero.

For each other $d$ group all triples outside $0,d$ by their product
key modulo $P$. Reflection tests use sums modulo $n$, ratio tests
use differences, and negation adds $h$. Discard zero charges.
For **each subset** of one group, form $U$ only from that subset
and the pair, then apply the reduction. Using the full group as
the excluded set could remove genuine third hits because unused
triples need not lie in $A$. The actual positive triples form one
of the allowed subsets even if extra keys coincide modulo $P$.
The verifier skips subsets only when the group's preliminary total,
six times the subset size or the subset's preliminary total cannot
improve the maximum. The resulting caps $b_j$ for $d=2^j$ are

| $n$ | $d=1$ | 2 | 4 | 8 | 16 | 32 | 64 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | 15 | 21 | 18 | 21 | 18 | 0 | — |
| 128 | 15 | 21 | 21 | 21 | 21 | 21 | 0 |

## From pairs to lists

For $s$ sites in one residue class modulo $2^j$, let $H_j(s)$
maximize the sum of the pair caps. Start with $H_{\log_2 n}(0)=
H_{\log_2 n}(1)=0$. Split into the two classes modulo $2^{j+1}$.
Every cross pair has cap $b_j$, hence over feasible child populations
$$
 H_j(s)=\max_a\{H_{j+1}(a)+H_{j+1}(s-a)+b_j a(s-a)\}.
$$
For $r$ even exponents in $E$, the neighbor degree is bounded by
$$
 D(r)=\left\lfloor\frac{H_1(r)+H_1(e-r)+b_0r(e-r)}6\right\rfloor .
$$

Use the [weighted columns](exchanged-hits.md#5-weighting-the-occupied-columns)
of size $t+1$ containing at least $t-1$ marks of an occupant.
Each member occupies $W=e+t\binom e2$ columns. Only neighbors can
share a column, and they share nine by taking $C$ and two sites
from each triple. The verifier finds

| $n$ | Minimum $D(r)$ | Maximum $D(r)$ | $W$ |
|---:|---:|---:|---:|
| 64 | 1262 | 1403 | 14820 |
| 128 | 5657 | 6513 | 124868 |

Give each member weight $a_r=2/(2W-9D(r))>0$. If the column
complement contains $j$ even exponents, then $j-1\le r\le j+2$
by the occupancy rule. The largest allowed weight dominates the
sum of occupant weights minus half the sum of both weights over
each occupant pair. Indeed for two occupants this gives the average
and for three or more it is nonpositive. Summing, each member
contributes at least $a_r(W-9D(r)/2)=1$. The resulting list bound
$$
 \left\lfloor\sum_{j=0}^{e-1}\binom hj\binom h{e-1-j}
 \max_{0\le r\le e,\ j-1\le r\le j+2} a_r\right\rfloor
$$
gives exactly the minimum budget at each length in the table.
At length 64 omitting the third-hit test gives 154195843895543.

## Crossings and reproduction

At $h+1$ hits group subsets $S$ of that size by $\lambda=L_S(0)$.
Rotation acts transitively on the $n$ possible values since $h+1$
is odd. For one class the center $x^h+\lambda/x$ admits the distinct
messages $(X^{h+1}+\lambda-L_S(X))/X$ of degree below $h$.
Thus $\binom n{h+1}/n$ messages suffice to exceed each listed budget,
giving first failure at $n-h-1$ errors.

At lower rates interpolation bounds the list at $k$ hits by
$\binom nk$, attained by $X^k-L_S$ for $k$-sets $S$ at center $x^k$.
At $k-1$ hits a fixed vanisher gives $p>B$ multiples at center zero.
The binomial is within budget except at length 64 and dimension 16
below $488526937079580$. There, at 17 hits each member consumes at
least 17 disjointly allocated 16-subsets, so the list is at most
$\binom{64}{16}/17=28736878651740$, within budget.

Both extensions contain primes $p=b2^{128}+1$ with respective
coefficients $152206384667995$ and $209614415175833911804383272254963$.
For these and $P=5\cdot2^{25}+1$, the verifier checks that the
candidate $m=b2^s+1$ has odd $0<b<2^s$ and
$3^{(m-1)/2}=-1\pmod m$. Modulo every prime divisor, three has
multiplicative order divisible by $2^s$. Hence every prime divisor exceeds $\sqrt m$.

Run the [standalone verifier](../../../scripts/probes/fourth_order_lists/compatible_exchanges.py)
from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/compatible_exchanges.py
