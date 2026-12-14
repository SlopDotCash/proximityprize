# Almost all half-rate pairs have different conjugate-anchor products

At $n=2^{30}$, degree at most $D=2^{29}-1$ and at least
$A=549453857$ joint hits per message, an over-budget sponsor list
satisfies
$$
              |S+S|>0.499999999995\,N^2>2^{125}N.
$$
Here $N$ counts retained messages after a translation, and $S$ is
their set of geometric divisors defined below. There are only
$N(N+1)/2$ unordered pairs including repetitions. The bound holds
separately for every translation and every quadratic conjugate-anchor
pair. It strengthens the half-rate quadratic estimate of
[anchor triples](anchor-triples.md). The cubic estimate there concerns
different anchors.

At every population, each nonidentity product has at most **14**
unordered representations including repetitions. A square of a
retained factor has at most **two**. The identity can have at least
**21**. These necessary conditions give no upper bound on the number
of available labels, leaving the
[unrestricted list threshold](grand-list-experiments.md) open.

## Lists and labels

Use the [packed list setting](list-power-classes.md#setting-and-bounds).
Take a prime $P_{\rm BLS}\le p<2^{256}$ with $n\mid p-1$ and any
injective grid of $n$ sites in $\mathbf F_p$. At positive finite
width, pack the rows of each message and of the common received
word with successive powers of an indeterminate over $K=\mathbf F_p(T)$.
This preserves distinctness and joint hits by coefficient comparison.
At width one one can use $K=\mathbf F_p$.

Fix $b\in K[X]$ of degree at most $D$ and conjugates
$\alpha,\bar\alpha=\alpha^p$ in $\mathbf F_{p^2}\setminus\mathbf F_p$.
Neither belongs to $K$. Remove messages with $f-b$ constant. Two
such distinct messages have disjoint hit sets, so at most one is
removed since $2A>n$. Assume $N>0$ messages remain. For each put
$$
 U_f=\frac{2(f-b)-\alpha-\bar\alpha}{\alpha-\bar\alpha},
 \qquad v_f=\frac{U_f-1}{U_f+1},\qquad
 S=\{\operatorname{div}(v_f):f\text{ retained}\}.
$$
All $v_f$ have value one at infinity, so equality of geometric
divisors of products implies equality of the products themselves.
The fractional linear change is invertible. Thus $|S|=N$ and
$|S+S|$ counts labels $Z=v_fv_g$.

## Comparing a discarded pair to a retained pair

For an unordered pair $i=\{f,g\}$, allowing repetition, use the
[two-coordinate packet](shared-product-packets.md#a-two-coordinate-packet)
$$
 \frac{1-Z}{1+Z}=\frac{P}{Q},\qquad
 U_f+U_g=H_iP,\qquad U_fU_g+1=H_iQ,\qquad h_i=\deg H_i,
$$
with $P,Q$ coprime and $Q$ monic. The fraction exists since $Z$
takes value one at infinity in odd characteristic. For $Z=1$ use
$P=0,Q=1$. Otherwise $h_i\le D$ by the sum equation.

The degree $h_i$ counts opposite-anchor coincidences with multiplicity
even for the identity. Indeed the gcd giving $H_i$ up to scale is
$\gcd(U_f+U_g,1-U_f^2)$. At a root of $U_f-\epsilon$ for
$\epsilon=\pm1$, the second entry has the order of $U_f-\epsilon$.
Subtracting $U_f-\epsilon$ from the first entry preserves the minimum
of the two orders. This gives the minimum of the orders of
$U_f-\epsilon$ and $U_g+\epsilon$. In particular $h_{ff}=0$.

Two distinct representations $i,j$ of the same label have different
multipliers since sum and product determine the unordered pair.
At a site $x$, hold the normalized received value $y$ constant in
the polynomial identity
$$
 (U_f-y)(U_g-y)=H_i(Q-yP)+y^2-1.
$$
A hit forces $Q(x)-yP(x)\ne0$ since $y\ne\pm1$. If both pairs
have a hit, their multipliers agree at $x$, so their unordered
value multisets agree there. With $e_x$ their common actual number
of hits, counting repetitions, subtraction forces $H_i-H_j$ to
vanish to order at least $e_x$. Thus the sum $W_{ij}$ of $e_x$
over sites occupied by both is at most $\max(h_i,h_j)$.

Select exactly $A$ hits once for each message. Write $t_i=t_{fg}$
for the size of the selected intersection. Outside the selected
union for $i$, pair $j$ can have at most $2(n-2A+t_i)$ hits.
All its other hits count towards $W_{ij}$. In each class keep one
pair of minimum $h$. Comparing a discarded pair $i$ with the kept
one gives
$$
 h_i\ge W_{ij}\ge V-2t_i,\qquad V=6A-2n=1149239494.             \tag{1}
$$
No repeated pair can be discarded since $2A<V$. Thus $t_i\le D$
for every discard by the root bound on $f-g$. In particular
$t_i+h_i\ge V-D>D$, and for a nonidentity discard
$(V-D)/2\le t_i\le D$.

## Mixed moments of the two kinds of roots

Let $I_{fg}$ count same-anchor coincidences with minimum multiplicities.
For $f\ne g$,
$$
 t_{fg}+I_{fg}\le D.                                             \tag{2}
$$
Indeed the coincidences use roots of $f-g$ away from the grid,
and the selected intersection uses additional grid roots.
On the diagonal $t_{ff}=A$ and $I_{ff}=2\deg(f-b)\le2D$.

For independent uniform retained messages $F,G$ and positive
integers $a,b'$ we have
$$
 \mathbb E[t_{FG}^a h_{FG}^{b'}]\le
 \mathbb E[t_{FG}^a I_{FG}^{b'}].                               \tag{3}
$$
Use real indicator vectors $u_f$ of selected sites and $w_f$ of
triples $(z,j,\epsilon)$ with $z$ a finite geometric point,
$j\ge1$ and $\operatorname{ord}_z(U_f-\epsilon)\ge j$.
Use both signs for every point and level occurring anywhere in the
finite list. Let $J$ interchange the signs. Then $t,I,h$ are the
inner products of $u_f$ with $u_g$, $w_f$ with $w_g$, and $w_f$
with $Jw_g$, respectively. For
$M=\mathbb E[u_F^{\otimes a}\otimes w_F^{\otimes b'}]$,
independence identifies the left side with the inner product of
$M$ and its image under sign exchange on every anchor factor.
The right side is $\|M\|^2$, proving (3) by Cauchy–Schwarz.

The maximum of $t^a I^{b'}$ under (2) for nonnegative real arguments
occurs on $t+I=D$ at $t=Da/(a+b')$, by differentiation. Call it
$M_{a,b'}$. By (1) and (3), the probability that an ordered draw
represents a discarded nonidentity pair with $t\in[L,R]$ is at most
$$
 \frac{(1-1/N)M_{a,b'}+A^a(2D)^{b'}/N}
 {\min_{t\in\{L,R\}}t^a(V-2t)^{b'}}.                            \tag{4}
$$
Indeed the denominator bounds the discarded monomial from below
by log concavity on the indicated range, where both factors are
positive. The numerator decreases with $N$ as the diagonal bound
exceeds the off-diagonal maximum.

## Production count

If the original list exceeds $\lfloor p/2^{128}\rfloor$, then
$N\ge\lfloor P_{\rm BLS}/2^{128}\rfloor
=154095187621958656428822154526901524485$. This population argument
does not apply automatically to smaller primes. At this minimum
divide $[(V-D)/2,D]$ into ten equal intervals in increasing order.
The last column rounds (4) upward in units of $10^{-15}$.

| Interval | $a$ | $b'$ | Units |
|---:|---:|---:|---:|
| 1 | 36 | 45 | 4 |
| 2 | 43 | 41 | 16 |
| 3 | 49 | 38 | 64 |
| 4 | 58 | 35 | 217 |
| 5 | 70 | 32 | 603 |
| 6 | 86 | 29 | 1314 |
| 7 | 103 | 27 | 2190 |
| 8 | 125 | 25 | 2696 |
| 9 | 165 | 22 | 1812 |
| 10 | 245 | 19 | 267 |

The displayed ceilings sum to 9183. Identity pairs have probability
at most $1/N$ since the first factor fixes the second. Adding this
allowance to the **exact** ten fractions and rounding once gives
9178 units. Thus the ordered discarded probability is at most
$\varepsilon=9178/10^{15}<10^{-11}$. Every discard has two
orderings. Consequently
$$
 |S+S|\ge\frac{N(N+1)-\varepsilon N^2}{2}
 >0.499999999995\,N^2>2^{125}N.
$$
Fewer than $2\cdot10^{-11}$ of all unordered pairs belong to
nonsingleton classes since $m\le2(m-1)$ for $m\ge2$.

## Smaller lists

Set $c=(D+2A-n)/2\le A^2/n$. Subtract $(A/n)\mathbf1$ from each
$u_f$ and append the common scalar $\sqrt{A^2/n-c}$ to produce
inner products $t_{fg}-c$. Concatenate each new vector with $w_f$
and flip signs only in the anchor coordinates by the permutation $J$.
The same tensor argument gives
$\mathbb E(t+h-c)^r\le\mathbb E(t+I-c)^r$ for even positive $r$.
For distinct messages $2A-n\le t+I\le D$, an interval centered at
$c$. Every discard, including at the identity, has
$t+h-c\ge V-D-c>0$. Even powers make all other contributions
nonnegative. It follows that
$$
 \frac{2|S+S|}{N^2}\ge 1+\frac1N-
 \frac{(N-1)(D-c)^r+(A+2D-c)^r}{N(V-D-c)^r}.
$$
For example $N=2^{30}-1$ and $r=12$ give $|S+S|/N^2>0.468455$.

## Square labels and the identity

The [integer incidence bound](shared-product-packets.md#pointwise-bounds)
already excludes fifteen representations by distinct members for
one nonidentity label. Suppose there is a repeated representation
$(f,f)$. Write $d=\deg U_f>0$. The reduced fraction is
$2U_f/(U_f^2+1)$ up to common normalization, so $\deg P=d$
and every representation has $h\le D-d$. Every representation
also contains a member of translated degree at most $d$.
Indeed $1-v_f^2=4U_f/(U_f+1)^2$ vanishes at infinity to order
exactly $d$. If both degrees exceeded $d$, both factors would
equal one through order $d$ there, which is impossible.

From two hypothetical other representations choose such members
$g,l$. Cancellation shows that $f,g,l$ are distinct. A shared hit
of $f$ and $g$ counts twice against $(f,f)$ in the packet comparison,
so $t_{fg}\le(D-d)/2$, and likewise $t_{fl}\le(D-d)/2$.
Also $t_{gl}\le d$ by the degree of $(g-b)-(l-b)$. The sum of these
intersections is at most $D$, yet inclusion-exclusion gives at least
$3A-n=D+37748836$. This proves the square cap of two, and hence the
general nonidentity cap of fourteen including repetitions.

For ordered multiplicities $r_Z$, at sponsor overflow this implies
$$
 \sum_Z r_Z^2\le2N^2-N+r_1^2+28\varepsilon N^2.
$$
The same unordered pair contributes $2N^2-N$ in total after allowing
both orders and correcting the diagonal. For a nonidentity class of
$m$ unordered pairs the remaining collisions contribute at most
$4m(m-1)\le56(m-1)$. Sum over discarded pairs and allow the entire
identity contribution separately.

For an identity example take $b=0$ and trace-zero anchors
$\pm\alpha$ outside the base field. Take a monic polynomial $L$
with $D$ distinct grid roots and messages $\pm jL$ for
$1\le j\le21$. Receive zero on those roots and assign each message
its own block of $A-D$ additional sites receiving that message's
value. There are 8387181 free sites left. This gives 42 distinct
qualifying messages with 21 opposite pairs of product one.
At larger widths embed this scalar example in the first row with
all other rows zero.

In general, if a reflected pair $f,2b+\alpha+\bar\alpha-f$ occurs,
let $C$ count sites receiving $b(x)+(\alpha+\bar\alpha)/2$. On
these sites the two hit together or both miss. Elsewhere at most
one hits. Thus they have at least $\lceil(2A-n+C)/2\rceil$ common
hits, at most $\min(C,D)$, giving $2A-n\le C\le n-2(A-D)$.
This alone leaves the size of the reflected population unresolved.

## Verification

Run the [exact arithmetic check](../../../scripts/probes/mixed_anchor_moments.py)
with assertions enabled.

    python3 -B scripts/probes/mixed_anchor_moments.py

It checks the production intervals, rounding, centered examples,
multiplicity margins and identity allocation. The general arguments
are written proofs.
