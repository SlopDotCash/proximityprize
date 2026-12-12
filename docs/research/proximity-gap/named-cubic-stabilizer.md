# Excluding the order-512 quotient at the named cubic centres

At either [named prime](named-cubic-inverse.md), every message outside
the fibre construction at the specified quarter-rate centres and
**763,363,329 errors** has shift stabilizer of order at most
**$h/8=2^{20}$**. Its ordinary root counts satisfy

$$
 \sum_{y\in\mu_{128}}m_y(h-m_y)\ \ge\ \frac{287}{64}h^2.
$$

These are restrictions on any additional messages. Whether any such
messages exist remains open. In particular, this argument gives no
new unrestricted list threshold.

## The pole fibre supplies an extra comparison

Use the [same rational centres](named-cubic-inverse.md#application-to-the-rational-centres).
Take $h=2^{23}$, $n=128h$, $k=32h$, $a\in\mu_h$, and let $R$ be a monic
locator of 36 distinct elements of $\mu_{128}\setminus\{1\}$. Write
$B(Y)=Y(Y^2+Y+1)$. The received value off the pole fibre $x^h=1$ is
$R(x^h)/((x-a)B(x^h))$ and is zero on that fibre. The denominator is
nonzero at every ordinary site since the grid has dyadic order.

For a polynomial $P$ of degree below $k$ with at least $37h-1$ agreements,
put

$$
 W(X)=R(X^h)-(X-a)B(X^h)P(X),\qquad
 s=\#\{\lambda\in\mu_h: W(\lambda X)=W(X)\}.
$$

The case $s=h$ is precisely the fibre construction. A repeated centre
at any positive interleaving width reduces to the same calculation, as
the message rows coincide on at least $37h-1>k-1$ common sites.

The ordinary agreements are exactly the distinct ordinary grid roots
of $W$. There are at least $36h-1$ of them and $\deg W=36h$.
Suppose $1<s<h$ and put $q=h/s$. Invariance under $\mu_s$ gives
$W(X)=L(X^s)$. The ordinary root count is a multiple of $s$, so it is
exactly $36h$. Hence $L$ is monic with $36q$ distinct roots in
$\mu_{128q}$ off $\mu_q$. At least $h-1$ pole sites have $P(x)=0$, so
$W(x)=R(1)$ there. The exceptions to this last equality form a union
of $\mu_s$-orbits of size $s$ and number at most one. There are none.

Consequently, for every $t\in\mu_{3q}$,

$$
 L(t)=R(t^q)\ne0. \tag{1}
$$

Indeed lift $t$ to $X^s=t$ over the algebraic closure. The case $t^q=1$
uses the pole calculation. For $t^q$ a primitive cube root, $B(t^q)=0$.
None of these three arguments is a root of $R$.

The first $h-1$ coefficients next to either end of $W$ vanish because
the subtracted term is divisible by $X^h$ and has degree at most $35h$.
The same holds for the first $q-1$ offsets of $L$. Newton identities
for $L$ and its reciprocal give

$$
 \sum_{L(x)=0} x^r=0 \qquad (0<|r|<q). \tag{2}
$$

## Reduction to adjacent pairs

The [order-256 projection theorem](named-cubic-inverse.md#an-order-256-projection)
already excludes $q=2$. For $q=4$, square the 144 roots to get counts
$c_j\le2$ on $\mu_{256}$. Their first positive and negative moments
vanish by (2). Their monic locator $F$ satisfies
$F(y)=L(t)L(-t)$ for $t^2=y$ since 144 is even. At each primitive
cube root $y$, (1) gives $F(y)=R(y^2)^2=F(-y)$.
Moreover

$$
 \sum_{j=0}^{127}(c_j-c_{j+128})^2\le\sum_{j=0}^{255} c_j^2\le288 .
$$

The projection theorem therefore gives $c_j=c_{j+128}$. In each fibre
of the fourth power this says that the two opposite pairs have the same
occupancy. A fibre is empty, full, or occupied by two adjacent sites.

Fix a primitive $512$th root $z$ and $i=z^{128}$. Each adjacent pair has
a unique start $x$ for which it equals $\{x,ix\}$. The set $A$ of starts
has size at most 72, avoids $\mu_4$ and contains no opposite pair.
Full fibres contribute zero to (2), and an adjacent pair contributes
$(1+i^r)x^r$ with nonzero multiplier for $r=\pm1,\pm3$.
Thus the starts themselves have all four vanishing moments.

For $t\in\mu_{12}$ define $C_t(x)=(t-x)/(t+x)$ and
$D_t=\prod_{x\in A} C_t(x)$. All factors are defined and nonzero
since $\mu_{512}\cap\mu_{12}=\mu_4$. By (1),
$L(t)/L(-t)=1$. Full fibres contribute one, and $C_t(ix)=C_{-it}(x)$.
Consequently $D_tD_{-it}=1$ and $D_{it}D_t=1$. Since
$D_{-it}=D_{it}^{-1}$ we get **$D_t^2=1$**.

## A short-vector exclusion at order 512

For $0\le j<256$ write $b_j=1_A(z^j)-1_A(-z^j)$. Then $b_0=b_{128}=0$
and $\|b\|^2=|A|\le72$. We prove that even an arbitrary integer vector
with these two zero coordinates and this norm bound is zero if

$$
 \sum_{j=0}^{255}b_j z^{rj}=0\quad(r=\pm1,\pm3),\qquad
 \prod_{j=0}^{255}C_t(z^j)^{2b_j}=1\quad(t\in\mu_{12}). \tag{3}
$$

Omit zero exponents. The starts meet (3) since the exponents are odd
in the first test and $C_t(-x)=C_t(x)^{-1}$ in the second.

Multiplication of the represented roots by $i$ acts by a signed
permutation $J$ on $b$, changing sign on crossing the antipodal boundary.
It preserves (3), scaling the moments and permuting the arguments $t$.
Fold each of $b,Jb$ by inversion, obtaining vectors indexed by
$1\le j\le127$,

$$
 u_j=b_j-b_{256-j},\qquad
 v_j=(Jb)_j-(Jb)_{256-j}=-b_{128+j}-b_{128-j}.
$$

For each $j$, $v_{128-j}=-b_j-b_{256-j}$, so
$\|u\|^2+\|v\|^2=2\|b\|^2$. For either fold $w$, adding opposite
moments gives

$$
 \sum_{j=1}^{127}(z^{rj}+z^{-rj})w_j=0\qquad(r=1,3). \tag{4}
$$

Fix a primitive cube root $\omega$ and use

$$
 F_0(x)=C_1(x),\quad
 F_1(x)=C_\omega(x) C_{\omega^{-1}}(x),\quad
 F_2(x)=C_{i\omega}(x) C_{(i\omega)^{-1}}(x).
$$

All three invert under negation. From
$C_t(x^{-1})=-C_{t^{-1}}(x)$, inversion negates $F_0$ and preserves
the other two. Pair $z^j$ with $z^{256-j}=-z^{-j}$ in (3), multiplying
the two indicated comparisons for $F_1,F_2$. Squaring removes the sign,
so each fold obeys $\prod_j F_\ell(z^j)^{2w_j}=1$ for $\ell=0,1,2$.

If both folds are nonzero take the shorter one. If one is zero, the
other is even entrywise by the displayed formulas, so divide it by two.
Thus a nonzero $b$ gives a nonzero integer vector $w$ of squared norm
at most 72 satisfying (4) and the weaker conditions

$$
 \prod_{j=1}^{127} F_\ell(z^j)^{4w_j}=1\qquad(\ell=0,1,2). \tag{5}
$$

### Finite verification

The [verifier](../../../scripts/probes/fourth_order_lists/named_cubic_stabilizer.py)
uses 127 coordinates and two additive rows modulo the named prime.
For each product in (5) it also takes projected logarithms of the
individual fourth powers. The retained orders are as follows.

| Prime | $F_0,F_1$ | $F_2$ | Additional order for $F_0,F_1$ |
|---|---:|---:|---:|
| First | 790037368001730942548819574784 | 9975400227234558 | — |
| Second | 40023726489600 | 40023726489600 | 202172094073993 |

At the first prime $\omega$ is quadratic. Frobenius interchanges $\omega$
and $\omega^{-1}$ and fixes $i$. Thus $F_1$ is in the prime field, while
Frobenius inverts $F_2$ because $i\omega^{-1}=-(i\omega)^{-1}$.
Use the norm-one group of order $p+1$ for that row. The remaining rows
use the prime-field multiplicative group of order $p-1$.

For group order $N$, retained order $M$ and generator candidate $g$,
the verifier checks $M\mid N$, $g^N=1$ and $g^{N/r}\ne1$ for each
prime $r\mid M$. Hence $g^{N/M}$ has exact order $M$. For each fourth
power $a_j$ it checks the proposed logarithm $e_j$ by
$a_j^{N/M}=g^{e_jN/M}$. Every solution of (5) therefore satisfies
$\sum_j e_j w_j=0\pmod M$.

The small-factor rows are recomputed by lifting one prime-power digit
at a time. The extra order at the second prime uses a table of 127
logarithms for $C_1(z^j)$. The identity
$F_1(x)=C_1(x^3)/C_1(x)$ and the negation and inversion rules supply
the second row from that table. Both resulting rows are checked directly
by powering. No logarithm-generation algorithm or saved lattice basis
is needed as an assumption.

Starting with the identity basis, impose each row $r$ modulo $M$ on
the current row basis $B$. The image has size
$M/\gcd(M,(Br)_1,\ldots,(Br)_{127})$. The verifier updates the expected
index by this factor and checks all row congruences and the absolute
determinant of the new basis. This proves equality with the full kernel
at each step. The subsequent reduction checks a unimodular change of
Gram matrix. Finally the
[exact rational enclosure](../../../scripts/probes/probe_mu256_joint_transfer.py)
and [integer search](../../../scripts/probes/probe_mu256_joint_transfer.cpp)
exhaust the closed squared-radius-72 ball. The search rounds each
Gram–Schmidt length down and allows an error of one scaled unit per
absolute later coefficient in each centre. Coordinate caps come from the
inverse Gram matrix. These relaxations retain every vector in the ball.
Only one sign of the last nonzero coordinate needs testing.

The two searches give no nonzero vector. Thus (3) forces $b=0$.
As $A$ contains no opposite pair, it is empty. Every occupied fibre of
$L$ is full, so $L$ is a polynomial in $X^4$, forcing $s=h$.
This excludes $q=4$. Together with the earlier exclusion of $q=2$
and the fact that $s$ divides the power of two $h$, it proves $s\le h/8$
for all nonfibre messages.

### A signed variant

The same exclusion applies beyond simple adjacent pairs. Let $a$ be
an integer vector of length 256 with $a_0=a_{128}=0$, the four moments
in (3), and $\prod_j C_t(z^j)^{a_j}=1$ for every $t\in\mu_{12}$.
Assume $a_j\equiv a_{j+128}\pmod2$ for $0\le j<128$. Then
$\|a\|^2\le144$ forces $a=0$. Indeed $J^2=-I$, so
$b=(a-Ja)/2$ is integral, $a=b+Jb$, and $\|b\|^2=\|a\|^2/2$
because $J$ is orthogonal and skew-symmetric. The moments descend with
factor $1+i^r$ and the products give $D_tD_{-it}=1$ for
$D_t=\prod_j C_t(z^j)^{b_j}$. As before this implies (3) for $b$.

## Shift intersections

Let $T$ denote the set of distinct ordinary grid roots and let
$m_y=\#\{x\in T:x^h=y\}$. Counting ordered pairs in each fibre gives

$$
 \sum_y m_y(h-m_y)
 =\sum_{\lambda\in\mu_h}\bigl(|T|-|T\cap\lambda^{-1}T|\bigr).
$$

For a nonstabilizing $\lambda$, set
$\Delta=W(\lambda X)-W(X)\ne0$. The terms above degree $35h$ come
entirely from $R(X^h)$, and the coefficient at $35h$ cancels too.
Both summands are polynomials in $X^s$, so $\deg\Delta\le35h-s$.
All common ordinary roots are zeros of $\Delta$, and $B(X^h)$ divides
it without vanishing at any of those roots.

For $s>1$, the pole comparison gives the additional factor $X^h-1$,
coprime to $B(X^h)$ since $B(1)=3$. This leaves at most $31h-s$
common ordinary roots. Each of $h-s$ nonstabilizing shifts therefore
loses at least $5h+s$. The product $(h-s)(5h+s)=5h^2-4hs-s^2$
decreases in $s$, so $s\le h/8$ gives at least $287h^2/64$.

For $s=1$ at most one pole site has $W(x)\ne R(1)$. Removing that
site and its inverse shift still gives at least $h-2$ pole roots of
$\Delta$. Thus at most $35h-1-3h-(h-2)=31h+1$ ordinary roots are
common. With $|T|\ge36h-1$, the total loss is at least
$(h-1)(5h-2)>287h^2/64$ at the stated $h$.

## Reproduction

Use Python 3.10 or newer with python-flint, fpylll, cysignals and a
C++17 compiler. From the repository root run

```sh
python3 -B scripts/probes/fourth_order_lists/named_cubic_inverse.py
python3 -B scripts/probes/fourth_order_lists/named_cubic_stabilizer.py
```

The first command rechecks the earlier order-256 input. The second
checks the new order-512 exclusion and the final shift arithmetic.

With Python 3.12, python-flint 0.9.0 and fpylll 0.6.4, the new check gave
the following counts. A different unimodular reduction can change the
number of nodes. Correctness requires a complete search with zero hits.

| Prime | Index bit length | Squared radius | Nodes | Nonzero hit |
|---|---:|---:|---:|---:|
| First | 563 | 72 | 3,804,390 | 0 |
| Second | 543 | 72 | 41,336,145 | 0 |

This is a written argument with integer and finite-field verification
outside Lean. The next quotient $q=8$ has 288 roots on $\mu_{1024}$.
Squaring them can give counts of two, and the order-512 signed bound
above does not cover all such projections.
