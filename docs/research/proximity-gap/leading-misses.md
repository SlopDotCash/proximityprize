# Leading coefficients at missed high sites

At **722,000,000 agreements**, the restrictions in
[mixed contact defect](mixed-contact-defect.md) extend to leading
coefficients involving all four lower slots. Use the
[active product](active-products.md) setting with one centre, any
positive interleaving width, an injective grid of size $n=2^{30}$
over a prime field of size at least $P_{\rm BLS}$, $D=2^{29}-1$
and $A=722000000$. This is a written necessary condition. The
remaining population is open.

For a primitive fourth-order factor $H$ over the packed field $F(X)$,
write $d,w,q$ for total jet degree, derivative weight and last degree.
Put $v=w-4q$ and define
$$
 S=[Y_4^q]H,\qquad
 \sigma=\max_{[Y_0^bY_1^iY_2^jY_3^l]S\ne0}(b-j-2l).
$$
After the same allowance for proper sections as in mixed contact
defect, every remaining active factor satisfies the following bounds.

| $q$ | $\sigma+v$ at least | $d$ at least | High misses of order below $J$ at least | $J$ |
|---:|---:|---:|---:|---:|
| 1 | 5 | $6-v$ | 196036912 | 1 |
| 2 | 10 | $12-v$ | 57416175 | 1 |
| 3 | 13 | $16-v$ | 88278020 | 2 |

Here a site is high if its free contact $g_a(H)$ is at least $5q$.
Misses are sites outside **any** chosen set $I$ of $A$ hits of a
remaining trajectory on the factor, including any unused hits.
Order means the largest power of $X-a$ dividing $S$ as a polynomial.
For $q=3,w=17$ we get $\sigma+v\ge15$. Both $\sigma$ and $v$ add
under products, since the highest graded parts multiply in a domain.
Thus the first two numerical bounds apply also to nonempty subproducts,
with $\sigma+v\ge15$ and $d\ge18-v$ for every split cubic.

## A weight layer of the last coefficient

Translate $X=a+T$, $Y_0=y_a+Z$. Every nonzero term
$T^u Z^bY_1^iY_2^jY_3^lY_4^q$ satisfies
$$
 g_a\le b-j-2l+v+2u.                                         \tag{1}
$$
Since translation cannot increase the grading defining $\sigma$,
this gives
$$
 \operatorname{ord}_{X-a} S\ge
 \max(0,\lceil(g_a-\sigma-v)/2\rceil).                       \tag{2}
$$
In particular the order holds regardless of the value at a miss.

Use the [forward chart](top-jet-contact.md) with $Z=TU_0$,
$Y_i=U_{i-1}+TU_i$ for $1\le i\le4$. Put $h_0=Z$,
$h_i=(-1)^i T^iY_i$ for $i>0$, and $V_i=\sum_{k=0}^i h_k$.
Give each family its index weights. Group terms by total jet
degree $t$ and derivative weight minus parameter exponent $z$.
Each block becomes $T^{-z}P(h)$ with $h$-weights in $[z,w]$.
In the $V$ variables the maximum weight is still at most $w$.
Since $V_i=(-1)^iT^{i+1}U_i$, the resulting $U$ monomial and
parameter exponent recover both block indices. Thus distinct
blocks cannot cancel, and every nonzero block has $V$-weights in
$[M,w]$ for $M=\max(0,g_a+z-t)$.

The Euler derivation $\mathcal E=\sum iV_i\partial_{V_i}$ kills
$h_0$ and sends $h_i$ to $ih_i+V_{i-1}$ for $i>0$. Its sole part
lowering $h$-weight by four is $h_0\partial_{h_4}$. The other parts
lower it by at most three and none increases $h_4$-degree. Set
$N=w-M+1$. For the $h$-weight components $P_s$ we claim
$$
 \deg_{h_4}P_{z+u}\le N-1+u\qquad(u\ge0).
$$
Inspect weight $z+u-4N$ in $\prod_{s=M}^w(\mathcal E-s)P=0$.
Higher starting weights cannot contribute. The contribution at
starting weight $z+u$ is $h_0^N\partial_{h_4}^N P_{z+u}$.
From $z+k$ with $0\le k<u$ one needs at least
$\max(0,N-u+k)$ drops by four. By induction the resulting degree
is at most $N-1+k-\max(0,N-u+k)\le u-1$. This proves the claim,
including $u=0$ when the derivative vanishes, since the characteristic
exceeds $d$. Finally $t=b+i+j+l+q$ and $z=4q+i+2j+3l-u$ give
$q\le w-g_a-z+t+u$, proving (1).

## One proper section per factor

Keep the active-product exclusions, in particular nonvanishing of
$q!S$ on the trajectory. Let $\Delta$ be the discounted degree of
$H$, $E=\sum_{a\in I}g_a-\Delta$, and $r,x$ the numbers of high
hits and high misses. Let $m$ be the sum of polynomial orders of $S$
at high misses. The [backward chart](mixed-contact-defect.md#why-the-remainder-matters)
gives order at least $g_a-\min(q,\lfloor g_a/5\rfloor)$ on hits
for the last partial divided by $q!$, regardless of $w$. Indeed
at starting order $b$ at most $\lfloor b/5\rfloor$ of the $q$
derivatives can lose a parameter power. This lower bound is
nondecreasing in $b$. The evaluated coefficient has degree at most
$\Delta-q(D-4)$. Summing, with the loss at most $q-1$ on non-high
hits or at most $g_a/5$ on all hits, gives
$$
 r\ge a_q(E)+m,\qquad a_q(E)=q(D-4)+E-(q-1)A,\qquad
 \Delta\ge5q(D-4)+4E+5m.                                   \tag{3}
$$

Use the same support omitting $Y_4$ with degree and weight caps
$(13470,5950)$ as in [the two-order test](mixed-contact-defect.md#one-test-with-two-local-orders).
For orders $L,U$ on ordinary and high sites, write $Z,P,W'$ for
the count and degree and weight sums, $R$ for the
[triangular rank](triangular-contact.md#formula). Set
$$
 b=R(U)-R(L),\quad a=(U-L)Z-b,\quad c=DP-W'+nR(L)-LAZ.
$$
If $ar>c+bx$, the strict cutoff $LA+(U-L)r$ gives positive
surplus after paying $nR(L)+(r+x)b$. The resulting nonzero
polynomial vanishes by root counting on all trajectories admitting
at least $r$ marked high hits. It is coprime to every factor involving
$Y_4$. For fixed $H$, the number $r+x$ is fixed. Among all three
pairs below choose the least feasible integer $r$ triggering any
test and one corresponding polynomial, omitting the section if
no test triggers. This covers the union because the populations
are nested. Consequently every remaining choice satisfies
$ar\le c+bx$ for **all** three pairs.

| $L$ | $U$ | Use | Upper bound |
|---:|---:|---|---:|
| 8938 | 10672 | Original inequality for cubic height | |
| 6022 | 10166 | $r-x$ | 387336156 |
| 9064 | 10790 | $r-2x$ | 129581752 |

Indeed for the last two rows $0<Ja<b$, so
$r-Jx\le B_J=\lfloor((b-Ja)A+Jc)/b\rfloor$ using $r\le A$.
By (3), $Jx-m\ge a_q(E)-B_J$. The active thresholds give

| $q$ | Minimum $E$ | Minimum $a_q(E)$ | Minimum $Jx-m$ |
|---:|---:|---:|---:|
| 1 | 46502161 | 583373068 | 196036912 |
| 2 | 93010517 | 444752331 | 57416175 |
| 3 | 139525071 | 306137792 | 176556040 |

Each positive contribution is at most $J$. By (2) even one forces
$\sigma+v\ge5q-2(J-1)$, and $\sigma\le d-q$ proves the degree bound.
At equality in the degree bound every positive contribution is
exactly one. Indeed (1) with $u<J$ requires $g_a=5q$, $u=J-1$,
$b=d-q$ and $i=j=l=0$. Thus at least the full last column of
sites outside $I$ satisfy
$$
 S(a+T,Y_0,\ldots,Y_3)\equiv c_a T^{J-1}(Y_0-y_a)^{d-q}
 \pmod {T^J},\qquad c_a\ne0 .
$$

## Cubics with $\sigma+v=13$ or $14$

Here $m\ge x$ by (2). With $a,b,c$ from the original pair,
$b>a>0$. For any integral lower bound $e$ obtained from
$\tau_H>e-1$, use
$$
 x\ge\left\lceil\frac{a\,a_3(e)-c}{b-a}\right\rceil,\qquad
 r+x\ge a_3(e)+2x,\qquad \Delta\ge15(D-4)+4e+5x.
$$
At $e=139525071$ these give $x\ge177735723$ and
$\Delta\ge9499842504$. Apply [the degree filtration](active-products.md#one-definition-and-three-tests)
with shifts $(16-v,12+v,3)$ and its usual grade shift. Row Q admits
slope $179/10$ at $v=0$ and $17$ otherwise, since
$\Delta+w+e-1$ is at least that slope times $D$. Use the ceiling
of the returned lower bound on $\tau_H$ as the first update of $e$.
Recomputing the inequalities permits slope $18$ throughout, using
Q again except for W at $w=17$. The second update there exceeds
$\gamma=185129093$, excluding this case.

| $w$ | First $e$ | Second $e$ | Minimum $x$ | Minimum $r+x$ | Minimum $\Delta$ |
|---:|---:|---:|---:|---:|---:|
| 12 | 142288573 | 142420858 | 180931485 | 670896549 | 9527404462 |
| 13 | 148523751 | 149835286 | 189113974 | 694675955 | 9597974619 |
| 14 | 156232329 | 157544468 | 197621751 | 719400691 | 9671350232 |
| 15 | 164210640 | 165517686 | 206420915 | 744972237 | 9747238924 |
| 16 | 172424263 | 173722579 | 215475754 | 771286808 | 9825332691 |
| 17 | 180837539 | 185455316 | | | |

These tests use the same factor threshold throughout. The sole
additional section already fits the
[mixed contact allowance](mixed-contact-defect.md#population-and-verification)
with second caps $(322758+5\cdot56+13470,180048+5\cdot18+5950)
=(336508,186088)$. The discarded ceiling remains
$6480995765648818804262219516799435850$, leaving at least
$147614191856309837624559935010102088636$ trajectories for an
over-budget list and $49204730618769945874853311670034029546$
on some factor.

## Alternative deletion schedule for the whole product

Independently, start with [residual deletions](residual-deletions.md).
Whenever its tests stop, apply the following test to a constituent
or subproduct $G$ violating the first table's grading bound.
Here $q\le3$. Use $S,g_a,E$ for $G$ throughout this test. Choose
a maximizing source $Q=G^e B$ for the ratio
$(2480A-\Delta(Q))/e$, with $e$ the largest exponent dividing
$Q$ and zero denominator interpreted as infinity. Use the
[contact source](critical-product.md#individual-and-simultaneous-thresholds)
with caps $(m,W,V,c,C)=(2480,1843,3317,401,11681)$ and strict
discounted cutoff $2480A$. Some constituent $H_*$ of the squarefree
product does not divide $B$. Outside $B=0$ on this constituent,
$e=0$ is impossible by root counting. For $e>0$, summing
$g_a(B)\ge2480-e g_a(G)$ over hits and using
$\Delta(B)=\Delta(Q)-e\Delta(G)$ forces $E$ at least the ratio.

The same degree filtration works for this product exponent. For
finite maximum $\tau_G$ each generator of deficit at least $b$
is divisible by $G^{\lceil b/\tau_G\rceil}$. Divide the surplus
$166489840945840043469739$ by the sum of shifted counts with shifts
$(q,4q,q,5q)$ in degree, weight, last degree and grade. Rounding
up gives integral lower bounds as follows.

| $q$ | Shifted sum | Minimum $E$ | Minimum $a_q(E)$ |
|---:|---:|---:|---:|
| 1 | 4794819608699558 | 34722859 | 571593766 |
| 2 | 2384756692659491 | 69814184 | 421555998 |
| 3 | 1581425712177634 | 105278320 | 271891041 |

Each offset still exceeds $B_J$. Thus $B S$ times the single
interpolation polynomial above (one if unused) cuts all remaining
solutions on $H_*$. It is proper since $S$ and the interpolation
polynomial omit $Y_4$. Its caps are at most
$(3317+64+13470,1843+20+5950)=(16851,7813)$, inside the previous
$(129200,70700)$ envelope. Delete that constituent and restart all
tests. Each deleted constituent is charged once, so the common
filtration and final population bounds there remain valid, including
the refinement using $d\ge8$ for a surviving cubic. This is a separate
population calculation from the active one above.

In particular the whole-product table loses **29 triples**. Upper
endpoints and the linear column stay unchanged. The new lower
endpoints in increasing order of weight are

| $q$ | Weights | Lower degrees |
|---:|---|---|
| 2 | 8 through 15 | 12, 11, 10, 9, 8, 10, 14, 18 |
| 3 | 12 through 15 | 16, 15, 14, 18 |

Testing individual constituents also gives $d\ge18-v$ for split
cubics by additivity, without adding excesses on different trajectories.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/leading_misses.py)
after the underlying schedule checks.

    python3 -B scripts/probes/fourth_order_lists/leading_misses.py
