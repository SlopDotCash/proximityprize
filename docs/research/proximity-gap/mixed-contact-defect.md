# Charging integer contact losses to missed sites

At **722,000,000 agreements** in the [active product setting](active-products.md),
one more proper section per factor gives the following restrictions.
As there, $n=2^{30}$, $D=2^{29}-1$, the prime is at least $P_{\rm BLS}$,
the grid is injective and the positive interleaving width is arbitrary.
Use one fixed received word throughout and $A=722000000$.

Consider any remaining factor $H$ of last degree $q$ and **weight
exactly $4q$**. Write $C=[Y_4^q]H$, a nonzero polynomial in $X,Y_0$,
and $M=\deg_{Y_0} C$. At each site $a$ write $g_a$ for free contact
of $H$ and call the site high when $g_a\ge5q$. Then the following
table applies to every factor still carrying a trajectory.

| $q$ | $M$ at least | Total jet degree at least |
|---:|---:|---:|
| 1 | 5 | 6 |
| 2 | 10 | 12 |
| 3 | 13 | 16 |

In the cubic case the discounted degree $\Delta$ is at least
**9,527,404,462**. For $M=13,14$ there are at least **670,896,549**
high sites, including at least **180,931,485** outside each choice of
$A$ hits of each remaining word. These restrictions apply to individual
irreducible factors. The final count below still leaves an unresolved
population. It does not change the first-failure interval.

## Why the remainder matters

The [mixed partial argument](active-products.md#mixed-partials-and-the-active-product)
bounds the contact retained by a derivative using slots of index
at least $j$ by $jg_a/5$. There is a discrete improvement. In the
backward chart a term at order $h$ has last free degree at most
$\lfloor h/5\rfloor$. If $b_i$ of the slot-$i$ derivatives use
the last free derivative, the total order loss is at most
$\sum_{i=1}^4(5-i)b_i$ with $5\sum b_i\le h$. Thus a nonzero mixed
partial using indices at least $j$ retains order at least
$$
 j\lfloor g_a/5\rfloor+\min(j,g_a\bmod5).
$$
Indeed at fixed $h$ the lower bound is $h-(5-j)\lfloor h/5\rfloor$.
Minimizing over $h\ge g_a$ requires comparing only $g_a$ and
the next multiple of five.

For the last partial of order $q$ the lower bound is exactly
$g_a-\min(q,\lfloor g_a/5\rfloor)$ as a bound from these term
constraints. This function is nondecreasing. Dividing this partial
by $q!$ gives $C$. Take a remaining regular trajectory $f$, so
$C(X,f)\ne0$ by the active-product exclusions. Fix $A$ hits $I$ and
put $E=\sum_I g_a-\Delta$. Define
$$
 d_q(g)=g-5\min(q,\lfloor g/5\rfloor).
$$
Suppose $m$ counts any guaranteed roots of $C(X,f)$ at sites outside
$I$, with multiplicity. Its degree is at most $\Delta-q(D-4)$.
Multiplying the order bound at the hits by five and summing gives
$$
 \sum_{a\in I} d_q(g_a)+5q(D-4)+4E+5m\le\Delta.               \tag{1}
$$
For example, every hit whose contact is not a multiple of five
spends at least one extra unit. The number with $g_a=5q$ is at
least $6q(D-4)+5E-\Delta-(q-1)A$, by summing
$g\le 5(q-1)+6d_q(g)+5\mathbf1_{g=5q}$.

Write $r$ and $x$ for the high sites inside and outside $I$.
Before rounding, summing $\min(q,\lfloor g_a/5\rfloor)$ on $I$
gives a second inequality
$$
 (q-1)A+r\ge q(D-4)+E+m.                                    \tag{2}
$$
In fact every non-high site contributes at most $q-1$ to this sum,
and root counting gives the lower bound. By
[top-weight contact](top-jet-contact.md), $g_a\le\nu_2(C)$ at
every site, since the monomial $Y_4^q$ has length $q$ and maximum
weight $4q$. Thus $T^b Z^j$ in $C(a+T,y_a+Z)$ has $2b+j\ge g_a$.
As $j\le M$, the entire polynomial has a factor
$(X-a)^{s}$ at a high site for $s=\max(0,\lceil(5q-M)/2\rceil)$.
This holds independently of the value $f(a)$, giving $m=sx$.
In particular the same site supplies both a unit in (2) on a hit
and a penalty for missing it.

## One test with two local orders

Use a support in slots zero through three, with total jet degree at
most 13470 and derivative weight at most 5950. Impose free order
10672 on the high sites and 8938 elsewhere. Write $Z,P,U$ for the
support size and sums of total degrees and weights. The
[triangular counts](triangular-contact.md#formula) with last cap
zero give
$$
 \begin{aligned}
 Z&=62975692107264,&P&=507309354616255016,\\
 U&=276244281572132112,&R(8938)&=129909300756084106,\\
 R(10672)&=201533503365613019.
 \end{aligned}
$$
Write $h$ for the number of high sites. With a prospective count
$r$ of marked high hits, the strict discounted cutoff
$L=8938 A+(10672-8938)r$ gives dimension at least $LZ-DP+U$
by dropping the positive parts. The total free contact cost is at
most $nR(8938)+h(R(10672)-R(8938))$. Use the **least** integer
$r$ between zero and $A$ for which dimension strictly exceeds cost,
if one exists. A nonzero equation then vanishes on every trajectory
admitting any choice with at least that many high hits, by counting
its roots on that choice. It omits $Y_4$, so is coprime to $H$.
Remove this subpopulation by a single regular proper section. If
there is no such integer, no section is needed. On every remaining
trajectory, for every choice of $A$ hits, the actual numbers $r,x$
therefore satisfy $h=r+x$ and
$$
 37575647504466863\,r\le
 5451681212297025045956808+71624202609528913\,x .             \tag{3}
$$

For $q=1,2,3$ the [lower bounds on excess](active-products.md)
are $46502161,93010517,139525071$, respectively. Thus (2) gives
$r\ge a_q+sx$ for
$$
 (a_1,a_2,a_3)=(583373068,444752331,306137792).
$$
For $q=1,2$, taking $s\ge1$ contradicts (3) using $r\le A$.
For $q=3$ taking $s\ge2$ contradicts (3) already at $x=0$,
and the margin increases with $x$. This proves the table.

## Feeding the height back into the degree layers

Take $q=3$. If $M\ge15$, then $\Delta\ge18D-12=9663676386$.
Otherwise $M=13,14$ and $s=1$. If the integral excess is at least
$e$ on every word, put $a=3(D-4)+e-2A$. With $b,c,d$ the positive
coefficients in $br\le c+dx$ from (3), use
$$
 x\ge\left\lceil\frac{ba-c}{d-b}\right\rceil,\qquad
 \Delta\ge15(D-4)+4e+5x,\qquad r+x\ge a+2x .
$$
The first inequality uses (2), the second drops only the nonnegative
sum in (1). Apply the [height test](active-products.md) on row Q
with shifts $(16,12,3,48)$ in total degree, weight, last degree and
grade. For a spacing $\tau_H>e-1$, a slope $u$ is admissible when
$\Delta+12+e-1\ge uD$. This bounds $\tau_H$ below by the surplus
divided by the shifted count, giving the next integral excess bound.

| $e$ | $x$ at least | High sites at least | $\Delta$ at least | Next slope |
|---:|---:|---:|---:|---:|
| 139525071 | 177735723 | 661609238 | 9499842504 | $179/10$ |
| 142288573 | 180785497 | 670472288 | 9526145382 | $18$ |
| 142420858 | 180931485 | 670896549 | 9527404462 | |

The two updates are restrictions on the same factor and impose no
further sections. In particular the lower bound on $x$ holds for
each choice of hits left after the single section above.

If $M=14$, the coefficient of $Y_0^{14}$ in $C$ is divisible by the
high-site vanisher. It follows that $\Delta\ge17D-12+670896549
=9797702024$ in that case.

## Population and verification

Use the first population calculation of [active products](active-products.md),
enlarging the second pair by $(13470,5950)$ to $(336508,186088)$.
This allows one additional proper section, possibly different for
each factor, since the first directions sum and all second pairs
are bounded by these caps. The maximum over nonempty preliminary
regular products is at weights $(59,20)$, with discarded ceiling
$6480995765648818804262219516799435850$. An over-budget list would
leave at least $147614191856309837624559935010102088636$ trajectories,
with at least $49204730618769945874853311670034029546$ on one
factor. This statement uses its own population allowance.

[MixedContactDefect.lean](../../../ArkLib/Research/ProximityGap/Frontier/MixedContactDefect.lean)
checks the termwise loss inequalities, the divisibility of a sum
given the expansion, the polynomial root bound, the marked numerical
inequalities and the last cubic deduction given the two layer tests.
The chart expansion, projection and geometric count are written.
Run the [arithmetic check](../../../scripts/probes/fourth_order_lists/mixed_contact_defect.py)
after the active-product checks with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/mixed_contact_defect.py
