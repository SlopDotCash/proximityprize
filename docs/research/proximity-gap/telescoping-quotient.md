# A second equation by cancellation of local ranks

Let $n=2^{30}$. On every injective grid over a prime field
$p\ge P_{\rm BLS}$, at every positive width, a ball through the
following number of errors contains at most $\lfloor p/2^{128}\rfloor$
words. The gains are relative to the [cross-order bounds](cross-order-lists.md).

| Rate | Agreements $A$ | Safe errors | Gain | First failure at least |
|---|---:|---:|---:|---:|
| 1/2 | 724,885,733 | 348,856,091 | 541,892 | 348,856,092 |
| 1/4 | 476,825,494 | 596,916,330 | 1,740,747 | 596,916,331 |
| 1/8 | 314,262,204 | 759,479,620 | 1,755,803 | 759,479,621 |
| 1/16 | 208,457,708 | 865,284,116 | 1,315,190 | 865,284,117 |

This is a written proof with an [exact verifier](../../../scripts/probes/fourth_order_lists/telescoping_quotient.py).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/TelescopingQuotient.lean)
checks the cancellation inequality, the contact bookkeeping and the
four final budget tests on supplied counts. The construction of the
spaces, their ranks, the pole argument and the geometry below are
separate steps.

## Strategy

The [first-order quotient proof](sixteenth-list-quotient-jets.md)
counts local tests modulo a differential equation already known to hold.
Extending it to fourth order runs into a subtraction. We need an upper
bound on one local rank **minus** another. The fast bounds on both
ranks are upper estimates. Using the second estimate with a minus sign
can turn an invalid argument into a very persuasive numerical result.

The way out is to ask many related questions about the same list.
Reduce the order of contact at every site by exactly the local order
of the known equation. Also reduce each support cap by the degree
of that equation for the corresponding grading. Then the rank being
subtracted is exactly the rank required in the next question.
If no question gives a second equation, all the intermediate ranks
cancel. By the time the last rank is reached, the support is empty.
Only the first upper bound is needed.

Two details make this useful. A derivative bounds the contact lost on
the chosen hits. It suffices to differentiate the **whole product**
of the remaining factors once. And the equation found need only cut
one of those factors. We can count the words that would be lost by
discarding it and ask the questions again on the smaller product.
The small remaining factor needs a separate analysis of its Taylor
coefficients. This combination is the departure from the earlier
single quotient and cross-order arguments here. I have no claim of
priority for the underlying linear algebra.

## The chain of spaces

Use the notation of the [primary fourth-order argument](codimension-two-jets.md).
Pack rows into an indeterminate and call the coefficient field $F$.
Write $K=F(X)$, $D=k-1$, $\delta=A-D$. For a polynomial in $X,Y_0,\ldots,Y_4$
let $\Delta$ be the maximum of $x+D|\alpha|$ over its monomials
$X^xY^\alpha$. The three further degrees are total jet degree,
derivative weight with weights $0,1,2,3,4$, and degree in $Y_4$.
All four degrees add on products.

Let $G$ be a nonempty product of distinct primitive irreducible
factors over $F[X]$, all involving $Y_4$, with these four degrees
$\Delta,d,w,q$ respectively. At each site $a$ with received value $y_a$,
let $g_a$ be its order under
$$
 X=a+T,\quad Y_0=y_a+TU_0,\quad
 Y_j=U_{j-1}+TU_j\qquad (1\le j\le4).
$$
This is a polynomial in independent variables and order refers to $T$.
The change is invertible over $F(T)$, so $g_a$ is finite.
A word $f$ solving just one factor regularly has
$G_{Y_4}(X,j_4f)\ne0$ by the product rule. At any of its hits the
specialized derivative vanishes to order at least $g_a-1$ since
$\partial_{U_4}$ of the substitution equals $T$ times the
substituted $G_{Y_4}$. The $U_j$ specialize to the Hasse derivatives
of $(f(X)-y_a)/(X-a)$. Thus for **any** set $E$ of $A$ hits,
$$
           \sum_{a\in E}g_a \le A+\Delta-D=\Delta+\delta.       \tag{1}
$$

Choose auxiliary parameters $m,v,W,c$. At integer step $i\ge0$ set
$$
 P_i=(v-id,W-iw,c-iq),\quad L_i=mA-i(\Delta+\delta),\quad
 m_{ia}=(m-i g_a)_+ .
$$
A negative cap makes the support empty. Let $S_i$ be the dimension
of the global polynomial space with caps $P_i$ and strict cutoff
$\Delta(Q)<L_i$. Each jet monomial of degree $t$ contributes
$(L_i-Dt)_+$ dimensions. For the **local** image at $a$ use the same
jet caps, all powers of $X$, and reduce the substitution modulo
$T^{m_{ia}}$. Write $R_i$ for the sum of these exact image dimensions
over the grid. These dimensions are finite since we can truncate in
$X-a$. A threshold zero gives the zero space.

Require the image of $Q$ in each local space to be the image of a
multiple of $G$, with multiplier in the next local space. Multiplication
by the substituted $G$ injects that next space into this one. Indeed
orders add, so two representatives give the same product exactly when
their difference vanishes to the next threshold, including when
$m_{ia}\le g_a$. The caps fit by additivity. The cost is at most
$R_i-R_{i+1}$ by mapping into the direct sum of the local quotients.
At an actual hit on a solution of $G$ the multiple is identically zero
after specialization. Consequently $Q(X,j_4f)$ vanishes at the chosen
hits to total order at least
$$
              \sum_{a\in E}m_{ia}\ge mA-i(\Delta+\delta)=L_i
$$
by (1). Its degree is strictly below $L_i$ if nonzero. Thus it vanishes
identically for every such regular solution.

By Gauss's lemma, the space of global multiples of $G$ within the
source has dimension $B_{i+1}$ given by caps $P_{i+1}$ and cutoff
$L_i-\Delta=L_{i+1}+\delta$. This counts even divisibility over $K$.
If each step fails to produce a polynomial outside the multiples,
$$
                 S_i+R_{i+1}\le R_i+B_{i+1}.
$$
For $j\ge1$, $B_j-S_j\le\delta Z_j$ where $Z_j$ counts jet monomials
with caps
$$
 \left(\min\left(v,\left\lfloor\frac{mA-(j-1)\delta-1}{D}\right\rfloor\right)
       -jd,\quad W-jw,\quad c-jq\right).
$$
Indeed each nonempty width loses at most $\delta$ and $\Delta\ge Dd$.
Sum through the first empty space. A sufficient test for a polynomial
outside the multiples is therefore
$$
 \boxed{\quad mA Z_0-D P-nR>\delta\,\mathcal L(d,w,q),\qquad
               \mathcal L=\sum_{j\ge1}Z_j .\quad}                 \tag{2}
$$
Here $Z_0$ is the full jet count, $P$ its first moment in total degree,
and $R$ a common upper bound on the initial per-site rank. Dropping
positive parts only lowers the starting source dimension.
The loss is nonincreasing in **each** of $d,w,q$. Nothing in this
argument presumes generic local ranks or uniform contact orders.

## Removing the factors one at a time

Take the primary kernel and the off-factor bound of the
[cross-order proof](cross-order-lists.md#a-bound-off-the-exceptional-regular-solutions)
with the multiplicities below. Include every singular solution of an
exceptional factor in that bound as in the
[singular section argument](exceptional-hits.md#what-is-left-after-the-initial-cuts).
It remains to count words solving at least one exceptional factor,
regularly on each such factor they solve.

Start with their product $G$. Whenever (2) holds, its auxiliary
polynomial omits some irreducible factor $H$ of $G$. Pay for the words
solving $H$ and **no other factor still present** by the
[proper intersection estimate](cross-order-lists.md#the-last-proper-intersection).
Both equations vanish on these words and are coprime over $K$.
Delete $H$. A word solving several factors stays for the next step
as long as one remains. This proves coverage by induction even for
intersections. The auxiliary may change on every deletion.

For clarity, the derivative bound (1) at a deletion is used only
on words solving **exactly one** remaining factor. Those solving
several need no auxiliary equation at that step. Also, the auxiliary
here can involve $Y_4$. In the cross-order proof the absence of this
variable ensured coprimality. Here we chose $H$ to be absent from
the factorization of the auxiliary, which gives coprimality over $K$
directly. Thus their common zero set in the five Taylor coordinates
has dimension at most three. This persists after field extension
and the finite shifted power map. The transformed equations have
degrees at most $x_H$ and $10v+bW$ since the fourth derivative has
weight $10+4b$ in that map. Bézout gives total degree at most
$x_H(10v+bW)$. The recurrence and graph estimate on $H_{Y_4}\ne0$
use only $H$, so the proper intersection charge applies unchanged.

The total charge for the deleted factors uses just the former
cross-order formula with $j'=10v+bW$ for the new auxiliary support.
The initial product still has weighted degree at most
$10\lfloor v_4/l\rfloor+b\lfloor W_4/l\rfloor$ by the common
multiplicity. This bounds the sum of the degrees charged.

Here are the auxiliary parameters, all with $m=8000$. The primary
parameters $m_4,W_4,v_4,L_4,b$ stay as in the
[codimension-two calculation](codimension-two-jets.md#interpolation-and-notation).

| Rate | Primary $l$ | $W$ | $v$ | $c$ | Degrees left for weights $4,5,6,\ldots$ |
|---|---:|---:|---:|---:|---|
| 1/2 | 41 | 5600 | 10809 | 900 | 18, 15, 10, 4 |
| 1/4 | 47 | 7520 | 14262 | 1128 | 22, 20, 17, 12, 6 |
| 1/8 | 65 | 9040 | 18836 | 1020 | 29, 26, 24, 20, 15, 9, 1 |
| 1/16 | 66 | 10600 | 25006 | 1248 | 32, 29, 26, 22, 16, 8 |

The verifier checks (2) at $(2,8,2)$, at $(d+1,w,1)$ for each
displayed degree $d$ and weight $w$, and at $(1,w_{\max}+1,1)$.
Thus when the procedure stops there is at most one factor because
$q\ge2$ implies $w\ge8,d\ge2$. If present it is linear in $Y_4$
and covered by the table. Loose cells such as degree one and weight
ten do no harm. The verifier also checks that (2) fails for at least
one of the same tests on decreasing $A$ by one.

## The remaining rational equation

Write it as $S Y_4-P_0=0$, with $S,P_0$ coprime over $K$ in the lower
four jets. Take the indicated upper bound $d$ and derivative weight $w$.
Use $u=10$, a step $s\ge0$ from the verifier, $w_i=u+is$,
$J=ud+sw$, $\eta=J-w_4$ and $e=\max(u,s+\eta)$.
Thus $S$ has weight at most $\eta$, and $e\ge s$.
Let $M_i=\prod_{j=0}^i w_j$ and $B_0=kn/A$.
We will charge at most
$$
 \frac{e^4 B_0^4}{M_3}\times
 \begin{cases}
   1 & w\le6,\\
   \max(1,AJ/(nw_4))& w\ge7 .
 \end{cases}                                                   \tag{3}
$$

### The coefficient omits $Y_3$

This is automatic for $w\le6$. At a transcendental centre use only
$c_0,\ldots,c_3$ as free coordinates. On $S\ne0$ the Taylor recurrence
gives $c_{4+h}$ with denominator $S^{h+1}$ and numerator weight at most
$$
               w_4+hs+(h+1)\eta.
$$
For $h=0$ this is $P_0/S$. In the coefficient of offset $h>0$,
each slot $i$ at offset $r$ contributes a scalar times $c_{i+r}$
with denominator exponent $(i+r-3)_+$. Its numerator weight is at
most $w_i+rs$ plus $\eta$ times that exponent. The terms from $P_0$
have exponent sum at most $h$. In $S Y_4$ omit the unknown linear term
$\binom{4+h}{4} S c_{4+h}$. The slot $Y_4$ at offset $r$ costs $r+1$.
Either a positive offset was assigned to a slot of $S$, costing at
least one less than that offset because $i\le2$, or a positive offset
was spent on a coefficient in $X$. In either case the total cost is
at most $h$. Clearing to $S^h$ and dividing by the linear multiplier
proves the recurrence. All multipliers used are nonzero since $p>k$.

A prefix of length $r$ therefore has affine conditions of degree at
most $re$ after clearing to the largest denominator in the prefix and
using the finite power substitution. Indeed
$w_4+hs+(h+1)\eta\le u+(4+h)e$ and the earlier coefficients fit
the same bound. The map retains the initial four coefficients.
[Pinned incidence](pinned-incidence.md) on the open part of affine
four-space gives $e^4 B_0^4/M_3$.

### The coefficient involves $Y_3$

There is a genuine reason to change charts. For example, if $P_0=1$
and $S=Y_3$, one gets $c_4=1/c_3$ and $5c_5=-4/c_3^3$. The preceding
denominator bound would give only the second power. Retain $Y_4$ as
an independent coordinate on the initial hypersurface. The
[linear last-slot recurrence](exceptional-hits.md#small-equations-at-a-transcendental-centre)
gives $c_{4+h}=N_h/S^h$ with numerator weight at most
$w_4+h(s+\eta)$, also for $4+h=k$. Every actual solution has $c_k=0$.
We claim this is a **proper** equation on the initial hypersurface.

On $K(Y_0,\ldots,Y_3)$ set
$$
 \mathcal D=\partial_X+\sum_{i=0}^2(i+1)Y_{i+1}\partial_{Y_i}
              +4(P_0/S)\partial_{Y_3}.
$$
On the graph, $c_{4+h}=4!\,\mathcal D^h(P_0/S)/(4+h)!$.
Indeed the truncated exponential of $\mathcal D$ through degree $k$
preserves products by Leibniz, sends $X$ to $X+T$, and its images
of the four slots have the prescribed successive derivatives. The
implicit Taylor recurrence has a unique solution to this order.

Choose an irreducible factor $V$ of $S$ involving $Y_3$ with multiplicity
$a>0$. In the localization at $V$, $\partial_{Y_3}V$ is a unit since
the degree is below the characteristic. Coprimality gives $P_0/S$
pole order $a$. If $H=U/V^h$ has pole order $0<h<p$ with $U$ a unit,
$\partial_{Y_3}H$ has exact pole order $h+1$ by differentiating the
denominator. Each other ordinary derivative has pole order at most
$h+1$. Thus $\mathcal D H$ has exact pole order $h+1+a$.
The order stays below $k(d+1)<p$ through the required steps.
Consequently $N_{k-4}$ is nonzero on the generic graph, as claimed.

Here $w\ge7$ and $w_4\le4e$ for every step in use. The additional
proper cut costs at most $ke$ in the lifted coordinates. Its
intersection with the initial hypersurface has dimension at most three
and sum of degrees at most $Jke$. As in the other chart every affine
condition on the first $r$ Taylor coefficients costs at most $re$,
now on an open set retaining the first five coordinates.
The regular solutions therefore cost at most
$$
     Jke(e B_0)^3/M_4
         = (AJ/(nw_4)) e^4 B_0^4/M_3.
$$
This proves (3). Since at most one equation remains, use the maximum
over the row of the degree table. The ceilings of the resulting
multipliers of $B_0^4$ are $307,868,2168,2366$. Add this charge to
the off-factor and deletion charges above. Even after rounding up these
multipliers, all four sums are below the BLS budget.

## Initial rank in the auxiliary space

For reproducibility we give the fourth-order version of the
[Taylor band argument](taylor-hilbert-lists.md#converting-the-matrix).
At fixed total jet degree $t$ write $C_c(t,h)$ for the number of
nonnegative quadruples $(i,j,a,r)$ of sum at most $t$, weight
$i+2j+3a+4r<h$ and $r\le c$. Omit the subscript for no cap.
Values for negative degree or nonpositive cutoff are zero.
Translations in $X,Y_0$ preserve the local spaces. At the origin group
columns by $y=$ derivative weight minus the $X$ exponent. Only
$t-m<y\le W$ can survive. Each block has column bound
$C_c(t,W+1)-C_c(t,y)$.

For $M=m+y-t\le W$ the row bound is $C_c(t,M)$.
Indeed set $U_i=T^i Y_i$ after substitution, using the translated
$Y_0$, and use the signed partial sums $V_i=\sum_{j=0}^i(-1)^j U_j$.
Here these $U_i$ denote rescaled inputs, distinct from the free
variables in (1). The column has common shift $T^{-y}$.
The $V_i$ begin in orders $i+1$ with independent leading variables.
Both changes of basis preserve the cap on slot four and do not raise
derivative weight. If $y>0$ as well, subtract $C_c(t,y)$ and add the
dimension of the space of polynomials of weight below $y$ on the band
$$
 t\ge x_1\ge x_2\ge x_3\ge x_4\ge0,\qquad x_4\le c,\qquad
 M\le x_1+x_2+x_3+x_4\le W.
$$
To see this use the two projections to low coefficients in the $U,V$
bases at cutoffs $y,M$. The rank of the second restricted to the
kernel of the first equals the difference in their ranks plus the
rank of the first on the kernel of the second. Dehomogenize at
$U_0=1$ and use variables $U_i/V_{i-1}$ as in the linked argument.
A $V$ monomial becomes a product of signed binomials with exponents
the four tail sums $x_i$. The low coefficients give the evaluation
of binomial polynomials, equivalently ordinary polynomials, of weights
$1,2,3,4$. The characteristic exceeds all relevant indices.

Put $z=W+1-M$. In this evaluation space it suffices to retain just
quadruples counted in $C_c(t,y)$ that also satisfy
$$
          r<z,\qquad 4i+3j+2a+r\le4t-M .
$$
Indeed the last variable and the sum each take values in intervals
of sizes $c+1$ and $z$ respectively. Their monic vanishing polynomials
have only a power of the last variable in top weight. Take the product
of falling factorials of orders $i,j,a,r$ on
$t-x_1,x_1-x_2,x_2-x_3,x_3-x_4$. The unique highest weighted monomial
is the indicated one up to sign. The product vanishes if the sum
constraint $i+j+a+r\le t$ or the displayed weighted constraint fails.
Reduction strictly lowers weight.

For the first omission subtract
$C(t-z,y-4z)-C(t-c-1,y-4(c+1))$ when $z\le c$, otherwise zero.
For the second restrict to $r<q'=\min(z,c+1)$. Substitute
$\ell=y-1-i-2j-3a-4r$. The weighted violation is equivalent to
$$
          4\ell+5j+10a+15r<m+5(y-t)-4 .
$$
Reduce this strict cutoff to $U=\min(m+5(y-t)-4,\lfloor5y/2\rfloor)$
to ensure $i\ge0$. Subtract all violations of
$\ell+j+2a+3r\ge y-1-t$ even if they were never counted. Writing
$F,H$ for the unrestricted counts strictly below their arguments
with weights $(4,5,10,15)$ and $(1,1,2,3)$, the additional saving
is at least
$$
 F(U)-F(U-15q')-H(y-1-t)+H(y-1-t-3q').
$$
These are the two terms in the verifier's `gain`. It sums them over
row blocks by progression prefixes, splitting at changes of $q',U$
and by parity. The count $C_c$ uses the sixteen terms of the Gaussian
binomial numerator and subtracts the shifted count at $r\ge c+1$.
The split between rows and columns may be chosen arbitrarily in the
valid range. The initial rank bound needs no optimality assumption.
The script also compares 48 homogeneous layers with direct elimination
at small parameters. These controls test the implementation. The
production bounds use the formulas above.
