# Dividing by the hit polynomial and following the normal equations

A possible shortcut to the list threshold is to choose a low-order
differential equation after seeing the entire word. Rank computations
for a particular support can miss dependencies. To test this proposal,
we can allow every monomial of sufficiently low discounted degree and
all dependencies, even across distinct sites. This gives the following
obstruction on the actual dyadic grid.

Let $n=2^{30}$ and $p$ be prime with $n\mid p-1$. On any coset
of the subgroup of size $n$, in each row there is one word for which
the [free contact kernel](kernel-slicing.md) is zero for every
multiplicity $m\ge1$ and every slot order through $r$ when the
discounted degree is strictly below $m\lambda$.

| Rate | Target agreements | $r$ | $\lambda$ | Same test at $r+1$ |
|---|---:|---:|---:|---:|
| 1/4 | 278,921,216 | 77 | 278,924,872 | 278,832,534 |
| 1/8 | 142,606,336 | 107 | 142,635,478 | 142,586,875 |
| 1/16 | 71,303,168 | 244 | 71,305,195 | 71,294,104 |

The final column indicates the limit of this certificate. The result
concerns equations with free contact at all sites. It leaves the size
of the actual list open.

The idea is to retain the degree of the first nonzero homogeneous part
*after* imposing all hits. Dividing out their product turns the
constant family of messages into a moving space of rational functions.
The equations cutting out that space have high degree in the parameter.
To use this fact at arbitrary multiplicity we have to control the cost
of moving in the tangent directions too. Relations among powers of
linear forms give a polynomial basis over the function field with
a short degree bound.

## A common family and hit-polynomial division

Work on the subgroup, using the change of scale in
[kernel slicing](kernel-slicing.md) for cosets. For this section take
$n=qh$, $k=dh$, $D=k-1$, $t=d+1<q-1$, and $d\le r<D$.
Use $F=\mathbb F_p$ or an extension. Write $\zeta$ for an element
of order $q$. A phase fixes the sum modulo $q$ of the exponents of
a $t$-subset $S$ of the nonidentity $q$-th roots of unity. Write
$L_S(Z)=\prod_{b\in S}(Z-b)$ and fix one locator $L_*$ in that phase.
Let $H$ vanish simply at all but one of the $h$ sites of $X^h=1$
and be monic of degree $h-1$. Use
$$
 y(x)=H(x)L_*(x^h)/x^h,\qquad
 f_S(X)=H(X)(L_*(X^h)-L_S(X^h))/X^h.
$$
The constant and leading coefficients cancel. Varying the $d$ free
locator coefficients parametrizes $V=H F[X^h]_{<d}$ by an affine
isomorphism, where the degree bound is in $X^h$. Every $f_S$ has
exactly $B=D+2h$ hits, with monic hit polynomial $G=HL_S(X^h)$.

Suppose the phase carries a probability distribution with
$$
 \mathbb E_S\operatorname{mult}_{f_S} P\le u\deg P                 \tag{1}
$$
for every nonzero polynomial on $V$ over any extension field.
We give such distributions below. Suppose $Q\ne0$ has free forward
contact $m$ at every site and discounted degree
$\Delta=\max(X\text{-degree}+\sum_i(D-i)\alpha_i)<mA$,
where $\alpha$ is the exponent vector in the jet slots.
Here $D<A<B$. Over $F(X)$ the order-$r$ Hasse jet image $V_r$
has dimension $d$ by the first $d$ rows of the binomial Vandermonde
matrix on $0,h,\ldots,(d-1)h$ and triangular multiplication by $H$.

Let $e$ be the least normal degree of $Q$ along $V_r$, meaning
the minimum number of coordinates from a linear complement in any
nonzero term after splitting the jet space. A nonzero coefficient at
that degree has degree less than $mA/(D-r)-e$ on $V_r$. Use (1) on
this coefficient. For some $S$, the first nonzero homogeneous part
$P_j(X,Z)$ of $Q(X,j_r f_S+Z)$ has degree $j\ge e$ satisfying
$$
                 j-e\le u(mA/(D-r)-e).                         \tag{2}
$$
Indeed a tangent term of the chosen coefficient survives translation,
and translating along $V_r$ preserves the $e$-th power of its ideal.
In particular $P_j\in I(V_r)^e$.

Let $C_G$ be truncated multiplication by the Hasse jet of $G$,
so $(C_G Z)_i=\sum_{a=0}^i G^{[i-a]}Z_a$. Then
$$
          G^{-m}P_j(X,C_G Z)\in F[X,Z].
$$
At any hit $x$, both $f_S-y(x)$ and $G$ are divisible by $X-x$.
The translated jet plus $C_G Z$ therefore fits the forward chart
with integral free parameters, by factoring $X-x$ before truncated
multiplication. Extract the terms of degree $j$ in $Z$ to obtain
the required divisibility at each hit. The product is squarefree
and the substitution invertible over $F(X)$.

Rescale $Z_i=X^{-i}U_i$ and multiply by $X^{rj}$. The resulting
nonzero homogeneous polynomial $\mathcal R$ has
$$
 \deg_X\mathcal R < \tau=(2h+r)j-m(B-A).                        \tag{3}
$$
Each replaced slot $i$ costs at most $B-i$ before clearing
denominators since $\deg(G^{[i-a]}X^{-a})\le B-i$ as a
Laurent polynomial. Each untranslated jet factor costs at most
$D-i$. This proves (3), in particular $\tau>0$.

Identify an input with its series $\sum U_i T^i$ modulo $T^{r+1}$,
and make the constant invertible change $s=(1+T)^h$ about $s=1$.
The factors $H$ cancel upon dividing a jet in $V_r$ by the jet
of $G$. Thus in the new coordinates
$$
 \mathcal R\in I(W(X^h))^e,\qquad
 W(Y)=\left\{\frac{p(s)}{L_S(Ys)}\bmod (s-1)^{r+1}:\deg p<d\right\}.
                                                                    \tag{4}
$$
Here $p$ denotes a numerator polynomial over the function field.
In fact the normalized series of a quotient uses the argument
$X(1+T)$, and $(X(1+T))^h=X^h s$.

## Two polynomial frames

Write $L=L_S$ and $n_0=r+1$. Pair truncated series by the
coefficient of $(s-1)^r$ in their product. This pairing is perfect
by its anti-diagonal matrix. The linear forms annihilating $W(Y)$
have the following basis under this pairing,
$$
                     L(Ys)s^i,\qquad 0\le i\le r-d .
$$
They annihilate $W$ since $i+\deg p<r$. These forms remain
independent at every finite $Y$ over the algebraic closure. Indeed
$L(Ys)$ has order at most one at $s=1$ since its roots are simple
and nonzero. A nonzero polynomial of degree $\le r-d$ cannot
bring that order up to $r+1$. Their leading coefficient vectors
in $Y$, represented by $s^{t+i}$, are independent too, since $s$
is a unit. Each has degree $t$.

For the tangent space itself there is a basis over $F(Y)$ with
polynomial entries of degree at most
$$
                 R=r+\lceil(r+1)/d\rceil-1.
$$
Here is a construction. Set $l=\lceil n_0/d\rceil$. First,
the map
$$
 (a_b)_{b\in S}\longmapsto\sum_{b\in S}a_b(Y)(Y-b)^{n_0}
$$
from coefficient polynomials of degree $\le l-1$ onto polynomials
of degree $\le n_0+l-1$ is surjective. To see this put
$N=n_0+l-1<p$ for the parameters here. A functional $\phi$
annihilating the image gives a polynomial
$\phi((Y-Z)^N)$ in $Z$ vanishing to order at least $l$ at each
$b$, by differentiating in $Z$. Its $tl>N$ zeros force it to vanish
identically. All binomial coefficients are units, hence $\phi=0$.

Consequently the relations
$\sum_b a_b(Y)(Y-b)^{n_0}=0$ with $\deg a_b\le l$ have rank $d$
over $F(Y)$. Every vector of constants satisfying the relation at
$Y=0$ extends to such a relation, by dividing the residual by $Y$
and applying surjectivity. Use a basis of these constant vectors.
Map the relations to
$$
        \sum_b a_b(Y)\frac{(Y-b)^{r+1}}{Ys-b}
                      \pmod{(s-1)^{r+1}}.
$$
The zero sum of numerators eliminates the leading term of the
common numerator in $s$, leaving degree $<d$. Partial fractions
give independence before truncation, and reduction stays injective
on these numerators. At order $i$ in $s-1$ each summand has
coefficient $a_b(Y)(-Y)^i(Y-b)^{r-i}$. Its possible term of
degree $l+r$ cancels in the sum by the leading coefficient of the
relation. This proves the claimed bound, including the saving of one.

## The simultaneous degree charge

Let $e'\ge e$ be the actual order of $\mathcal R$ along $W(X^h)$.
Substitute $U+\sum_i v_i w_i(X^h)$ where the $w_i$ are the
tangent basis just constructed. Some coefficient of $v$-degree
$j-e'$ is nonzero, homogeneous of degree $e'$ in $U$, and is
a polynomial in the conormal forms alone. In coordinates splitting
$W$ and a complement, this is exactly the part of minimum normal
degree with every tangent variable replaced by an independent
parameter. This extraction uses no factorials.

That coefficient has $X$-degree less than $\tau+hR(j-e')$.
It has degree at least $ht e'$. Indeed, expressing it in degree-$e'$
monomials of the conormal forms initially gives rational
coefficients in $X$. A finite pole of largest local order would
give a nonzero relation among their specializations after clearing
that pole. The forms are independent there, so their monomials are
independent. The coefficients are therefore polynomials. Independence
of the leading forms likewise precludes cancellation at the top
degree. We obtain
$$
                  ht e<\tau+hR(j-e).                          \tag{5}
$$

Let $a=D-r$, $b=B-A$, $c=2h+r$, $u=P/Q_0$ and $y=j-e$.
The three inequalities are
$$
 bm<c(e+y),\qquad bm+ht e<c(e+y)+hR y,\qquad
 a(Pe+Q_0 y)\le PAm .
$$
Multiply respectively by
$a[h(tQ_0+RP)-c(Q_0-P)]$, $ac(Q_0-P)$ and $ch(t+R)$.
For the stated rows the first is positive and the others nonnegative.
Cancellation gives a contradiction if
$$
                 c(t+R)PA\le a(tQ_0+RP)(B-A).                 \tag{6}
$$
Take $A=\lambda$ from the table. Lower orders embed by ignoring
extra slots in the chart, and any smaller cutoff also works.

## Balancing the locator distribution

We prove (1) with $u=9/(q-1)$ for **every phase** when $d=8$,
$t=9$ and $q=32,64,128$. This is sharp for a distribution on
one phase. Some usable root has inclusion probability at least
$9/(q-1)$, and evaluation at that root gives a linear test.
The uniform distribution need not balance all first exposures.
At $q=32$ the bounds on the uniform probabilities alone would
only give the preceding order 76 in (6).

For any available $M$-set of exponents in $\mathbb Z/q$ and any
prescribed sum, bound the number of its $b$-subsets with that sum
between $l(M,b)$ and $u(M,b)$. Use $[0,1]$ at $b=0$ and for $M=q$
use the minimum and maximum of the exact subset sum distribution.
To remove one exponent, subtract the count of $(b-1)$-subsets of
the remainder with shifted sum. Hence the bounds for $(M,b)$ are
$$
 \max(0,l(M+1,b)-u(M,b-1)),\qquad
 \min\left(u(M+1,b)-l(M,b-1),
           \left\lfloor\binom M{b-1}/b\right\rfloor\right).
$$
The last upper bound follows since any $b-1$ elements have at
most one completion. This gives $l(q-1,9)>0$ in all rows.

Fix a phase. Let $G_0$ be the Gram matrix of the rows of the
root-by-locator incidence matrix, over the reals. Its diagonal
entries count subsets containing one root and its other entries
count subsets containing two. Thus the bounds above give

| $q$ | Diagonal interval | Off-diagonal interval |
|---:|---:|---:|
| 32 | 182772–183041 | 48664–48876 |
| 64 | 52828828–52830509 | 6816400–6817052 |
| 128 | 9811829740–9811841797 | 622972544–622974844 |

Write $\alpha,\beta$ for the interval midpoints, $w_1,w_2$ for
their full widths and $\delta=\alpha-\beta$. Write
$G_0=\delta I+\beta J+E$ with $J$ all ones. For $\Pi$ subtracting
the coordinate mean, $\|\Pi E\|_\infty\le w_1+(q-2)w_2=\epsilon$
by the row sum bound and $\|\Pi\|_\infty\le2$. Also
$\|\Pi G_0\mathbf1\|_\infty\le9w_1$ since the row sums are nine
times the diagonal entries. Solve on the zero-sum subspace
$$
 (\delta I+\Pi E)z=-\Pi G_0\mathbf1 .
$$
The geometric series converges since $\epsilon<\delta$, giving
$\|z\|_\infty\le9w_1/(\delta-\epsilon)<1/50$. Assign each locator
weight $\sum_{x\in S}(1+z_x)$ and normalize. All first inclusion
probabilities are equal by $\Pi G_0(\mathbf1+z)=0$. Later
conditional probabilities, exposing in uniform order, are at most
$51/49$ times their uniform-distribution counterparts.

For $2\le b\le8$ remaining, $M=q-10+b$. Improve the lower count by
taking its maximum with
$$
 \left\lceil\binom M{b-2}
        (M-b+1-q/2)/\binom b2\right\rceil.
$$
Indeed after $b-2$ choices the involution giving the remaining sum
has at least $q/2-1$ disjoint pairs before excluding up to $q-M+b-2$
vertices. Each completed set was counted $\binom b2$ times.
Divide $u(M-1,b-1)$ by the improved denominator and multiply by
$51/49$. In each case this stays below $9/(q-1)$.

Now apply the [hyperplane restriction argument](kernel-slicing.md#a-uniform-multiplicity-bound-on-the-locators)
with these conditional probabilities. At each prefix remove all
available root factors from the test polynomial and charge their
expected multiplicities by their inclusion probabilities. The
remaining polynomial restricts nontrivially to each next root
hyperplane, with degree no larger and multiplicity no smaller.
Down to three remaining roots these hyperplanes are distinct since
the ratio of the first two variable coefficients determines the root.
With two remaining roots, each admissible pair gives a distinct
point of a line. Its probability is the inclusion probability of
either member, so the univariate root bound finishes the induction.

## Checks and scope

Run `python3 -B scripts/probes/moving_conormals.py` for the
[exact count and degree checks](../../../scripts/probes/moving_conormals.py).
[MovingConormals.lean](../../../ArkLib/Research/ProximityGap/Frontier/MovingConormals.lean)
checks the elimination and numerical specializations given the three
inequalities. The frame, division and probability arguments are
written. The related [moving secant argument](moving-secants.md)
improves the excluded orders by using several parameter values
and varying the nodes themselves.
