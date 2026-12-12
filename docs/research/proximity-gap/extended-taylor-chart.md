# Saving a power of the separant at each Taylor step

The [weighted separant estimate](weighted-separant-lists.md) can charge
regular solutions at about half its leading cost at order three. The same
idea works on the intersection of several equations. At order four it
bounds all but the solutions on common factors involving the fourth jet.
All arguments here are written proofs. The [integer replay](../../../scripts/probes/fourth_order_lists/extended_chart.py)
checks the numerical inputs.

## One more coordinate

When determining the Taylor coefficients of an implicit solution, the
first division by the separant recurs in every branch of the substitution.
Keep that coefficient as a separate coordinate. One equation linear in
the new coordinate accounts for its full cost, even when three agreement
equations are imposed. This uses the degree of a graph in a product of
projective spaces.

Fix a field $F$, $d\in\{3,4\}$, positive integers $v,u$, nonnegative
integers $W,b$, and $d+2\le k\le A\le n$. Write
$$
 w_i=u+ib,\qquad J=uv+bW,\qquad M_d=\prod_{i=0}^d w_i,\qquad
 \delta_d=J-w_d\ge0.
$$
Assume characteristic zero or characteristic greater than $k,v,w_d$.
Use the constants
$$
 E_d=w_d+k(b+\delta_d),\qquad F_d=w_d+k(b+2\delta_d),\qquad
 P_s=\prod_{i=1}^s\frac{n-k+i}{A-k+i}.
$$
A list consists of distinct polynomials of degree below $k$ over $F$
each agreeing with a fixed received word at at least $A$ of $n$ distinct
field sites. It suffices to bound an arbitrary finite list.

For $H\in F[X,Y_0,\ldots,Y_d]$ of weighted jet degree at most $J$, use
a centre $\xi$ transcendental over $F$ and then an algebraic closure of
$F(\xi)$. Write $c_i$ for the coefficient of $T^i$ in $f(\xi+T)$,
$y=(c_0,\ldots,c_d)$, $z=c_{d+1}$, $S=H_{Y_d}(\xi,y)$. Consider
solutions of the polynomial identity
$$
 H(X,f(X),f^{[1]}(X),\ldots,f^{[d]}(X))=0
$$
in Hasse derivatives with $S\ne0$. The coefficient of $T$ in the
identity at $\xi+T$ gives
$$
 H_1=H_X(\xi,y)+\sum_{i=0}^{d-1}(i+1)c_{i+1}H_{Y_i}(\xi,y)
                    +(d+1)S z=0.                                      \tag{1}
$$
It has weighted degree at most $J+b$ in $y$ and ordinary degree at
most one in $z$.

For $1\le h<k-d$ we obtain
$$
 c_{d+h}=\frac{N_h(y,z)}{S^{h-1}},\qquad
 \deg_w^y N_h\le w_d+hb+(h-1)\delta_d,\qquad \deg_z N_h\le h.            \tag{2}
$$
Indeed $N_1=z$. For $h\ge2$, the coefficient of $T^h$ in the identity
has linear term $\binom{d+h}d S c_{d+h}$ with nonzero multiplier. In
each remaining term, a jet $Y_i$ taken at offset $l$ contributes
$\binom{i+l}i c_{i+l}$. The positive excesses $a=i+l-d$ sum to at most
$h$, each strictly less than $h$. The total exponent of denominators
$\sum_{a>0}(a-1)$ is at most $h-2$. This holds for a singleton since
$a\le h-1$, and for two or more terms by their sum. The degree in $z$
is at most $\sum_{a>0}a\le h$. For the weight in $y$, each jet costs at
most $w_i+lb$ plus $\delta_d$ times its exponent of denominator. Clear
to $S^{h-2}$, whose weight is at most $(h-2)\delta_d$. The resulting
weight bound is
$$
 J+hb+(h-2)\delta_d=w_d+hb+(h-1)\delta_d .
$$
Division by the linear multiplier gives (2).

Clear all coefficients of the length-$k$ series to denominator $S^k$.
Each agreement at a given site is then cut out by an equation with
degrees at most $(E_d,k)$ in $(y,z)$ using the weights in $y$. On
$S\ne0$ the series gives a map to polynomials of degree below $k$
retaining $y,z$ and recovering all regular solutions. The map need
not satisfy the differential identity away from the requested list.
When only $y$ is used, the [original recurrence](weighted-separant-lists.md#the-weighted-taylor-recurrence)
works unchanged at either order. The denominator exponent $2h-1$
gives the bound $F_d$ on agreement cuts in $y$.

## The graph degree

Pull back $y_i=\lambda_i+q_i^{w_i}$ where each $\lambda_i$ avoids the
finite set of listed values. This finite surjection gives $M_d$ distinct
points above each listed $y$ by separability. Weighted degrees become
ordinary degree bounds in $q$.

Let $V$ be an irreducible subvariety of the affine $q$-space, of
dimension $s$ and degree $\Delta$, meeting $S\ne0$. The closure
$\Gamma$ of (1) over this open set in
$\overline V\times\mathbf P^1$ has dimension $s$ since it is the graph
of a function on a dense open subset. Under the embedding by all
bihomogeneous monomials of bidegree $(E_d,k)$ its degree is at most
$$
 \Delta C_{d,s},\qquad
 C_{d,s}=E_d^s+s k(J+b) E_d^{s-1},\qquad C_{d,0}=1.                    \tag{3}
$$

To see this, let $B(r)$ be the Hilbert function of the homogeneous
coordinate ring of $\overline V$. The bihomogenization of (1) to
bidegree $(J+b,1)$ is nonzero in this ring with two homogeneous
coordinates adjoined for $\mathbf P^1$. Its multiplication is
injective because the ring is a domain. The degree-$t$ Hilbert
function of the embedded graph is therefore at most
$$
             (kt+1)B(E_dt)-kt B(E_dt-(J+b)).
$$
Indeed every monomial of bidegree $(E_dt,kt)$ splits into $t$ factors
of bidegree $(E_d,k)$, and all multiples of the equation vanish on
the graph. The Hilbert polynomial for $B$ has leading term
$\Delta r^s/s!$. In the displayed difference only that term contributes
to $t^s$, giving (3) after multiplication by $s!$. For the degree
convention see [Stacks Project, numerical intersections](https://stacks.math.columbia.edu/tag/0BEL).

Each agreement equation becomes a hyperplane after bihomogenizing and
embedding. The [incidence estimate](weighted-separant-lists.md#the-incidence-estimate)
now gives at most $\Delta C_{d,s} P_s$ lifted points of the requested
list on this graph. In detail, on any irreducible component of dimension
$j>0$ meeting the open chart the map to polynomials still has finite
fibres. Thus at most $k-j$ evaluations can agree identically by
Vandermonde independence. With $a$ such evaluations, each remaining
hyperplane contributes sections of total degree at most the component
degree, and each requested point is counted at least $A-a$ times.
Inducting from dimension zero costs a factor
$(n-a)/(A-a)\le(n-k+j)/(A-k+j)$ per step. Points at infinity can
only increase the degree bound. This also proves the estimate summed
over components with dimension at most $s$ and sum of degrees at most
$\Delta$, since both $C_{d,s}$ and $P_s$ are nondecreasing in $s$.

## Order three

Put $D_0=1+2k(v-1)$. Suppose a nonzero equation $Q$ through order
three holds identically on all list members. Its jet monomials have
total degree at most $v$ and derivative weight at most $W$, where
$Y_i$ has derivative weight $i$. Then the list size is at most
$$
 R_3=P_3\left(\frac{J C_{3,3}+vJ^2 F_3^2}{M_3}
                    +v(v+1)D_0^2\right).                              \tag{4}
$$
Factor over $F(X)$ and clear denominators separately. For a distinct
irreducible factor $G$ involving $Y_3$, denote its weighted degree by
$j_G$ and total jet degree by $v_G$. The preimage of its initial
hypersurface has degree at most $j_G$. Apply (3) on each component
with $H=G$ where the separant is nonzero. This gives at most
$j_G C_{3,3}P_3/M_3$ regular solutions. The sum of $j_G$ is at most
$J$ since weighted degrees add under multiplication.

The [singular argument](weighted-separant-lists.md#keeping-the-original-equation-on-singular-branches)
is unchanged. A first nonzero derivative of order $h+1\ge2$ in
$Y_3$ puts the solution on the proper intersection of $G$ and its
$h$-th derivative, with the latter regular. The initial equations
retain codimension at least two under transcendental specialization,
algebraic closure and finite pullback. The ordinary chart in $y$ with
weight bound $F_3$ thus costs at most $j_G^2 F_3^2 P_2/M_3$ per index.
Sum using $\sum_G v_G j_G^2\le vJ^2$. The product of leading
coefficients and all lower-order factors has total jet degree at most
$v$ and accounts for every remaining solution by the order-two
separant chain, at cost at most $v(v+1)D_0^2 P_2$. Here $P_2\le P_3$.

## Several equations through order four

Let $\mathcal Q$ be a nonempty finite family of nonzero equations
through order four with the same support bounds $v,W$, holding
identically on the list. Take the gcd over $F(X)$ and write it as
$G_4 G_{\rm low}$, where $G_4$ consists of exactly the factors
involving $Y_4$, with their multiplicities. Among all list members,
those **not** solving $G_4=0$ number at most
$$
 R_4=R_3+P_3\frac{J^2 C_{4,3}+vJ^3 F_4^2}{M_4}.                       \tag{5}
$$
In particular (5) bounds the entire list if the gcd has order at most
three, including the case of coprime equations.

Divide the equations by the gcd. Every member under consideration
either solves $G_{\rm low}=0$ or solves all the quotients, which have
gcd one. Pick one quotient $Q$ and an $F(X)$-linear combination $R$
of the quotients coprime to $Q$. Indeed each irreducible factor of $Q$
excludes a proper linear subspace of combinations, and the field is
infinite. If a quotient is a nonzero constant in the jets, the second
case has no members. Clear denominators. All jet degree bounds are
preserved, since degrees add on products, and linear combinations can
only decrease the maximum.

In the pulled-back initial space of dimension five the intersection
$Q=R=0$ has dimension at most three and sum of degrees at most $J^2$.
Coprimality gives the dimension bound over $F(X)$, retained after the
isomorphism $X\mapsto\xi$, scalar extension and the finite power map.
Bézout applies to the two pulled-back equations of degrees at most $J$.

On each irreducible component $V$ of this intersection choose the least
$r\ge1$ with $\partial_{Y_4}^r Q$ generically nonzero on $V$, if one
exists. Put $H=\partial_{Y_4}^{r-1}Q$. It vanishes on $V$. For each
listed solution over $V$ this implies the **identity** $H=0$ upon jet
substitution, since its coefficients and those of the solution before
specialization lie over $F$ and $\xi$ is transcendental. Thus (1)
applies on the open set $\partial_{Y_4}^r Q\ne0$. By (3) and the
component degree sum this accounts for at most $J^2 C_{4,3}P_3$
lifted points.

The complementary section $\partial_{Y_4}^r Q=0$ has dimension at
most two and sum of degrees at most $J\deg V$. At points where a
higher derivative is first nonzero, the derivative immediately before
it again supplies an identity with nonvanishing separant. Use the
ordinary chart of weight bound $F_4$ here. Summed over components and
at most $v$ indices, the cost is at most $vJ^3 F_4^2 P_2$ lifted
points. Each requested solution in these two cases has $M_4$ distinct
lifts, since the derivative values depend only on the initial jet.

Finally, if no positive derivative is nonzero, including on a component
where $r$ does not exist, the leading coefficient of $Q$ in $Y_4$
vanishes on the solution. For positive degree in $Y_4$ use the last
derivative and invert its factorial. For degree zero use $Q=0$ itself.
Multiply this leading coefficient by $G_{\rm low}$ to include the
initially deferred members. This nonzero equation through order three
has total jet degree at most $v$ and derivative weight at most $W$,
since $G_{\rm low}Q$ divides an original equation. Apply (4) once to
this entire part of the list. This proves (5).

## Interpolation and numerical consequences

Set $n=2^{30}$, $u=10$, $k=n/\mathrm{den}$, and take the profiles in
[the verifier](../../../scripts/probes/fourth_order_lists/extended_chart.py).
For each $d$, include all monomials of total jet degree $t\le v$ and
derivative weight $\le W$ with $X$ exponent $0\le x<mA-(k-1)t$.
All these widths are positive. Let $B_d(t,l)$ count nonnegative tuples
$(b_1,\dots,b_d)$ with $\sum b_i\le t$ and $\sum i b_i<l$.

For clarity, the [origin block argument](third-order-list-bounds.md#the-origin-rank)
at both orders is as follows. Translate the site and the received symbol
to zero, which preserves the support space by its downward closure.
Use the substitution
$$
 X=T,\qquad
 Y_0=T E+\sum_{i=1}^d(-1)^{i+1}T^iY_i
$$
and impose vanishing of every coefficient of contact $\tau+d\epsilon<m$,
where $\tau,\epsilon$ are the output powers of $T,E$. On any agreeing
polynomial $E$ can be specialized to a series of order at least $d$ by
Taylor expansion from the moving point back to the site. These equations
therefore imply multiplicity at least $m$ at each agreeing site.
The substituted polynomial in $X$ has degree below $mA$ by the support
restriction, hence vanishes identically at $A$ agreements.

Group input monomials by $t$ and $y=\sum i b_i-x$. Every output in
the corresponding block has $\epsilon+\sum c_i=t$ with $c_i$ the
output powers of $Y_i$, and
$$
 \tau+d\epsilon=t-y+\sum_{i=2}^d(i-1)c_i+d\epsilon .
$$
The tuple $(c_2,\dots,c_d,\epsilon)$ determines the whole row, and
$(b_1,\dots,b_d)$ determines the column. Thus for each $t$ the rank
is at most the sum over $t-m<y\le W$ of
$$
 \min\{B_d(t,W+1)-B_d(t,y),\
       B_d(t,m+y-t)-B_d(t,y-t)\}.
$$
Let $r$ be this sum over all $t$. The dimension of the simultaneous
interpolation kernel over $F$ is at least
$$
              \sum_{t=0}^v B_d(t,W+1)(mA-(k-1)t)-nr.                   \tag{6}
$$
The verifier checks the positive surplus (6) and compares (4) or (5)
to $\lfloor p_{\min}/2^{128}\rfloor$ by rational arithmetic. In all
sixteen profiles, replacing $C_{d,3}$ by $F_d^3$ would exceed that
budget. For any prime $p\ge p_{\min}$ and any positive width, packing
each row as the coefficients of a polynomial in an indeterminate
over $\mathbf F_p$ embeds it in the corresponding rational function
field and preserves distinctness and agreements.

At order three the following error counts give lists of size at most
$\lfloor p/2^{128}\rfloor$ on every injective domain. The first prime
threshold is the [BLS12-381 scalar prime](third-order-list-bounds.md#profiles).

| Rate | $p\ge P_{\rm BLS}$ | Gain over [weighted](weighted-separant-lists.md) | $p\ge 2^{255}$ | Gain over weighted |
|---|---:|---:|---:|---:|
| 1/2 | 346,892,632 | 154,057 | 346,915,213 | 153,221 |
| 1/4 | 593,553,751 | 178,634 | 593,577,179 | 174,079 |
| 1/8 | 756,002,216 | 144,537 | 756,020,103 | 140,377 |
| 1/16 | 862,027,057 | 103,537 | 862,041,138 | 101,554 |

At order four let $\mathcal Q$ be a basis of the simultaneous
interpolation kernel. At the following error counts the same budget
holds **outside the solutions of the order-four part of its gcd**.

| Rate | $p\ge P_{\rm BLS}$ | $p\ge 2^{255}$ |
|---|---:|---:|
| 1/2 | 349,530,488 | 349,584,908 |
| 1/4 | 597,940,189 | 598,002,103 |
| 1/8 | 760,865,900 | 760,922,405 |
| 1/16 | 866,505,802 | 866,547,942 |

Here (6) exceeds $mA$ in every case. This forces at least two equations
linearly independent over $F(X)$, since on a single $F(X)$-line one
nonzero coefficient coordinate is injective and its polynomial values
have degree below $mA$. Independence alone permits a common factor,
for example $Y_4$ and $Y_0 Y_4$. Controlling solutions of such factors
in the actual kernels remains necessary for an unconditional order-four
bound at these radii.
