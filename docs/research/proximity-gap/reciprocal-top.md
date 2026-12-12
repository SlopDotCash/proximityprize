# Reciprocal series and top Taylor columns

For any jet order, a truncated reciprocal series describes exactly
which top-weight columns can cancel modulo lower weights when the
total degree cap is inactive. It also explains a symmetry between
the band width and the projection cutoff. Keeping the actual total
degree gives a second, smaller calculation.

The applications below sharpen [local contact](top-jet-contact.md)
at orders four and five. In particular three explicit combinations
of coefficients rule out the lowest-cost cancellation when they are
nonzero. These are written local results with exact arithmetic checks.
A global list bound would require further interpolation and population
estimates.

## The top relation space

Let $s\ge1$ and $W,t,c,\ell,b\ge0$ be integers. For a positive-slot
exponent $\alpha\in\mathbb N^s$ put
$$
 |\alpha|=\sum_i\alpha_i,\qquad w(\alpha)=\sum_i i\alpha_i,
 \qquad x_j(\alpha)=\sum_{i\ge j}\alpha_i .
$$
Allow columns with $|\alpha|\le t$, $\alpha_s\le c$ and
$W-\ell\le w(\alpha)\le W$. Use every row $\beta\in\mathbb N^s$
of weight below $W-b$, with entries
$$
 C_\alpha(\beta)=\prod_{j=1}^s\binom{x_j(\alpha)}{\beta_j}.
$$
The **top relation space** consists of the weight-$W$ parts of
vectors in the kernel of this matrix. Identify column coefficients
with coefficients of monomials $z^\alpha$. In particular a linear
combination of top columns lies in the span of the lower columns
precisely when its coefficient vector belongs to this space.
We may truncate $\ell,b$ at $W$ for the matrix calculation.

Over any field put $z_0=v_0=1$ and define
$$
 Z(u)=\sum_{i=0}^s z_i u^i,\qquad
 \sum_{i=0}^s v_i u^i=Z(u)^{-1}\pmod{u^{s+1}} .
$$
Thus $v_1=-z_1$, $v_2=z_1^2-z_2$, and
$v_i=-\sum_{j=1}^i z_j v_{i-j}$. Each $v_i$ has weight $i$.

**Theorem.** If $t\ge W$, the top relation space equals
$$
 K_{\ell,b}=\operatorname{span}\left\{
 z^\alpha v^\delta:
 |\alpha|\le\ell,\quad |\delta|\le b,\quad
 w(\alpha)+w(\delta)=W,\quad \alpha_s+\delta_s\le c
 \right\}.                                                     \tag{1}
$$
For any selected subset of top columns, the number of independent
relations modulo lower columns is the dimension of the intersection
with their coordinate span. For length at least $r$ that span is
obtained by restricting to $\mathfrak m^r$, where
$\mathfrak m=(z_1,\ldots,z_s)$. For length exactly $r$ restrict
to ordinary homogeneous degree $r$.

### Constructing a relation

Write $z_i=X_1\cdots X_i$. This is an injective monomial substitution,
and expansion at $X_j=1$ gives the displayed binomial matrix in
the variables $X_j-1$ of weights $j$. There are two weights in play.
The original weight of $z^\alpha$ is $w(\alpha)$, whereas the
minimum weight of its expansion at the ones is zero.

Put $H_i=z_i-z_{i-1}$. Its minimum expansion weight is $i$, since
$H_i=z_{i-1}(X_i-1)$. Modulo $u^{s+1}$,
$$
 Z(u)^{-1}=(1-u)\left(1+\sum_{i=1}^s H_i u^i\right)^{-1}.
$$
Consequently $v_i$ has minimum expansion weight at least $i-1$.
For a generator in (1), take $H^\alpha v^\delta$. Its original
weights lie between $W-|\alpha|$ and $W$ and its top part is
$z^\alpha v^\delta$. Its expansion has minimum weight at least
$W-|\delta|\ge W-b$. Only $H_s$ and $v_s$ can use $z_s$, each
at most linearly, and total length never exceeds $W$. This gives
the required relation.

### Recovering every relation

Use the [integer pivot construction](all-order-taylor.md#4-building-a-pivot-for-every-compressed-point)
for the band $[\max(0,W-\ell),W]$ with caps $t,c$.
For $s\ge2$ a pivot is a product of free factors $H_i$ and determinants
$$
 F_\lambda=\det(z_{\lambda_a-a+j})_{1\le a,j\le N+1},
 \qquad \lambda=(h,i_1,\ldots,i_N),\quad h+N\le s,
$$
with negative indices interpreted as zero. Its leading expansion
index $e$ counts the free indices and all parts after the first in
each determinant. Different pivots have distinct unit leading terms
in increasing order of $(w(e),e_s,\ldots,e_1)$. Thus the kernel
has basis the pivots with $w(e)\ge W-b$. There are at most $\ell$
free factors per pivot. A pivot reaching weight $W$ uses first
parts summing to $W-w(e)\le b$.

To convert a determinant, form the unit upper triangular Toeplitz
matrix $T=(z_{j-i})$ with indices $1-h,\ldots,N+1$. Its inverse
has entries $v_{j-i}$ with the same zero convention. Put
$I=\{a-\lambda_a:1\le a\le N+1\}$ in increasing order and
$J=\{1,\ldots,N+1\}$. Then
$$
 F_\lambda=\det T_{I,J}=(-1)^{|\lambda|}
                \det (T^{-1})_{J^c,I^c}.                       \tag{2}
$$
Indeed moving $I,J$ first in their respective orders contributes
sign $(-1)^{\sum I+\sum J}=(-1)^{|\lambda|}$. For an invertible
upper-left block, eliminating the lower-left block shows the lower-right
inverse block is the inverse of the Schur complement. Taking determinants
and using $\det T=1$ gives (2). The identity holds generally by
applying this calculation to a generic matrix and clearing denominators
before specializing to $T$.

The complementary determinant has size $h$. Its terms use at most
$h$ positive reciprocal indices, each at most $h+N\le s$. Index $s$
can occur only at the extreme corner and only when $h+N=s$.
The pivot construction budgets at most $c$ such determinants and
free copies of $H_s$ combined. Taking the top original weight
replaces every free $H_i$ by $z_i$. All the remaining terms after
(2) satisfy (1), proving the reverse inclusion.

At $s=1$ the only possible top monomial is $z_1^W$, requiring
$c\ge W$. The interval pivots
$X_1^{\max(0,W-\ell)}(X_1-1)^j$ show it occurs in a relation
exactly when $\ell+b\ge W$, also the criterion in (1) since
$v_1=-z_1$. This includes $W=0$.

### Symmetry and an elementary test

The substitution $z_i\mapsto v_i$ is an involution since taking
the reciprocal twice recovers the series. It preserves weight and
$\mathfrak m^r$ and cannot increase the last degree. It therefore
exchanges $K_{\ell,b}$ and $K_{b,\ell}$ and preserves the dimensions
for **length at least** $r$. A single exact length need not be
preserved by this substitution.

A nonzero relation requires $W\le s(\ell+b)$ and
$W\le(s-1)(\ell+b)+c$ by (1). Since $\deg v_i\le i$, its ordinary
degree is at most $\ell+(s-1)b+\min(b,c)$. Applying reciprocity
as well gives independence for all top lengths at least $r$ if
$$
 r>\min\{\ell+(s-1)b+\min(b,c),\ b+(s-1)\ell+\min(\ell,c)\}.
$$

## Retaining the actual total degree

For any $t$, let $E$ and $E^-$ denote the compressed sets of
[the weighted evaluation theorem](all-order-taylor.md#1-the-weighted-evaluation-theorem)
for the full band and for the same band with upper endpoint $W-1$,
respectively. The lower endpoint and both caps stay fixed.
Use the empty compressed set for an empty band. Fiber compression
preserves inclusion at each step, hence $E^-\subseteq E$.

Use the lower-band pivots at all old indices $E^-$ and full-band
pivots at the remaining indices. The distinct unit leading terms and
cardinality give a basis of the full band over every field. Within
each band just the indices of weight at least $W-b$ span the kernel,
by the same triangular argument. Projection of the full kernel onto
weight $W$ has kernel exactly the lower-band kernel. Thus the top
parts of the full-band pivots indexed by
$$
              e\in E\setminus E^-,\qquad w(e)\ge W-b             \tag{3}
$$
form a basis of the top relation space. This avoids imposing a
finite degree restriction on reciprocal products whose lifts might
have larger degree. The unrestricted space always bounds the
finite-degree one by inclusion.

## Exact tables

The rest of the numerical results use characteristic zero or prime
characteristic $p>10^{70}$, including the sponsor range. Take
$W=3s$, $c=2$, $t\ge W$. Let $R_{\ell,b}$ be the largest minimum
length of a nonzero top relation, using $-\infty$ for the zero space.
For $L=\ell+b$ the lists give $R_{L-b,b}$ in order
$b=0,\ldots,\lfloor L/2\rfloor$. Reflect about the midpoint for
the other entries.

| $L$ | $s=4$ | $s=5$ |
|---:|---|---|
| 4 | 4, 5, 6 | 4, 5, 6 |
| 5 | 5, 7, 9 | 5, 7, 9 |
| 6 | 6, 9, 12, 12 | 6, 9, 12, 14 |
| 7 | 7, 10, 12, 12 | 7, 11, 15, 15 |
| 8 | 8, 11, 12, 12, 12 | |

For $L<4$ the second weight inequality excludes every relation.
At $(s,\ell,b)=(4,2,2)$ there are 33 top columns and the top
relation space has dimension 12.

### Translation to local contact

Use [the forward substitution](top-jet-contact.md#statement) for
$G(X,Y_0,\ldots,Y_s)$ of maximum weight $W$ and last degree at most
$c$. Let $g$ be its order at the site $(a,y)$ and let $r$ be the
minimum length of any positive-slot monomial at weight $W$ in $G$.
For any one such monomial of length $r$ let $B(X,Y_0)$ be its
nonzero coefficient. Write
$$
 \nu_\lambda(B)=\min\{\lambda b+j:
 [T^bU^j]B(a+T,y+U)\ne0\}.
$$

For each term in this minimum, group the translated input by
$t=r+j$ and weight minus coefficient exponent $y'=W-b$.
Different groups have disjoint outputs by total degree and output
weight minus parameter degree. In translated coordinates put
$H_i=T^iY_i$, $V_i=\sum_{h=0}^i(-1)^h H_h$ and remove the common
factor $T^{-y'}$. Each $V_i$ substitutes to $(-1)^iT^{i+1}Z_i$.
Therefore the $V$ weights are at least $g+y'-t$ and the $H$
weights are at least $W-b$. Both have maximum at most $W$.
In particular $g+y'-t\le W$ since the group is nonzero. Set
$$
 \ell=W-\max(0,g+y'-t),\qquad g\le r+j+b-\ell .
$$

Dehomogenizing at $H_0=1$ and writing $X_i=V_i/V_{i-1}$ gives
$V_i=z_i$. The change $X_i-1=(-1)^i H_i/V_{i-1}$ preserves
minimum expansion weight, giving the binomial matrix above as in
[the two projections](all-order-taylor.md#5-from-a-single-band-to-the-full-local-rank).
The top coefficients in the two bases differ by the **same sign**
$(-1)^W$ since $H_i=(-1)^i(V_i-V_{i-1})$ for $i>0$ and $H_0=V_0$.
In particular the group gives a nonzero top relation supported in
lengths at least $r$. Consequently
$$
 g\le r-C_\lambda(r)+\nu_\lambda(B),\qquad
 C_\lambda(r)=\min_{R_{\ell,b}\ge r}\{\ell+(\lambda-1)b\}.
$$
Here $R$ uses the unrestricted space. For $\lambda\ge2$ the cost
is at least $L$, so larger unlisted totals cannot lower the minima
in the table.

| $r$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $C_2$ | 4 | 4 | 4 | 5 | 5 | 5 | 6 | 6 | 6 | 6 | 6 | 7 |
| $7C_{15/7}$ | 28 | 29 | 30 | 36 | 37 | 37 | 44 | 44 | 44 | 45 | 45 | 51 |
| $2C_{5/2}$ | 8 | 9 | 10 | 11 | 12 | 12 | 14 | 14 | 14 | 15 | 15 | 16 |

Use lengths through 12 at order four and all entries at order five.
At $A=474369421$ the [quarter-rate allowances](weighted-quarter.md#reduction-and-local-estimates)
can therefore use $r-37/7$ at lengths eight and nine and $r-44/7$
at lengths ten through twelve. In each case the rounded allowance
$\lceil (r-C_{15/7})A\rceil$ decreases by $67767060$ relative to
the corresponding earlier choice.

### A finite-degree improvement at length six

For $\ell=b=2$ the dimensions of relations supported in lengths at
least six are as follows, starting at $t=6$.

| Order | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 0 | 0 | 1 | 3 | 3 | 3 | | | |
| 5 | 0 | 0 | 0 | 0 | 0 | 2 | 4 | 4 | 4 | 4 |

Direct binomial elimination independently gives the transitions.

| $(s,t)$ | Lower rank | Combined rank | Selected top columns | Defect |
|---|---:|---:|---:|---:|
| $(4,8)$ | 44 | 60 | 16 | 0 |
| $(4,9)$ | 47 | 65 | 19 | 1 |
| $(5,10)$ | 116 | 170 | 54 | 0 |
| $(5,11)$ | 121 | 178 | 59 | 2 |

At $r=6$ the only possible $L=4$ obstruction has $b=\ell=2$.
It needs $t=6+j\ge9$ at order four or $t\ge11$ at order five.
Hence $g\le1+\nu_2(B)$ if $\nu_2(B)<7$ or $<9$ respectively,
because the minimizing term cannot realize that obstruction.
Otherwise the unconditional $g\le2+\nu_2(B)$ remains available.

## Coefficient directions

At order four write $B_{i_1\ldots i_r}$ for the coefficient of
$Y_{i_1}\cdots Y_{i_r}$ in $G$, a polynomial in $X,Y_0$.
For each displayed minimum length $r$, take the indicated combination
as $B$ and assume $B\ne0$.

| $r$ | Combination | Local bound |
|---:|---|---|
| 5 | $B_{12333}-2B_{22233}$ | $g\le\nu_2(B)$ |
| 6 | $B_{111144}-B_{222222}$ | $g\le1+\nu_2(B)$ |
| 9 | $5B_{111111123}+3B_{111111222}$ | $g\le3+\nu_2(B)$ |

Indeed take a translated term attaining $\nu_2(B)$. In its group
the indicated functional on the top part is nonzero by the common
sign calculation. For each split $\ell+b=C_2(r)$ the verifier
checks that this functional annihilates every top relation supported
in lengths at least $r$. Thus $\ell+b\ge C_2(r)+1$, which gives
the stated bounds. The combinations use only one length and weight
and preserve any common coefficient degree bound.

For example at length six the only exceptional split is $(2,2)$.
In coordinate order
$(111144,111234,111333,112224,112233,122223,222222)$
the projected length-six directions are spanned by
$$
 \begin{pmatrix}
 0&-2&2&4&-3&-2&0\\
 0&0&0&-10&10&5&0\\
 -1&0&4&0&0&-3&-1
 \end{pmatrix}.
$$
The first and last coordinates agree. The dimension is three,
so four independent annihilating tests are available.

## Verification

Run the [verifier](../../../scripts/probes/fourth_order_lists/reciprocal_top.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/reciprocal_top.py
~~~

The code uses [the all-order pivot construction](../../../scripts/probes/fourth_order_lists/all_order_rank.py)
and checks the signed complementary determinant identity on every
shape encountered. It compares the spans in (1) and (3) at $t=W$
and the length dimensions in both reciprocal orientations.
Elimination takes the least remaining monomial in length order,
so pivots of length at least $r$ span exactly the relations with
all shorter coefficients zero. The verifier also expands the
signed $V_i$ directly in the $H_i$ and checks that appending the
coefficient functional to the low projection leaves its rank unchanged.
Every elimination starts with integer entries or rows from a preceding
certified elimination. Every pivot numerator and denominator has
absolute value below $10^{70}$. By induction all divisions and all
pivot choices therefore remain valid after reduction in the stated
characteristic range. The general identities (1)–(3) require no
such restriction.
