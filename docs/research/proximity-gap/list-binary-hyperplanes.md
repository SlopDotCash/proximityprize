# Changing characteristic without changing the hits

## A test for a proposed proof of the list bound

At eighth rate write $h=2^{22}$, $r=2h$, $s=4r$, $N=8r$.
The message degree is below $16r$ and the target is $17r$ hits.
The [locator rank bounds](list-locator-rank.md) use the field
only through elementary polynomial algebra. Is that enough?

Here is a sharp test. We can prescribe a family of **more than
$2^{128}$** sets of the required size, with only one active
polynomial parameter, on an additive grid in characteristic two.
The question is how much of that construction survives an arbitrary
relabeling of the sites over a prize field. We allow the word and
all the polynomials to change.

* A binary labeling compatible with successive quadratic maps,
  including the ordinary exponent labeling on a dyadic subgroup,
  is impossible over an odd field.
* Under any injective labeling over an odd field, each of three
  blocks has only one active parameter, and the maximum degree
  of the corresponding template is at least $\lceil 7r/3\rceil$.
* Using all three blocks together forces a congruence for
  corrected vanishing polynomials in at least one block. For a
  prize prime the correction degree $b$ must satisfy
  $4701\le b<r/3$. The corrections split one fixed polynomial,
  and more than 6400 of its linear factors, counted with
  multiplicity, must vary across directions in a way which
  cannot be described by signed binary characters.

The last statement uses a multiplicity argument in the style of
Stepanov. It is a restriction on the construction. We do not know
if the remaining corrections exist. A counterexample on a binary
additive grid does not itself violate any prize bound.

## 1. A family which really works in characteristic two

Use an extension of $\mathbb F_2$ large enough for disjoint
affine binary spaces $V_1,V_2,V_3,V_4$ of dimensions $27,26,26,26$,
and a further disjoint $r$-set $Z$. These occupy $41r$ sites.
Pad arbitrarily to $2^{30}$ distinct sites. Mark the sets
$$
 T=Z\cup A_1\cup A_2\cup A_3\cup A_4
$$
where $A_1$ is any 25-flat in $V_1$ through a fixed origin, and
$A_2,A_3,A_4$ range independently over all affine hyperplanes
in their respective blocks. The count is
$$
 \frac{(4s-1)(4s-2)}6\big(2(2s-1)\big)^3>2^{128}.
$$
The first factor counts ordered independent pairs of binary
functionals modulo the six ordered bases of their span.

Write $Q_S=\prod_{z\in S}(X-z)$. Vanishers of affine binary
spaces are linearized polynomials plus constants. For a linear
space, adjoining a basis vector $v$ replaces its vanisher $P$
by $P(X)(P(X)+P(v))$. Translating the final space changes only
the constant term. Thus $Q_{A_i}$ is monic of degree $s$ with
all lower terms of degree at most $s/2$. Take
$$
 w=Q_ZX^{4s},\qquad
 f_T=Q_Z\left(X^{4s}-\prod_{i=1}^4 Q_{A_i}\right).
$$
The degree is at most $15r$ and the hit set is exactly $T$.
In particular the messages are distinct.

**Only one active parameter.** Restrict $A_1$ to those choices
in some fixed linear 26-space through the origin. In each block
the complementary locators span the monomials with exponents
$E=\{0,1,2,4,\ldots,s\}$. Indeed on a 26-space they represent,
after individual scalings, the affine indicator functions of
the selected hyperplanes, interpreted in characteristic two.
Evaluation at the origin and a binary basis shows the constant
and 26 coordinate functions are independent over the entire
field. Even for hyperplanes through the origin, summing the
three indicators $1+a,1+b,1+a+b$ gives 1 for independent
functionals $a,b$. The degree and linearization bound gives
the reverse inclusion.

Thus the locators for the restricted grid span the monomials
with exponents in $4E=E+E+E+E$. After constant basis changes,
the positive relation degrees are the gaps in that sorted set,
by successively eliminating adjacent monomials. The only gap
greater than $r$ is from $7s/2$ to $4s$. Indeed $2E$ has gaps
at most $r$ through $3s/2$, by considering $0,s/2,s$ plus $E$
below that endpoint. Translating by $0,s,2s$ covers the required
range of $4E$, and any sum smaller than $4s$ is at most $7s/2$.

By the [relation theorem](list-relation-degrees.md), the rational
span of the common row of ones and all possible lists of messages
has dimension two on this restricted family. Two choices of the
26-space share at least one choice of $A_1$, hence share several
rows with distinct messages as the other choices vary. For any
filling the affine dependence on the displayed filling over
$K(X)$ is therefore the same on every such family. They cover
all choices, so the global dimension is exactly two.

## 2. A sign test that survives arbitrary relabeling

From now on let the sites be arbitrary distinct elements of an
odd field. Hold all choices but one of $A_2,A_3,A_4$ fixed.
Subtract a reference message and divide by the vanisher of the
$13r$ fixed hits. The remaining problem lives on $N=8r$ sites
labeled by $x\in\mathbb F_2^{26}$. There must be one word and
distinct polynomials of degree below $3r$, one agreeing on each
binary affine hyperplane. We allow extra agreements.

**Cubic test.** More generally let $N=2^j=8r$, $j\ge3$. For
hyperplanes through the binary origin denote the messages by
$f_a$ for nonzero binary functionals $a$. For $a\ne b$ put
$$
 R_{ab}=\frac{f_a-f_{a+b}}{f_b-f_{a+b}}.
$$
Both differences vanish on the $2r$ sites with $a=b=0$. Write
$D$ for the maximum message degree. If $3D<7r$, then on each
independent triple of normals one must have
$$
 R_{ab}R_{bc}R_{ca}=1. \tag{1}
$$
Indeed in the cross-multiplied difference the three common
vanishers supply a product of degree $6r$ dividing both terms,
even where their roots overlap. On the $r$ sites with
$a=b=c=1$, the three pair-sum messages all agree with the
word, so the cross-multiplied difference vanishes there too.
Those sites avoid all three divisors. The total degree is at
most $3D$, proving (1) without division at any site.

Now set $c=a+b$. Triangulate the three edges through a fourth
normal outside their span. Multiplying the three independent
identities and using $R_{ab}R_{ba}=1$ gives (1) again. Direct
substitution for the dependent triple gives $-1$ instead.
Thus $3D\ge7r$.

**Quadratic descent.** Suppose the labeling can be paired along
a binary coordinate into fibres of a monic quadratic polynomial,
and the image has this property recursively down to eight sites.
For example, on $\mu_{2^j}$ in binary exponent order pair
opposite sites and square, dropping the most significant bit.
An affine change of binary coordinates is immaterial.

In this setting even if all messages are allowed to coincide,
the word must be one polynomial of degree below $3r$.
For eight sites consider degree at most two. If two hyperplanes
have the same message, their union covers at least six sites.
For either of the at most two remaining sites there is a
hyperplane containing it and avoiding the other remaining site,
if present. Its other three sites already agree with that
message, so its quadratic is the same. If all hyperplanes have
distinct messages the cubic test is a contradiction.

For the induction step write $Y=Q(X)$ for the quadratic. Every
polynomial of degree below $3r$ is uniquely $A(Y)+XB(Y)$ with
both degrees below $3r/2$, by the distinct leading degrees.
Interpolate the word on each two-point fibre in the basis $1,X$.
This gives two words on the image, each admitting the corresponding
message on every hyperplane of the smaller binary space since
the full preimage of such a hyperplane is again a hyperplane.
By induction they are global polynomials of the required degrees.
Substitution recovers one global polynomial. Each hyperplane
then determines that same message.

## 3. Why the rational rank is forced to drop

Use the [physical test](list-relation-degrees.md) at $t=4r$,
$k=3r$. Write $W$ for the rational row span of the constant row
and all the possible message lists on one block. Its dimension
is one plus the number of active parameters. Think of its columns
as projective points over $K(X)$, all distinct when a separating
filling exists.

Fix a binary point $x$ and take the hyperplanes avoiding it,
indexed by nonzero functionals $a$ with $a(y-x)=1$. Three
indexed by $a,b,a+b$ have empty triple intersection, pairwise
intersections of size $2r$ and union size $6r$. On that triple
the sum of relation degrees is only $2r$. At most one exceeds
$r$. The restriction of $W$ therefore has rank at most two.
This uses the **avoiding** orientation. For three hyperplanes
through the point the union has size $7r$ instead.

Every binary line in this system is consequently collinear.
A noncollinear triple of columns would have binary independent
indices. Its seven binary sums would represent the Fano plane.
For clarity, choose basis points $e_1,e_2,e_3$ and normalize
two pair sums to $e_1+e_2,e_1+e_3$. The lines through these two
points and their respective opposite vertices put the triple sum
at $e_1+e_2+e_3$. Its line through $e_1$ forces the remaining
pair sum to be $e_2+e_3$. Collinearity of the three pair sums
requires $2=0$. Therefore the entire avoiding family lies on
a single line. Any two avoiding families have at least two
members in common and the lines agree.

It follows that $W$ has dimension two, with basis $1,D$ where
the template $D=(D_H)_H$ separates all pairs. By Section 2,
$\max_H\deg D_H\ge\lceil7r/3\rceil$. In this assertion we can
take the template from the relation theorem, normalized to have
one entry zero. If its active degree is $\mu$, then the template
degree is exactly $4r-\mu$. Otherwise the identity
$\sum S_{ji}P_i D_i=N_U$ for its active row would have left
side of degree below that of the union vanisher $N_U$.

## 4. Independent choices force corrected vanishing polynomials

Fix $Z,A_1$, subtract one reference message and divide by the
fixed vanisher. Call the resulting polynomials $f_{ABC}$ for
choices in the three remaining blocks. They have degree below
$11r$. For fixed $B,C$, the [parametrization](list-relation-degrees.md)
on the first varying block yields
$$
 f_{ABC}-f_{A'BC}
   =Q_B Q_C h_{BC}(D_A-D_{A'}),\qquad \deg h_{BC}<2r/3 .
$$
Here $h_{BC}$ is a nonzero polynomial. Indeed subtract the
reference in that slice and divide by $Q_BQ_C$, then use the
single template and Section 3. Its multiplier degree is at most
$3r-1-\max\deg D_A$.

Fix $C$. The vector $(Q_B h_{BC})_B$ lies in the two-dimensional
rational space $W$ for the second block. This follows by taking
the difference of two slices in $A$, since as a function of $B$
each slice is in $W$.

There is at most **one rational direction** of vectors of the
form $(Q_B h_B)_B$ in that space with $\deg h_B<r$. Otherwise
the two corresponding rows $h,h'$ span the space obtained by
dividing the $B$-th coordinate of $W$ by $Q_B$. This space
contains the complementary locator row $P_B=N_{\rm block}/Q_B$.
For two nonparallel choices $B,B'$ and any site missed by both,
the two entries of $P$ are zero while some other entry is nonzero.
The three-row matrix $h,h',P$ has rank at most two at that site
since all its three-row minors vanish identically. Hence the
two-column minor of $h,h'$ at $B,B'$ vanishes. Its degree is
below $2r$ and there are $2r$ such sites. The minor is identically
zero. For the applications here every entry of the two vectors
is nonzero, so proportionality propagates through a third
nonparallel choice to cover parallel pairs as well. More generally
a nonzero vector $Q_B h_B$ of $W$ has at most one zero entry by
pair separation, so the same propagation works outside zero
columns of the two-row matrix.

Consequently the matrix $h_{BC}$ has rank one over $K(X)$.
Factor it as $g u_B v_C$ with $g$ polynomial and both vectors
primitive polynomial vectors, by dividing one column by its gcd
and then clearing the common content of the row of multipliers.
The sum of their maximum degrees is below $2r/3$. Choose the
one of smaller degree, denoting its entries by $u_H$ and its
maximum degree by $b$. Thus
$$
 b<r/3,\qquad G_H=Q_Hu_H,\qquad (G_H)_H\in W .
$$
For the other choice of block the same membership follows by
interchanging $B,C$ in the slice argument.

Homogenize $G_H$ to degree $4r+b$. The differences $G_H-G_K$
are one rational multiple of the template differences. In
particular their homogeneous gcd $M$ has degree at least
$r+b+1$. To see this, divide the family of differences by one
chosen nonzero difference, then use the equality of all the
resulting ratios with the corresponding template ratios. Clearing
denominators and removing the common polynomial factor gives the
same primitive vector up to a scalar for both lists. Its degree
is at most $3r-1$. Homogenizing to $4r+b$ puts the remaining
degree, including possible vanishing at infinity, into $M$.

For each hyperplane write $\bar H$ for its complement, and $N_0$
for the homogeneous vanisher of this block. Then
$$
 u_H u_{\bar H}=J \tag{2}
$$
is independent of $H$. Indeed $G_HG_{\bar H}-G_KG_{\bar K}$ is
divisible by both $N_0$ and $M$. At a physical root of $M$ at
least one $G_H$ vanishes, hence they all do. Expanding the product
difference as a sum of two terms with factors $G_H-G_K$ and
$G_{\bar H}-G_{\bar K}$ gains an extra order at that root. Thus
the product difference is divisible by $N_0 M$. After dividing
by $N_0$ the degree is $2b<\deg M$, proving (2).

### Common roots have to be charged

The $u_H$ are primitive but the $G_H$ can have common zeros.
Put $C_0=\gcd_H G_H$. A common zero can only be physical and
has multiplicity one in $C_0$, since some $u_H$ is a unit there.
It is a root of $J$ by (2), since $N_0$ is squarefree. Thus
$C_0\mid J$ and $C_0\mid M$. Put $M_0=M/C_0$. We have
$$
 \deg M_0>r-b,\qquad
 G_H/C_0\equiv G_K/C_0\pmod{M_0}
$$
with all residues units. The last fact follows from primitivity
of the divided list. This correction allows the original word to
have arbitrary unmarked agreements.

## 5. Recovering individual powers from the hyperplanes

Work over the algebraic closure and choose coordinates on the
projective line putting infinity outside all the finite divisors
in the argument. Use $T$ for the new variable, $z_x$ for the
physical point indexed by $x$ and $w_1,\ldots,w_{2b}$ for the
roots of $J$ with multiplicities. Scalar factors from changing
coordinates will be retained as nonzero constants.

Write $\chi_a(x)=(-1)^{a(x)}$ for each nonzero binary functional
$a$. Orient the hyperplanes by $a=0$. By (2) each occurrence of
$w_j$ is used on one of the two sides. Write $\epsilon_{aj}=1$
if used on the zero side and $-1$ otherwise. Number the copies of
each root consistently, allowing any assignment for each normal.
Then $\sum_j\epsilon_{aj}=0$ for every $a$. Complementary division
gives
$$
 \prod_x(T-z_x)^{\chi_a(x)}
 \prod_j(T-w_j)^{\epsilon_{aj}}\equiv c_a\pmod{M_0} . \tag{3}
$$
All $c_a$ are nonzero constants. The products are interpreted as
rational functions **after cancelling common factors**, since the
left side represents a ratio of the two divided forms.

Call a column structured if
$\epsilon_{aj}=\pm\chi_a(v_j)$ for all $a\ne0$ for some $v_j$.
Let $k$ be the number of other columns, counting occurrences.
Define the half integers
$$
 t_{xj}=\tfrac12\sum_{a\ne0}\chi_a(x)\epsilon_{aj}.
$$
Character orthogonality gives
$\sum_x t_{xj}^2=N(N-1)/4$. A structured column is constant in
$x$ away from $v_j$. If $w_j$ is a root of $M_0$, the sum of
all sign columns at that root cancels the physical exponent
there, or equals zero if the site is not physical. This follows
from the unit property in (3).

Exclude the indices $v_j$ for structured columns and physical
indices whose coordinate occurs among the unstructured roots.
This already removes every physical root of $M_0$. Indeed at
such a root the product $N_0J/C_0^2$ is a unit, so
it is a root of $J$ of multiplicity exactly one. Its unique
column is $-\chi_a(x)$ and has already excluded that index.
The pool size is at least $N-2b-k$, using a conservative bound.
For unstructured roots on $M_0$, the total exponent difference
in the next display is zero by the cancellation just noted.
Omit all such columns from that display and subsequent estimates.

For two remaining indices $x,y$, raise (3) to the integer powers
$(\chi_a(x)-\chi_a(y))/2$ and multiply over all nonzero $a$.
By orthogonality,
$$
 \left(\frac{T-z_x}{T-z_y}\right)^s
 \prod_{j}\left(T-w_j\right)^{t_{xj}-t_{yj}}
 \equiv c_{xy}\pmod{M_0}. \tag{4}
$$
The product now runs only over the retained unstructured
occurrences. Exponent differences are integers. The sum
$\sum_j t_{xj}$ over these occurrences is independent of the
chosen $x$ by the zero row sums before omissions.

**Repeated roots.** Put $A$ equal to the squarefree vanisher
of the retained auxiliary roots, of degree at most $k$. Taking
logarithmic derivatives of (4) modulo
$M_0/\operatorname{rad} M_0$ shows that all
$$
 (T-z_x)^{-1}-(T-z_y)^{-1}
$$
are in the span of at most $k$ simple fractions with poles among
the roots of $A$. Here $s$ is invertible. Fix $y$ and choose
$k+1$ other indices. On clearing the $k+2$ denominators any
combination of these differences has numerator degree at most
$k$. Their residues are independent if the modulus degree is at
least $k+1$, by root counting followed by evaluation at the
individual poles. In the numerical regimes below the pool has
more than $k+1$ indices. Consequently
$$
 \deg\operatorname{rad} M_0>r-b-k . \tag{5}
$$

## 6. Many common powers cannot agree too often

Assume $p>2^{254}$. We exclude both parameter ranges in the table.
The last three columns specify the number $l+1$ of sampled sites,
the required multiplicity $D$ and the coefficient dimension $w$.

| $b$ at most | $k$ at most | $l+1$ | $D$ | $w$ |
|---:|---:|---:|---:|---:|
| 4700 | 9400 | 48 | 36 | 493606 |
| 2796202 | 6400 | 57 | 43 | 412930 |

Select $l+1$ indices $i$ from the pool with the lowest squared
row norms $\sum_j t_{ij}^2$. For each retained column subtract its
minimum over the sample to get nonnegative integers $e_{ij}$.
Their row sums have one common value $E$. Let $P$ denote the
pool size. We have
$$
 E\le \frac{k}{2}\sqrt{\frac{lN(N-1)}{P}}. \tag{6}
$$
Indeed for $l+1$ numbers with mean $\bar t$,
$(\bar t-\min t)^2\le l\sum(t-\bar t)^2/(l+1)$ by Cauchy
on the other $l$ entries. Sum the mean-minus-minimum bounds
using Cauchy over columns. The total sample squared norm is
at most $(l+1)kN(N-1)/(4P)$ by the choice of the sample and
orthogonality. This proves (6).

After choosing nonzero constants $\lambda_i$ relative to one
reference index using (4), the polynomials
$$
 f_i=\lambda_i(T-z_i)^s\prod_j(T-w_j)^{e_{ij}}
$$
coincide modulo $M_0$ and are units there. Their degree is $s+E$.
The root $z_i$ belongs to none of the other polynomials.

**Multiplicity.** Take $P_i=(T-z_i)^{D-1}B_i$ with
$\deg B_i<w$. Choose the coefficients to enforce the identities
$$
 \sum_i \frac{(P_if_i)^{(a)}}{f_i}=0
       \qquad (0\le a<D).
$$
Multiplication by $A^a$ clears every pole. At $z_i$ the factor
in $P_i$ already covers the loss from differentiation. At each
other root the loss in order is at most $a$. Degree at infinity
therefore bounds the number of scalar linear conditions by
$D(w+D-1)+k\binom D2$, strictly below $(l+1)w$. Take a nonzero
solution. The polynomial $G=\sum_i P_i f_i$ then vanishes to
order at least $D$ at every root of $M_0$, because each derivative
sum can be evaluated there with the same nonzero denominator.
All orders are below $p$. By (5), (6) and the numerical comparisons
below,
$$
 \deg G\le w+D-2+s+E<D(r-b-k).
$$
Hence $G$ must vanish identically.

**Independence.** Take a minimal constant dependence among the
nonzero summands, with $j+1$ terms. Omit one term indexed by
$q$ and take the Wronskian of the remaining $j\le l$ terms.
It is nonzero. Indeed every polynomial degree is below $p$.
Constant elimination to distinct degrees gives a nonzero leading
Wronskian coefficient by the Vandermonde formula for falling
factorials. Replacing a column using the dependence shows that
this Wronskian vanishes at $z_q$ to order at least $s-j+1$.

Divide each column by its $f_i$. Multiply derivative row $a$ by
$(A\prod_{i\ne q}(T-z_i))^a$, where the product is over the
retained $j$ indices. This clears all poles and preserves the
order at $z_q$. The resulting nonzero polynomial determinant
has degree at most
$$
 j(w+D-2)+(k+j)\binom j2
 \le l(w+D-2)+(k+l)\binom l2<s-l+1.
$$
This contradicts the vanishing order. Both ranges in the table
are excluded. In the first range $k\le 2b\le9400$ is automatic.
The second covers every $b<r/3$ with at most 6400 unstructured
columns.

## 7. What was checked

The [integer replay](../../../scripts/probes/probe_list_binary_hyperplanes.py)
checks the construction count, the fourfold exponent set, a
selection of odd grids by direct interpolation, and all strict
comparisons in Section 6. In the two rows the numbers of unknowns
minus the upper bounds on constraints are just 12 and 14.
The upper bounds for $E$ obtained by rounding up are 263996135
and 204904172. The margins in the Wronskian comparison are
141099 and 485761 respectively.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/ListBinaryHyperplanes.lean)
proves interpolation with the three edge factors, the cubic
degree bound and the sign contradiction in Section 2. Passing
from the binary labels to those factors, the construction,
descent, rational rank, correction extraction, Fourier argument
and Wronskian proof are written mathematics.

This isolates a feature invisible to a count of polynomial
parameters. The binary construction really has rank two, and
a separating odd-characteristic block would also have rank
two. The difference lies in how many independent choices of a
factorization can preserve one congruence. A full proof still
needs to address the remaining corrections and families that
have no such Cartesian product at all.
