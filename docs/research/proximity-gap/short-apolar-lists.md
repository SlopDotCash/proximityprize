# A stretched-exponential loss at two extra agreements for short apolar syndromes

**Written theorem.** Let $n$ tend to infinity through powers of two,
$k=n/a$ for $a\in\{2,4,8,16\}$, $N=n-k$, and let the evaluation sites
be any multiplicative coset of order $n$. Write
$P=\binom n{k+1}/n$. Work in characteristic zero or characteristic
$p>2^{n/4}$. For each fixed $d\ge2$, uniformly over all positive
interleaving widths and all centres whose individual rows have an
apolar annihilator of degree at most $d$,

$$
  L_{\mathrm{centre}}(k+2)
     \le 1+P\,2^{-\Omega_d(n^{1/9})}.                         \tag{1}
$$

Here $L_{\mathrm{centre}}(t)$ counts distinct codewords with at least
$t$ joint agreements. The annihilators can differ between rows. They
may have repeated roots, roots off the grid and roots at infinity.
They may split only over an extension of the alphabet.

For $d\le(\log_3 n)/18$, the uniform version of (1) has exponent
$\Omega(n^{1/18})$. In particular, at a budget

$$
       P\,2^{-n^{1/20}}\le B=\lfloor p/2^{128}\rfloor<P,
                                                               \tag{2}
$$

the first failing error count **among these centres** is exactly
$n-k-1$ at every positive width. Any earlier failure on a general
centre requires at least one row with shortest annihilator degree
greater than $(\log_3 n)/18$. In the fixed-$d$ version one can
replace $1/20$ by any fixed exponent smaller than $1/9$.

The [dyadic puncture bound](dyadic-punctures.md) applies to arbitrary
centres with a loss $2^{-\Omega((\log n)^{3/2})}$. The result here
extends the range of budgets only under the indicated restriction.
It addresses the question of [which agreement sets can coexist](grand-list-experiments.md)
in the short-generator case of the [apolar formulation](grand-challenge-theory.md).
In particular the [off-domain pole constructions](list-volume-obstruction.md#3-an-off-domain-pole-in-characteristic-zero-and-in-finite-fields)
give exponential lists even for short nonsplit descriptions. Such
descriptions cannot fill the larger budget window (2) at $k+2$.
This leaves unrestricted high-degree syndromes open, including
the unrestricted scalar-versus-interleaved question. No assertion at
the two named production primes follows from the asymptotic estimates.

The [height argument](short-apolar-height-transfer.md) strengthens the
exponent in (1) to $\Omega_d((n/\log n)^{2/9})$ for fixed $d$, with a
corresponding improvement for logarithmic degree bounds. Both results
retain the restriction on the centre. The [resampling proof](short-apolar-resampling.md)
extends the permitted annihilator degree up to $n^\beta$ for fixed
$0<\beta<2/9$.

## 1. A test for single-variable statistics on the grid

All estimates below are uniform in the parameters. Use an algebraic
closure $K$ of the working field. Let $m\ge2$ be an integer, let $g$
be the least power of two at least $32m$, and let $M/g$ be the least
power of two at least $4m^3$. Then $M\le512m^4$. Assume $M\mid n$.
Let $G=\mu_g$ and let $u$ be a primitive $M$th root. A block is

$$
                      \gamma G\ \cup\ \gamma u G
$$

inside one coset of $\mu_M$. We may delete at most $m$ sites per
block. In comparisons involving a pole or a zero of a multiplicative
function, remove the corresponding sites as part of these deletions.

A set of sites is **balanced dissociated** for a statistic if all
equal-size distinct subsets give different products in the
multiplicative case, or different sums in the additive case.
Cancellation reduces a forbidden equality to disjoint nonempty
subsets $T,U$ of equal size.

**Block lemma.** In characteristic zero, or $p>2^{C m^9}$ for an
absolute constant $C$, each of the following statistics has a balanced
dissociated set of $m$ sites in each block.

1. The product statistic $(x-a)/(x-b)$ for distinct projective points
   $a,b$, with a factor at infinity interpreted as 1. Exclude precisely
   the unordered pair $\{0,\infty\}$.
2. The sum statistic $1/(a-x)$ for any finite $a$ off the retained
   sites.
3. The sum statistic $\alpha x+\beta/x$, with
   $(\alpha,\beta)\ne(0,0)$.

The excluded pair gives the ordinary product or its inverse, which has
only $n$ possible values up to a fixed scale for any one subset size.
Changing $\gamma$ scales the parameters and the statistics, so we may
normalize it to 1. The proof needs transfer only for equations of
degree at most $m$ over $\mathbb Z[u]$, even when the ambient field and
the supplied parameters vary.

### 1.1 A two-variable transfer bound

Here and below a polynomial over $\mathbb Z[u]$ is represented by
using a complex primitive $M$th root $\zeta$ and reducing it to the
chosen $u$. This specialization exists because the cyclotomic
polynomial is $X^{M/2}+1$. We first give the required bound explicitly
up to an absolute constant.

Let $f_i(A,B)$ be any finite family of degree at most $m$, with
coefficients in $\mathbb Z[\zeta]$ of absolute value at most
$2^{C_0 m}$ in every complex embedding, for fixed $C_0$. Suppose a
subfamily with coefficients in $\mathbb Q(\mu_g)$ has no common
curve over $\mathbb C$. If the reductions have a common point off
$A=B$, so do the original equations over $\mathbb C$, provided
$p>2^{C m^9}$ for sufficiently large $C=C(C_0)$. Any such complex
point has field degree at most $2m^2$ over $\mathbb Q(\mu_g)$.

To check this, take a nonzero polynomial from the subfamily and a
linear combination of the others coprime to it. Such a combination
exists over the infinite base field by avoiding the finitely many
proper subspaces given by its irreducible factors. If a nonzero
constant is present, the following ideal membership argument is
immediate. Otherwise eliminate one variable from the two coprime
polynomials with any of $A,B,A-B$ as the retained coordinate $Z$.
The Sylvester determinant is a nonzero polynomial $R_Z$ of degree
at most $2m^2$ in $Z$. Its adjugate writes it in the ideal of the
two polynomials with summands of total degree at most $4m^2$.
Indeed the matrix size is at most $2m$, entries have degree at most
$m$, and the eliminated variable has exponent less than $2m$ in
the shifted rows. If both polynomials depend only on $Z$, use the
ordinary univariate Bézout identity for $R_Z=1$.
The $A,B$ eliminants imply finiteness of the common zero set and
algebraicity. A linear form $A+\lambda B$ with rational $\lambda$
separating the entire finite zero set of the chosen coprime pair has
the same elimination bound. We use the whole pair locus so that all
conjugates over the coefficient field of that pair remain on it. The
conjugates of any solution over $\mathbb Q(\mu_g)$ give distinct
roots, proving the field-degree assertion.

Suppose there is no common complex point off the diagonal. In the
finite-dimensional complex quotient by all the $f_i$, multiplication
by $A-B$ is nilpotent. Indeed, any eigenvalue of this multiplication
occurs on a common eigenvector for both commuting multiplications
by $A,B$, by restricting them to its eigenspace. Their eigenvalues
give a common point. Thus the only possible eigenvalue is zero.
The eliminant $R_{A-B}$ then gives $(A-B)^{2m^2}=0$ in the quotient,
since a polynomial with nonzero constant term evaluated on a
nilpotent is invertible. This also holds for the zero quotient.

There is a representation of this ideal membership with total degrees
of summands at most $10m^2$. In any representation, first reduce all
multipliers modulo $R_A(A),R_B(B)$ to degrees below $2m^2$ in each
variable. The difference is in $(R_A,R_B)$ and has total degree at
most $4m^2+m$. Ordinary division by these two univariate polynomials
does not increase total degree and has zero final remainder, by the
monomial basis for the quotient by two separate univariate relations.
Substitute their adjugate representations to obtain the stated bound.

Accordingly, the vector of $(A-B)^{2m^2}$ lies in the span of the
coefficient columns of monomial multiples of the $f_i$ of degree at
most $10m^2$. This matrix has $O(m^4)$ rows, regardless of the number
of equations. A nonzero maximal-rank minor of the unaugmented matrix
has absolute value at most $2^{O(m^5)}$ by the determinant expansion,
in every embedding. Its nonzero integer norm has magnitude at most
$2^{O(m^9)}$ since $[\mathbb Q(\zeta):\mathbb Q]\le512m^4$.
If $p$ is larger, the minor stays nonzero in every specialization
to characteristic $p$. All larger minors of the augmented matrix
remain zero. This transfers the ideal membership and contradicts
a reduced solution off the diagonal.

In particular a fixed family can have at most $O(m^9/\log_2 X)$
exceptional primes above $X>1$ in this argument. We use only the
uniform regime in which there are **no** exceptional primes, so the
family itself may be chosen after seeing the finite-field parameters.
In characteristic zero the same rank implication holds directly
under every embedding. A single nonzero cyclotomic coefficient of
height $2^{O(m)}$ also survives under the same bound.

### 1.2 Distinct finite poles

Assume there is no balanced dissociated $m$-set. On each of $G,uG$
write one equation for each disjoint equality of products arising
inside at most $m$ retained sites. For $P_T(A)=\prod_{x\in T}(A-x)$
the equation is

$$
 f_{T,U}(A,B)=
 \frac{P_T(A)P_U(B)-P_U(A)P_T(B)}{A-B}=0.                   \tag{3}
$$

The parameters $a,b$ solve these polynomial equations. Division
is exact over the cyclotomic integers, with coefficient heights
at most $2^{O(m)}$ by synthetic division. In characteristic zero
each polynomial is nonzero and the diagonal is not a factor, since
the derivative of the nonconstant rational function $P_T/P_U$
is nonzero. No vertical or horizontal line divides (3), since
$P_T,P_U$ are linearly independent and have no common root.

The equations from $G$ alone have no common irreducible curve.
Otherwise let $F(A,B)$ define one. Its degree is at most $m$.
For all but at most $2m$ choices of $x\in G$, the polynomial $F(x,B)$
has positive degree and $F(x,x)\ne0$, by the leading coefficient
and diagonal tests. Pick a complex root $y_x$ of $F(x,B)$.
If any equation has $x\in T$, evaluation at $(x,y_x)$ forces
$y_x\in T$. The same applies to $U$. On the remaining retained
sites draw an edge from $x$ to $y_x$ whenever the latter is also
a remaining site. This loop-free graph has an independent set
of size at least $(g-3m)/3$, since every induced subgraph has at
most one outgoing edge per vertex and hence a vertex of undirected
degree at most two. Inside that independent set no equality is
possible, contradicting the assumption on $m$-sets. The equations
on $G$ thus have the required finiteness property.

By Section 1.1 all equations hold at some distinct complex $a',b'$
of joint degree at most $2m^2$ over $\mathbb Q(\mu_g)$. As
$[\mathbb Q(\zeta):\mathbb Q(\mu_g)]=M/g\ge4m^3$, the degree of
$\zeta$ over $\mathbb Q(\mu_g,a',b')$ exceeds $m$. Consequently
every equation from $\zeta G$ holds identically when $\zeta$ is
replaced by a variable $Z$ in the numerator of (3). Here $a',b'$
are held fixed.

For nonzero $a',b'$, the rational functions
$\prod_{x\in T}(a'-Zx)/(b'-Zx)$ for disjoint $T,U\subset G$
can coincide only if both $T,U$ are invariant under multiplication
by $a'/b'$. Indeed, the zeros and poles imply that the signed
indicator $1_T-1_U$ is invariant under this scaling. If the ratio
is outside $G$ this is impossible. Otherwise select a subset of $G$
omitting one element from every orbit. At least $g/2$ sites remain
before deletions, since the ratio is not 1. No nonempty invariant
subset remains. If one parameter is zero, the nonzero roots from the
other parameter already determine the subset. In every case some
$m$-set in the second block admits no equality, a contradiction.

### 1.3 Single poles and additive statistics

If one multiplicative parameter is infinite and the other finite
and nonzero, we need equalities $P_T(A)-P_U(A)=0$. For an additive
reciprocal with nonzero pole they are
$P_T'(A)P_U(A)-P_U'(A)P_T(A)=0$. In either case the first block
supplies a nonzero complex polynomial over $\mathbb Q(\mu_g)$,
as is seen by evaluating at any $x\in T$. Apply Section 1.1 with
the extra equation $B=0$, so the lifted parameter $A$ is nonzero.
The second-block equations again become identities in $Z$.
Distinct disjoint subsets cannot give one, by comparing the roots
of the product, or the simple poles of the logarithmic derivative,
respectively. Clearing denominators in the latter identity is
legitimate over the rational function field in $Z$.

For $\alpha x+\beta/x$ use only the first $g/2$ powers of a generator
of $G$ in both blocks, multiplied by the relevant coset representative.
The signed differences $D$ of two distinct equal-size subset sums
of these powers and $E$ of the corresponding inverse sums are both
nonzero. In characteristic zero this is the cyclotomic basis and its
complex conjugate. The single-coefficient norm bound preserves both
in the stated characteristic range. Thus single-term statistics,
including $1/(0-x)$, are covered. If both coefficients are nonzero,
a collision on $G$ and one on $uG$ would imply
$D_1 E_2=u^2 D_2 E_1$ with nonzero factors. Over the complex numbers
this is ruled out by $[\mathbb Q(\zeta):\mathbb Q(\mu_g)]>2$,
and the same norm bound excludes it in characteristic $p$. This
finishes the block lemma.

### 1.4 From uniqueness to probability

Select each retained site independently with probability $\rho$
where $1/32\le\rho\le31/32$. For every statistic in the block lemma
the mass of any prescribed sum or product is at most

$$
                        \epsilon=(m+1)(31/32)^m.              \tag{4}
$$

Condition on all choices except the $m$ dissociated sites. There is
at most one successful subset at each possible cardinality, and each
has probability at most $(31/32)^m$. Products are used only at
sites where all factors are nonzero and finite.

## 2. Cutting down a subspace by random locator factors

Fix distinct projective nodes $\theta$ with positive multiplicities
$b_\theta$, of total length $s$. Put
$R=\prod_\theta K[z]/(z^{b_\theta})$. Evaluate the homogeneous
linear form $X-xY$ at $(\theta+z,1)$ for finite nodes and at
$(1,z)$ for infinity. Denote the resulting element by $l_x$.
Remove every site coinciding with a node. Then $l_x$ is a unit.
On a block take the product $U$ of $l_x$ over the independently
chosen sites, with selection probability as in (4).

**Generation.** Let $U_0,U_1,U_2$ be independent copies and put
$R_i=U_i/U_0$ for $i=1,2$. Except with probability at most
$(s^2+s+1)\epsilon$, the unital algebra $K[R_1,R_2]$ has
codimension at most one in $R$.

Indeed, condition on $U_0$. Outside the exceptional pair $0,\infty$,
equality of the residue values of $R_1$ at any two nodes is a
specified product as in Section 1. The coefficient of $z$ divided by
the constant term at any node of multiplicity at least two is the
logarithmic derivative. For $U_1$ it is a sum of $1/(\theta-x)$
at a finite node and a sum of $-x$ at infinity. Thus the logarithmic
derivative of $R_1$ is nonzero at every such node except on events
of mass at most $\epsilon$ each. When both $0,\infty$ have multiplicity
at least two, also demand that their two-component vectors of
logarithmic derivatives for $R_1,R_2$ are linearly independent.
After fixing $U_0,U_1$ with the preceding nonvanishing, dependence
is a specified sum of a nontrivial linear combination of $x,1/x$
for $U_2$. This costs at most one more $\epsilon$.

For completeness, group the nodes by the residue of $R_1$. The
idempotents projecting to these groups are polynomials in $R_1$
by the Chinese remainder theorem on the corresponding distinct
powers of linear factors. In a singleton group a nonzero linear
coefficient supplies every truncated power of $z$ by triangularity.
The only possible nonsingleton group is $\{0,\infty\}$. If the
residues of $R_2$ differ there, separate it as well. Otherwise both
generators have common residues in this group. Subtract those
constants. Their linear parts span the maximal ideal modulo its
square in the subalgebra with equal residues, by the independence
test just made. When only one coordinate has multiplicity above one
the nonvanishing test suffices. Powers of linear combinations with
the corresponding unit linear parts now span every successive
power of that ideal modulo the next power, since multiplication
is coordinatewise. This produces the entire equal-residue algebra,
of codimension one. This argument includes two simple nodes.

**Subspace descent.** Let $V\subset R$ be any linear subspace
of codimension at least two. Multiply the independent products
on $s$ disjoint blocks, and optionally multiply by any fixed unit.
The probability of landing in $V$ is at most

$$
           2\bigl((s^2+s+1)\epsilon\bigr)^{1/3^s}.             \tag{5}
$$

To see this, a subspace containing no unit gives probability zero.
Otherwise take three copies of the first unused block, keeping
the product $W$ of the remaining blocks the same. Jensen's
inequality gives
$$
 \Pr[UW\in V]^3\le
 \Pr[W\in U_0^{-1}V\cap U_1^{-1}V\cap U_2^{-1}V].
$$
If the intersection has dimension $\dim V$, all three spaces are
equal. Then $V$ is stable under both ratios and contains the product
of a unit with their generated algebra. This contradicts codimension
at least two whenever generation succeeds. On success the dimension
therefore drops by at least one. The remaining products are independent
of these three copies. Starting from dimension zero, the recursion
$P_j^3\le(s^2+s+1)\epsilon+P_{j-1}$ for the worst bound at dimension
at most $j$ with at least $j$ blocks gives, with $P_0=0$,
$$
 P_j\le 2\bigl((s^2+s+1)\epsilon\bigr)^{1/3^j}
$$
by induction when $(s^2+s+1)\epsilon\le1$, since $1+2\le2^3$.
Otherwise (5) is trivial.

## 3. Application to the actual Reed–Solomon list

Normalize the coset by changing variables. The syndrome of a scalar
row $w$ is the linear functional on homogeneous forms of degree $N-1$
given by
$$
                    \Phi(P)=\sum_{x\in\mu_n} xw(x)P(x,1).
$$
This vanishes on codewords by summing powers from 1 to $n-1$.
An apolar annihilator $G$ of degree $d'<N$ means a nonzero homogeneous
form such that $\Phi(GQ)=0$ for every homogeneous $Q$ of degree
$N-1-d'$. The zero syndrome allows the constant annihilator. For a
nonzero syndrome use an annihilator of least degree $d'\le d$ and
factor it over $K$. Its roots with multiplicities supply exactly
the nodes above. The syndrome is a functional $\lambda$ on their
truncated algebra. The evaluation map on degree $N-1$ forms has
kernel the multiples of $G$ and hence is surjective by dimension.
At each node $\lambda$ is nonzero on the top local power of $z$,
since otherwise the multiplicity at that node could be lowered by
one. These observations also show invariance of the degree condition
under coset normalization.

Put $e=N-2$. Any word in the list agrees with its centre off some
$e$-set $E$, padding with arbitrary extra sites if necessary. The
homogeneous locator $Z_E=\prod_{x\in E}(X-xY)$ satisfies
$$
             \Phi(XZ_E)=\Phi(YZ_E)=0.                         \tag{6}
$$
In fact the codeword part has zero syndrome, and the complementary
error vector gives zero on both forms.

In a fixed row, condition on the subset $J$ of the grid nodes of $G$
that belong to $E$. Multiplication by $Z_J$ lowers the effective
length of the local algebra at each of those nodes by one. More
precisely $l_x$ has order one at $x$ and is a unit elsewhere, so
$\lambda(Z_J\,\cdot)$ descends to the resulting algebra and still
has nonzero top coefficient at each surviving node. Write
$s=d'-|J|$ for the resulting length. All remaining factors of
$Z_E$ are units there. For $s>0$ the pairing
$(v,w)\mapsto\lambda(Z_J vw)$ on the new algebra is nondegenerate.
in a nonzero component, multiply the first nonzero term up to
the last power and use zero on other components.

If $s=1$ or $2$, (6) is impossible for a unit, since the evaluations
of $X,Y$ span the new algebra in these lengths. This includes the
double-node case, using the constant and linear coefficient in its
local chart. For $s\ge3$, $X,Y$ are linearly independent there, as a
nonzero linear form cannot vanish to total order greater than one.
Thus (6) puts the remaining product in a subspace of codimension two.
If $s=0$, all the original nodes were simple grid nodes in $E$,
or the syndrome was zero. There is then at most one possible row
codeword for all such $E$ together. Indeed the syndrome is represented
on a fixed set of at most $d$ grid nodes, and representations
supported on the same $E$ are unique by Vandermonde independence
of at most $N$ columns. Subtracting this fixed error vector determines
the row.

For $s\ge3$, sample sites independently with probability $\rho=e/n$,
which lies in $[1/32,31/32]$ for all sufficiently large $n$.
Before conditioning on cardinality, use the two local algebra tests
$\lambda(XZ_E)=\lambda(YZ_E)=0$. These use the chosen local
trivializations and are defined for every sample size. At size $e$
they agree with (6), where the homogeneous degree is $N-1$. After
conditioning on $J$, choose $s$ distinct cosets of $\mu_M$ to supply
blocks. At most $d$ sites in each are removed. Condition also on
every random bit outside these blocks, leaving only a fixed unit
multiplier. Apply (5). The resulting bound is uniform over $J$, so
it bounds the unconditional probability of (6) **and** $s>0$.
The probability that the sample has size $e$ is at least $1/(n+1)$,
because $e$ is a mode of this binomial law. Therefore for a fixed row
the number of $e$-sets satisfying (6) with $s>0$ is at most
$$
  \binom ne(n+1)\,2\bigl((d^2+d+1)\epsilon\bigr)^{1/3^d}       \tag{7}
$$
when $(d^2+d+1)\epsilon<1$.

For an arbitrary width choose a basis of at most $n$ actual rows of
the centre for the span of all its rows. The same linear relations
hold among the rows of every candidate since they hold at $k+2$
common sites and all row degrees are below $k$. There is at most
one candidate for which some padded $E$ has $s=0$ on all chosen rows,
including when there are no basis rows. All other candidates can be
charged to one of the chosen rows and an $E$ in (7). Any single $E$
determines every row by interpolation. This bounds the full list
by one plus $n$ times (7).

Take $m=\lfloor c n^{1/9}\rfloor$ with fixed $c>0$ so small that
$C c^9<1/4$. For sufficiently large dyadic $n$ we have $M\mid n$,
$dM\le n$, and $d\le m$ for both degree ranges in the statement.
Thus the block and transfer hypotheses hold. The ratio
$\binom ne/P=n(n-k-1)/(k+2)$ is at most $16n$. Combining (4) and
(7) gives (1), including the logarithmically growing degree claim
since $3^d\le n^{1/18}$ in that case.

## 4. Why the restricted threshold is sharp

At $k+1$ agreements, partition the $(k+1)$-subsets $T$ by product.
In a largest class the monic affine locators $Z_T$ have common
nonzero constant coefficient $c_0$. The row
$w(x)=x^k+c_0/x$ is matched by the distinct messages
$(X^{k+1}+c_0-Z_T(X))/X$. This gives at least $P$ words and
repetition gives the same count at every positive width. Its
syndrome is supported at $0,\infty$, by the power sums on $\mu_n$.
This proves failure above the safe radius from (1) when (2) holds.

The window is nonempty among prime fields. For each rate take
$X=2^{128}P\,2^{-n^{1/20}/2}$ and choose
$p\equiv1\bmod n$ in $(X,2X]$ for sufficiently large $n$.
This is the same [Siegel–Walfisz application](prescribed-product-list-thresholds.md)
as in the product-class threshold argument. Here $\log X=\Theta(n)$,
$n\le(\log X)^2$, and the main term dominates the uniform error.
Indeed $\binom nk\ge2^{n H_2(k/n)}/(n+1)$ by the binomial mode,
where binary entropy at each prize rate exceeds $1/4$.
Thus this interval supplies $p>2^{n/4}$, and rounding the budget
does not affect (2) for large $n$.

This sharpness is a statement about the restricted family of centres.
A general worst centre may have a high-degree annihilator. The new
necessary condition for any earlier failure in (2) is that such a
row must occur. Neither (6) nor the subspace descent has been assumed
to give a constant-dimensional model for an arbitrary row.

## 5. A restriction on every direction of a possible width-two gap

In the prime-field window (2), suppose that at some agreement
threshold the scalar budget holds but the interleaved budget fails.
By the [two-row reduction](scalar-projection-list.md#1-counting-erased-errors)
there is a width-two centre with $B+1$ distinct nearby words.
The threshold must be at least $k+2$ by Section 4.

**Every nonzero scalar combination of these two centre rows must
have shortest annihilator degree greater than $(\log_3 n)/18$.**
This condition concerns all directions, even when the two supplied
rows separately have high degree.

Indeed, make the proposed low-degree combination the first coordinate
by an invertible row change. By (7) all but at most
$E_* = P\,2^{-\Omega(n^{1/18})}$ of the $B+1$ words have the
same first row. To justify this dichotomy, pad the joint errors of
each word to $N-2$ as above, looking only at the first centre row.
The sets with positive residual length are counted by (7), with each
set determining the entire width-two word. For residual length zero
the first row is uniquely prescribed. If there is no such word then
$B+1\le E_*$, impossible.

Project to row two plus $\lambda$ times row one for each
$\lambda\in\mathbb F_p$. A colliding pair must include one of the
exceptional words because two distinct words with identical first
row cannot collide. Fix such an exceptional endpoint. Where the
other endpoint agrees with the centre and differs from the
exceptional word, projection must erase an error of the exceptional
word. At least three such sites exist because the other endpoint has
at least $k+2$ hits, and the two words coincide at at most $k-1$
sites. For each exceptional word at each error site, the nonzero
two-dimensional error can project to zero for at most one $\lambda$.
Thus at most $n E_*/3$ parameters have a collision. By (2) this is
less than $p$ for large $n$. A separating parameter supplies $B+1$
distinct scalar words at the same threshold, a contradiction.

This also excludes low-degree combinations defined only over the
algebraic closure. A coefficient ratio outside $\mathbb F_p$ defines
an injective combination on $\mathbb F_p^2$. In this case at most
one word can have the prescribed projected row, and (7) bounds the
others by $E_*$. A ratio in the base field reduces to the preceding
argument by scaling.

Consequently any remaining width discrepancy here requires a
two-dimensional linear space of syndromes in which every nonzero
element has high annihilator degree. This does not exclude such
spaces or prove that they cannot carry a large joint list.
