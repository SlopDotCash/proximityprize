# Basis products, deletion ranks, and higher locator multipliers

## Results and proof status

The span of grouped basis products has an **exact description in every
multiplier dimension**, including when deleting smaller unions already
lowers rank. It is the degree-r part of an intersection of powers of linear
ideals. In particular, if deleting any k−1 groups preserves rank, its dimension is

\[
 \binom{r+k}{k}-\sum_{|S|=k}\binom{d(S)+k-1}{k},                 \tag{1}
\]

where d(S) is the rank lost on deleting the groups S. The multiplicities
need not be equal. Without the smaller-deletion hypothesis, (1) is false:
positive-dimensional thickened linear spaces must also be retained.
The general theorem below handles them and gives an exact finite recurrence.
We use (1) for k≥1 with at least k−1 groups, or equivalently require
rank preservation under deletion of **at most** k−1 groups.

The counts below benchmark this formula on the historical half-rate BLS
splits r+s=133, 61≤r≤72 in [the sandwich argument](pp26-sandwich.md).
[The uniform ceiling](combined-133-ceiling.md) now excludes that whole range.
In the benchmark, a spanning circuit with a
sufficiently spread complementary configuration of rank **3, 5, or 6**
excludes locator degree at most **s+4, s+5, or s+6**, respectively.
The multiplier orders are 3, 4, and 4. The precise configuration hypothesis
is below; it is not asserted for arbitrary agreement lists. If the same
configuration is tested only with quadratic multipliers, the sufficient
residual ranks uniformly across the splits are 4, 9, and 19.

These are **written mathematical theorems** and **reproducible exact
computational evidence**. There is no new Lean theorem or kernel-proof claim.
The product formula applies to arbitrary dimensions. The production
predecessor and the full prize remain open. In particular, a large total message rank does not
supply the complementary configuration: an exact family below has local
multiplier dimension only kr+1 at arbitrarily large r.

## 1. The exact theorem

Let K be any field. Let a finite family of vectors span a space of rank r,
and partition the vectors into N groups. Zero vectors and empty groups are
allowed. Write ρ(T) for the rank of the vectors in the groups T, and

\[
 d(S)=r-\rho([N]\setminus S).
\]

Fix nonzero linear forms ℓ₁,…,ℓ_N in R=K[z₀,…,z_k], where k≥0.
Assume **every subfamily of at most k+1 forms is independent**. This includes
subfamilies when N<k+1. Distinct evaluation forms for binary multipliers of
degree k satisfy this hypothesis, by the homogeneous Vandermonde determinant.

For each vector basis B, form the product
\(p_B=\prod_{v\in B}\ell_{\operatorname{group}(v)}\), with repeated factors
when several basis vectors belong to one group. Put

\[
 \mathcal B_k=\langle p_B:B\text{ a vector basis}\rangle\subset R_r,
 \qquad
 I_k=\bigcap_{\substack{S\subseteq[N]\\1\le |S|\le k}}
        (\ell_a:a\in S)^{d(S)}.                              \tag{2}
\]

An exponent zero imposes no condition, and an empty intersection is R.

**Theorem.** For every such vector configuration and forms,

\[
                   \mathcal B_k=(I_k)_r.                     \tag{3}
\]

Moreover \(H^j(\mathbf P^k,\widetilde I_k(r))=0\) for every j>0.
Thus the dimension depends only on the grouped rank function and k, not
on cross-ratios of the forms. This does **not** identify ranks of vector
configurations in different characteristics: the rank function itself can
change on reduction.

### Generic contraction, with the necessary correction

One may extend scalars to an infinite field without changing any rank or
product-span dimension. Choose a group a of positive rank and contract a
generic nonzero vector in its span. There are only finitely many spans and
bases to avoid. The new rank function and losses are

\[
 \rho^c(T)=\min\{\rho(T),\rho(T\cup\{a\})-1\},\qquad r^c=r-1,
                                                                    \tag{4}
\]
\[
 d^c(S)=
 \begin{cases}
 d(S)-1,&a\in S\text{ and }d(S)>d(S\setminus\{a\}),\\
 d(S),&\text{otherwise}.
 \end{cases}                                                       \tag{5}
\]

In particular it is incorrect, in general, to reduce every positive loss
on a set containing a. For example take four singleton groups
(a,b,c,d)=(e₁,e₂,e₂,e₁). All one-group deletions preserve rank, but
\(d(\{b,c\})=d(\{a,b,c\})=1\). Contracting a leaves that triple loss
unchanged. The simpler decrement rule is valid for k-sets when all losses
on at most k−1 groups vanish.

Products of bases after generic contraction, multiplied by ℓ_a, are
exactly the span of original basis products using group a. To see both
directions, expand a determinant in the generic linear combination from
group a; conversely, for each original basis using a, removing one of its
a-vectors leaves a span that does not contain the entire group a.
Genericity simultaneously preserves independence of every such remainder.
Modulo ℓ_a, the original span therefore has image equal to the basis-product
span of the deletion of group a. This image is zero if deletion lowers rank.

### Proof of (3)

Every basis uses at least d(S) vectors in S, proving
\(\mathcal B_k\subseteq(I_k)_r\). Each ideal in (2) is saturated: it is a
power of an ideal generated by at most k independent linear forms.
Their intersection is saturated as well.

The colon identity is

\[
                         I_k:\ell_a=I_k^c.                   \tag{6}
\]

Indeed, a constraint not containing a is unchanged by colon, while a
constraint containing a loses one power. If the latter loss should stay
unchanged in (5), the constraint on S\{a}, of the same multiplicity,
already implies the apparently stronger constraint on S. This proves (6),
including these redundant cases.

If d({a})>0, all products and all elements of I_k are divisible by ℓ_a.
Equation (6) and the preceding basis argument give
\(I_k=\ell_a I_k^c\) and \(\mathcal B_k=\ell_a\mathcal B_k^c\).
Induction on r applies.

Suppose d({a})=0, so the deletion has rank r. On the hyperplane H=(ℓ_a=0),
let J be the ideal (2) for the deleted configuration in k variables.
Its losses are \(d^d(T)=d(T\cup\{a\})\). There is an exact sequence of
ideal sheaves on \(\mathbf P^k\), with the last term supported on H:

\[
 0\longrightarrow\widetilde I_k^c(-1)
  \xrightarrow{\ell_a}\widetilde I_k
  \longrightarrow\widetilde J\longrightarrow0.              \tag{7}
\]

Here is the local verification, which matters for thickened intersections.
At a projective point at most k of the ℓ's vanish, and these vanishing
forms are independent local parameters. All other constraints are unit
ideals locally. The remaining ideals are powers of ideals in subsets of
these parameters, hence monomial. Setting ℓ_a=0 retains precisely the
monomials satisfying the inequalities for T∪{a}; those inequalities
imply the ones for T. Their local ideal is J. The kernel is (6).
This proves (7); no distributivity of arbitrary polynomial ideals is used.

Induct simultaneously on r+k to prove (3) and the stated higher-cohomology
vanishing. For r=0 the ideal is the whole ring; for k=0 it is the whole
ring on a projective point and the product span is one dimensional.
Twist (7) by r. The contracted term has its own rank degree r−1, and the
deleted term has rank degree r in dimension k−1. Induction makes their
positive cohomology zero, makes restriction on global sections surjective,
and identifies both spaces of sections with their basis-product spans.
The original product span contains the contracted kernel and maps onto
the deleted span. Since it is already contained in \((I_k)_r\), it must be
all of \((I_k)_r\). The same exact sequence proves the positive-cohomology
vanishing. This completes the induction. The cohomological input is only
\(H^j(\mathbf P^k,\mathcal O)=0\) for j>0 and the long exact sequence.

### An exact recurrence

Let F(ρ,k) be the dimension in (3). Choose any positive-rank group a.
Equations (4)–(7) give

\[
 F(\rho,k)=
 \begin{cases}
 1,&r=0\text{ or }k=0,\\
 F(\rho^c,k),&d(\{a\})>0,\\
 F(\rho^c,k)+F(\rho\setminus a,k-1),&d(\{a\})=0.
 \end{cases}                                                   \tag{8}
\]

The recurrence terminates and is independent of the choices of a.
It uses actual rank data, not a generic rank substituted for the original
configuration. Formula (2) also shows that the answer depends only on
losses on unions of at most k groups. The included implementation uses
full small rank tables to choose valid contractions.

## 2. Fat points with unequal multiplicities

Take k≥1. Assume deleting every union of at most k−1 groups preserves rank.
In (2) only k-sets can contribute. Their intersections are distinct points
of \(\mathbf P^k\), since k+1 forms are independent. The local multiplicity
at their point is d(S), of length \(\binom{d(S)+k-1}{k}\).
The vanishing proved above makes these conditions independent in degree r.
This proves (1), for arbitrary rank and unequal multiplicities.

In particular the quadratic, cubic, and quartic formulas are

\[
\begin{array}{ll}
k=2:&\binom{r+2}{2}-\sum_{a<b}\binom{d(ab)+1}{2},\\
k=3:&\binom{r+3}{3}-\sum_{a<b<c}\binom{d(abc)+2}{3},\\
k=4:&\binom{r+4}{4}-\sum_{a<b<c<d}\binom{d(abcd)+3}{4}.
\end{array}                                                     \tag{9}
\]

The respective hypotheses are full rank after deleting one, two, and
three groups. These are equalities, not only lower bounds. For k=1 the
same statement is \(r+1-\sum_a d(\{a\})\), the binary form count.

A necessary negative control: two groups, each spanning rank three, give
only the four products \(\ell_1^j\ell_2^{3-j}\). With cubic multipliers,
the points-only expression would give \(\binom63=20\), since there are
no triples. The correct ideal is \((\ell_1,\ell_2)^3\), a thickened line,
whose degree-three part has dimension four. Higher-order applications
cannot discard pair losses.

## 3. From actual agreement data to the exact multiplier count

Use the scalar polynomial and locator spaces of
[pp26-sandwich.md](pp26-sandwich.md). Over characteristic zero or greater
than n, on any injective n-point grid, take a finite list of distinct
messages of degree at most D, each with exactly A selected agreements.
Set e=n−A and g=A−D>0. Translate messages by any one member; their linear
span U has dimension r. Let the locator space have affine dimension s.
Write its binary-form presentation as

\[
 V=G\,\mathcal H(a,b),\qquad \mathcal H\subseteq K[u,v]_d,
 \qquad \gcd(a,b)=1,\quad h=\deg(a:b),\quad dh\le e.
\]

The common scaling is interpreted homogeneously, including infinity.
This is the usual base-point-free presentation in the locator space's
own Lüroth parameter. No identification with the message parameter is needed.

Fix a label i, and let T_i be its A marked hits. The evaluation vectors
of U at T_i have rank r: a degree-D polynomial vanishing on T_i is zero.
Group these vectors by the parameter value t=(a:b), keeping zero vectors
if convenient. Use the multiplier evaluation form ℓ_t on K[u,v]_k.
Let ρ_i denote this grouped vector rank function and F_i=F(ρ_i,k).

**Locator multiplier inequality, at every order k≥0:**

\[
                  \sum_i F_i\ \le\ \binom{r+d+k}{r}.          \tag{10}
\]

To prove it, work in \(E=V\operatorname{Sym}^k(a,b)\), of dimension at
most d+k+1. Every basis B of the evaluation vectors on T_i gives a
degree-r coordinate product \(Q_B(L)=\prod_{x\in B}L(x)\) on E.
For j≠i, a basis coordinate detects the nonzero polynomial f_j−f_i.
At that marked hit of i, f_j disagrees with the received word, so L_j
vanishes. Consequently Q_B vanishes on the whole multiplier space
\(P_j=L_j\operatorname{Sym}^k(a,b)\). On P_i its restriction is a nonzero
scalar times the corresponding product of ℓ_t's. These restrictions span
F_i dimensions. Their images for different i have disjoint components
in \(\bigoplus_i K[P_i]_r\), proving (10) by the dimension of K[E]_r.
Evaluation need not be injective on all of E for this argument.

If h<g, deleting any single group preserves rank: a removed fibre has
at most h grid sites, leaving more than D zeros. Thus F_i≥r+1.
Deleting k−1 groups is guaranteed to preserve rank only when
(k−1)h<g. At the production constants below, the degree bound alone
first guarantees two-group robustness at d≥84 and three-group
robustness at d≥125. Neither may silently be assumed at d=s+4,…,s+6.
The general theorem (2), rather than only (9), is available there.

For arbitrary positive finite interleaving width, scalar packing with a
transcendental preserves hits and locators. Under combined dimension 133,
the existing sum-at-most-132 exclusion ensures that message dimension does
not drop. The statements here then concern the resulting scalar evaluation
configuration, as in [pp26-squares.md](pp26-squares.md).

## 4. A spanning circuit with a spread complement

Here is a directly usable local certificate for (10). Write r=a+c with
a≥1. Suppose a selection of the evaluation vectors has these properties:

* a+1 vectors, in distinct parameter groups, form a circuit of rank a;
* additional vectors span a complementary c-dimensional space;
* after removing any at most k parameter groups from the additional
  vectors, their rank is still c.

The additional vectors may occupy groups also used by the circuit.
The two **vector subspaces**, rather than their parameter labels, must be
complementary. Only this selected configuration is required; further
vectors in the original evaluation configuration can increase the span.

The residual basis-product span is all of \(K[z_0,\ldots,z_k]_c\), by
(2)–(3). Write \(Q_j=\prod_{t\ne j}\ell_t\) for the a+1 circuit
products. The selected full bases therefore span
\(\sum_j Q_j R_c\), of exact dimension

\[
 L_k(r,c)=(a+1)\binom{c+k}{k}-a\binom{c+k-1}{k}
         =\binom{c+k}{k}+(r-c)\binom{c+k-1}{k-1}.              \tag{11}
\]

There is an elementary independent check of exactness. In a relation
\(\sum_j Q_j P_j=0\), reduction modulo ℓ_j forces ℓ_j to divide P_j,
since all the other ℓ's are nonproportional to ℓ_j. Write P_j=ℓ_j R_j;
then \(\sum_j R_j=0\). The kernel has dimension
\(a\dim R_{c-1}\), giving (11). For c=0 this dimension is zero.
The case a=0 can instead be interpreted as the full residual space alone.

For example, a rank-(r−c) circuit and a disjoint uniform configuration
\(U_{c,c+k}\) realize equality in (11). The latter is represented by a
Vandermonde matrix over a field with sufficiently many distinct points.
This supplies exact models and shows that the certificate is not an
unsupported estimate for a generic matrix.

### BLS predecessor comparisons

Take

\[
 n=2^{30},\quad D=2^{29}-1,\quad A=549453955,\quad
 e=524287869,\quad g=12583044,
\]
\[
 B=154095187621958656428822154526901524485
   =\lfloor p_{\rm BLS}/2^{128}\rfloor.
\]

These are half-rate list statements at tolerance 2⁻¹²⁸ for the BLS scalar
field. The same integer-budget conclusions hold over any field of
characteristic zero or greater than n. They hold on every injective grid,
for every marking and every positive finite width with the scalar-packing
interpretation above.

Assume r+s=133, 61≤r≤72, and that the local certificate holds for **every**
label with the k,c in the table. Then (10)–(11) give the following caps.
Each is strictly below B, so these high-rank branches cannot overflow.

| Locator degree | Multiplier order k | Residual rank c | Uniform population cap | Worst r |
|---|---:|---:|---:|---:|
| d≤s+4 | 3 | 3 | 136028746455029057256317577063700100179 | 69 |
| d≤s+5 | 4 | 5 | 97574472822589881762810609074256416850 | 70 |
| d≤s+6 | 4 | 6 | 130530246776788905643193729760369382264 | 71 |

The values are the maxima, over all twelve splits, of
\(\lfloor\binom{133+j+k}{r}/L_k(r,c)\rfloor\), for j=4,5,6.
Monotonicity in d handles every smaller degree. The displayed c is an
exact rank in the certificate, not an unproved assertion that every
larger residual space can be trimmed while retaining its robustness.

For a fixed circuit-plus-residual configuration whose residual survives
**four** group deletions, all three multiplier orders are available.
The minimum sufficient c, maximized over the twelve splits, is:

| Degree cap | Quadratic | Cubic | Quartic |
|---|---:|---:|---:|
| s+4 | 4 | 3 | 3 |
| s+5 | 9 | 5 | 5 |
| s+6 | 19 | 7 | 6 |

This is the precise higher-order gain. The earlier parameter-plane bound
only supplied r+1 dimensions per label; the quadratic comparison on the
same selected configuration supplies L₂. Equations (3) and (11) supply
L₃ and L₄ without requiring that a nonzero multiplier preserve every
crossed support.

A partial-population version is sometimes more useful. If Q of M labels
have this certificate and all labels have h<g, then

\[
 M(r+1)+Q\bigl(L_k(r,c)-r-1\bigr)
          \le\binom{r+d+k}{r}.                              \tag{12}
\]

Thus at M>B the exact integer right side forces a positive number of
labels without the certificate in each table row. One need not assume
that an exceptional target is the same for the different orders.

## 5. Obstructions and remaining work

The exact span theorem removes a multiplier-dimension bottleneck; it does
not prove the concentration classification needed for arbitrary lists.
For example, the realizable circuit-plus-residual model with c=1 has

\[
                         L_k(r,1)=kr+1.
\]

Its residual may have arbitrarily many parameter groups and survive any
prescribed fixed number of deletions. Total rank r can be arbitrarily
large, and all singleton deletions of the full configuration preserve
rank. A subspace of rank r−1 is nevertheless concentrated on r groups.
This explains why neither large rank nor many active fibres alone gives
the production local dimensions required by (10). These are abstract
linear configurations, not constructed over-budget Reed–Solomon lists.

For c=2 one similarly gets
\(L_3(r,2)=6r-2\) and \(L_4(r,2)=10r-5\).
Concentrated subspaces of codimension two can still defeat some critical
degree comparisons. A proof excluding or counting these configurations
from actual shared-label data remains necessary. The compression and
packing argument must handle those codimensions; it cannot be replaced by
using the points-only formula in the presence of pair losses.

The new exact recurrence provides a way to test such classifications
without guessing a Hilbert function. It does not reduce their existence
to a small enumeration at production length, and it does not raise the
unrestricted first-failure floor or the unconditional combined-dimension
lower bound.

## 6. Reproduction

```sh
python3 -B scripts/probes/probe_pp26_matroidrank.py
```

The standalone standard-library program checks:

* 2,922 exact finite-field configurations, comparing actual coefficient-matrix
  ranks with (8), with two different contraction orders, and with a separate
  lexicographic monomial count;
* 695 independent computations of (2), by changing coordinates and imposing
  every required low transverse-degree coefficient equation;
* exhaustive four-group tuples of subspaces of F₂² at orders 2 and 3,
  and of F₃² at order 1; six actual circuit-plus-residual matrices;
* unequal multiplicities (1,2) at orders 2,3,4 over 101, 1009 and BLS,
  and the retained thickened-line negative control;
* random and coordinate-supported configurations in characteristics
  2,3,101,1009 and BLS, including zero vectors, repeated group factors,
  projective infinity, and general-position forms outside the Vandermonde
  family;
* all 108 minimal-residual-rank comparisons, all twelve splits in each
  production cap, and agreement of the syzygy and binomial calculations.

Every computation uses exact modular or integer arithmetic. Small-field
checks test the algebra and characteristic discipline; they are not
extrapolated to claim production ranks. The population caps follow from
the written theorems and the exact integer comparisons. No Lean formalization or additional axioms are used.
