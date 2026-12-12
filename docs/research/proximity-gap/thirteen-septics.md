# Exactly thirteen septics at six errors

For any multiplicative coset of size 16 over a field of characteristic
zero or $p>2^{84}$, the largest list at **at least ten agreements**
with degree-below-eight polynomials has size **13**. This includes
every positive interleaving width. The upper bound is a computer-assisted
written proof. The [finite incidence census](../../../scripts/probes/sixteen_septics/census.cpp)
and [exact transfer checks](../../../scripts/probes/sixteen_septics/transfer.py)
are reproducible below. There is also a direct
[Lean construction](../../../ArkLib/Research/ProximityGap/Frontier/ThirteenSeptics.lean)
using polynomial evaluations at the sixteen roots. The construction
works in every field containing a primitive sixteenth root.
The [coset and interleaving argument](../../../ArkLib/Research/ProximityGap/Frontier/SepticPrizeFailure.lean)
expresses the lower bound in terms of ArkLib's list size.
A [different twelve-word family](../../../ArkLib/Research/ProximityGap/Frontier/TwelveSeptics.lean) uses
repeated locator roots and two nonzero anchors.

Consequently the first failing closed radius on a **prime field** of
size $p$ at half rate and length 16 is $e_*/16$ with the following
numerator. The budget is $B=\lfloor p/2^{128}\rfloor$.

| Budget | $e_*$ |
|---|---:|
| 0 | 0 |
| 1 to 2 | 5 |
| 3 to 12 | 6 |
| 13 to 714 | 7 |
| 715 to 12,869 | 8 |
| 12,870 and up | 9 |

Every positive budget forces the characteristic hypothesis for these
prime fields. In an extension field the same rows apply if the
characteristic hypothesis holds and $B$ is computed from the field
size. No small-characteristic extension is inferred from its size.

## Why look at punctures?

At the previous agreement level, a prescribed product gives the exact
maximum [715](punctured-product-lists.md). Prescribing another elementary
symmetric function does not explain the next maximum. One tempting
construction uses the word $x^8-1/x$ with two modified sites. It gives
twelve messages. Six of its nine-root locators have a repeated root.
Restricting attention to sets of distinct roots would have lost them.
A further search found a different centre with thirteen messages.

To certify optimality, start from a hypothetical fourteen-word list.
Averaging forces a puncture with at least six words. At that size the
shorter list has two alternatives. Two supports can intersect in two
points, in which case the syndrome belongs to an affine plane after
normalization. Or the six supports have the incidence pattern of the
six vertices of a complete graph on six vertices, with sites as edges.
Excluding the graph leaves only finitely many relevant points of the
planes. Each such point admits a one-parameter lift back to sixteen
sites. This replaces enumeration of the received vectors by an
enumeration of the possible coincidences.

A subtle step is reducing the calculation to a small prime. Reduction
can turn several ostensibly different messages into one by making
error coefficients zero. The proof below separately tests exactly the
ratios that could permit that collapse. The use of two consecutive
punctures together with this test is the contribution of this calculation.
I make no priority claim for syndrome decoding or the determinant method.

## The syndrome dictionary

Scale the variable to use $G=\langle z\rangle$, $z$ of order 16.
Let $A\subseteq G$ have $10+r$ sites for $3\le r\le6$. Put
$Z_A(X)=\prod_{x\in A}(X-x)$, $v(x)=(1,x,\ldots,x^{r+1})^t$ and
$$
 s=\sum_{x\in A} w(x)v(x)/Z_A'(x).
$$
This surjective map has kernel the evaluations of polynomials of
degree below eight. This follows from the Vandermonde rank and
Lagrange interpolation. Surjectivity also follows by taking any
$r+2$ of its columns. For $T\subseteq A$, $|T|\le r$, put
$V_T=\operatorname{span}\{v(x):x\in T\}$. A message with errors
contained in $T$ exists exactly when $s\in V_T$. Its actual errors
are the nonzero coordinates in that representation. In particular
the representation on a fixed $T$ is unique, and two representations
are the same word exactly when their actual supports coincide.

Write $C_T(X)=\prod_{x\in T}(X-x)=\sum c_jX^j$. For $|T|=r$ the test
$s\in V_T$ is exactly
$$
 \sum c_j s_j=0,\qquad \sum c_j s_{j+1}=0 .                 \tag{1}
$$
The two rows annihilate $V_T$ and are independent. For smaller
$T$ take all shifts from zero through $r+1-|T|$. To remove padding
test each $x\in T$ by pairing $s$ with $C_{T\setminus\{x\}}$.
The result equals the amplitude at $x$ times $C_T'(x)$.

The minimum distance on $A$ is $r+3$. Any collection of distinct
messages can have its supports padded arbitrarily to size $r$.
Their pairwise unions have at least $r+3$ sites, hence intersections
of size at most $r-3$. A common site of all the padded supports can
be deleted, giving the same number of distinct messages at radius
$r-1$. We need only the elementary bound four at $r=3$, since
two or more words then have disjoint error triples on thirteen sites.

## A lower witness over the integers

For the full group take the eight entries
$$
 s=(-z,\ z^2+2z^4,\ -2z+z^3,\ -z^4,\ -z^5,\
            2+z^6,\ 2z^5+z^7,\ 1).
$$
The word $w(x)=\sum_{j=0}^7 s_j x^{15-j}$ has this syndrome by
$Z'_G(x)=16x^{15}$ and summing powers over the group.
Index the sites by exponents $0,\ldots,15$ and encode a subset by
the sum of $2^i$ over its exponents. The thirteen error sets are

`63, 2016, 3596, 5418, 9001, 9382, 14896, 17061, 33187, 43176, 45202, 49864, 57442`.

Mask 3596 has size five. The others have size six. The transfer
script checks every required shifted row and every amplitude numerator
in $\mathbb Z[z]/(z^8+1)$. All rows give zero and each numerator is
nonzero. In fact the norms of the amplitude numerators, computed by
multiplying the eight odd conjugates, are powers of two with
exponents $6,8,9,10,12,13,14,15,16,17,18$. Thus no numerator
disappears in any odd characteristic.

## Upper bounds in the reference field

Work over the algebraic closure of $\mathbf F_{2013265921}$ with
$z=196396260$. Every finite intersection that must be enumerated
below is defined over this prime field. The free parameters in the
other cases may be in the algebraic closure.

### A pair with maximum intersection

For $r=4,5$, suppose two padded supports have common part $C$ of
size $r-3$ and exclusive triples $U,V$. Put $J=C\cup U\cup V$.
There is exactly one linear relation up to scale on the $r+3$
columns indexed by $J$, given by the coefficients $1/Z_J'(x)$.
Thus with $q=\sum_{x\in U}v(x)/Z_J'(x)$ the common syndrome, up to
a nonzero scale, is
$$
                    q+\sum_{x\in C} t_x v(x).
$$
Indeed subtract the two representations. A zero coefficient of
the relation would give identical words. The common columns
remain free even though the relation is unique.

At radius four, a family of more than five words must have such
a pair since disjoint four-sets cannot suffice. Rotate the common
point to 1. There are $\binom{15}3\binom{12}3/2=50050$ choices
of the unordered triples. Substituting $s=q+t v(1)$ in (1) adds
$tC_T(1)$ to both left sides. Sets containing 1 contribute either
everywhere or nowhere. There are at most three everywhere sets
in the census. All other sets give at most one value of $t$.
Group by that value and count distinct actual supports. The program
finds at most five even using the whole universe of sixteen sites.
This bounds every fourteen-site problem.

We can simultaneously sharpen the [earlier five-error result](mu16-septic-list-large-characteristic.md)
on **all sixteen sites**. Here the syndrome still has eight entries.
A padded five-set gives three rows, at shifts zero, one and two.
The union of two padded supports must have at least nine sites.
Among four five-sets some pair intersects, necessarily at a single
site which we rotate to 1. The two exclusive sets are now four-sets.
The same parametrization follows from the unique relation on nine
columns. There are $\binom{15}4\binom{11}4/2=225225$ pairs. Adding
$t v(1)$ adds $tC_T(1)$ to all three left sides. The same grouping
with the extra equality finds at most three distinct words, including
at most three sets holding everywhere. The test covers extension
fields too, since a newly contributing set forces a reference-field
value of $t$. This calculation uses a different length from the
fifteen-site problem at radius five below.

### Excluding the complete graph at radius five

Suppose six distinct messages have padded five-sets on fifteen
sites with intersections of size at most one. If the site degrees
are $d_x$, then $\sum d_x=30$ and
$\sum\binom{d_x}2\le\binom62=15$. Equality is forced by convexity.
Each site belongs to exactly two sets and each pair meets once.
Any five of these six sets already use fifteen sites, each pair
meeting at a different site.

Rotate the common site of the first two to 1. Let their four-site
remainders be $U,V$, let $J=\{1\}\cup U\cup V$ and put
$q_j=\sum_{x\in U}x^j/Z_J'(x)$ for $0\le j\le7$. The two-dimensional
relation space on these nine sites has coefficient vectors
$1/Z_J'(x)$ and $x/Z_J'(x)$ by interpolation. Hence
$s_j=\alpha q_j+\beta q_{j+1}+\gamma$ for $0\le j\le6$,
where $(\alpha,\beta)\ne(0,0)$. Each further five-set uses one
site from each remainder and three outside $J$. Pair its locator
with the three successive windows of $q$ to obtain $u,v,w$,
and write $d=C_T(1)\ne0$. The two constraints on
$[\alpha:\beta:\gamma]$ have rows $(u,v,d),(v,w,d)$.
If $u=v=w$ this is a line. Otherwise it is one point obtained by
the cross product. In the full census there is at most one line
per starting pair. Thus any three further sets must use a grouped
point, possibly together with that line.

There are 225,225 starting pairs, 126,123,480 points with multiplicity
and 2,520 lines. Among grouped candidates, the program finds 5,502
four-set configurations whose pairs meet at distinct sites, and
no five-set completion. For the first four sets it checks the last
pair meets once and the union has size fourteen. For the fifth it
checks the two remaining intersections have size one and the union
has size fifteen. These are necessary conditions, which suffices
for exclusion.

### Enumerating and lifting the large children

We may now use the maximum-intersection pair at radius five.
Normalize its common sites to $1,y=z^c$, $1\le c\le8$, and put
$s=q+t v(1)+w v(y)$. Multiplication and reciprocal scaling of
the sites preserve the span problem. For inversion, reverse the
coordinates of $v(x)$ and multiply by $x^{-(r+1)}$. Thus we may
also identify pairs under $i\mapsto c-i$ and, if $c=8$, rotation
by eight. These transformations apply to the entire configuration,
including the omitted site. There are 113,155 representatives.

Let $u,v$ be the two left sides of (1) at $q$. Solving (1) gives
$$
 tC_T(1)=(v-yu)/(y-1),\qquad wC_T(y)=(u-v)/(y-1).
$$
Each five-set therefore contributes the entire plane, one line
parallel to an axis, one point, or nothing. Test all points and
all intersections of horizontal with vertical lines. At every
other parameter pair all contributing five-sets share a site, so
the radius-four bound applies on deleting it. Remove padded zeros
before counting, then try each omitted site $x$, retaining the
actual supports avoiding $x$. Normalize the first nonzero syndrome
entry to one and deduplicate by $(x,s)$.

At least six child words are necessary for some puncture if a
parent has fourteen. Every parent member survives at least six
deletions, and $14\cdot 6>16\cdot5$. Conversely, all members of
a given child survive every extension by one received symbol.
The five-error child census gives the following counts.

| List size | 6 | 7 | 8 | 9 | 11 |
|---|---:|---:|---:|---:|---:|
| Distinct tested $(x,s)$ | 49,482 | 4,912 | 357 | 68 | 17 |

For a fixed child, deletion of $x$ maps a parent syndrome $b$
to $(b_{j+1}-xb_j)_j$. This follows by factoring $Z_G$ at $x$.
Set $a_0=0$, $a_{j+1}=s_j+xa_j$. All lifts are $a+t v(x)$
with eight coordinates. Only a word with six actual errors away
from $x$ can be new. For each six-set $T$ avoiding $x$, compute
the two left sides $u,v$ of (1) at $a$. Require $v=xu$ and group
by $t=-u/C_T(x)$. Count the set only when all six amplitudes are
nonzero. The maximum child size plus its new words across the
54,836 lifts tested this way is 13. This excludes fourteen over
the reference field and its algebraic closure.

## Reduction without losing distinct messages

### A bound on ranks in large characteristic

For $r=4,5,6$ fix any family of padded supports. Stack both
recurrence rows (1) for each. Include also the sixteen-site
five-error case, using all three recurrence rows for it. Let $V$ denote the kernel over the
field in question. The matrix is the evaluation at $z$ of a matrix
over $\mathbb Z[z]/(z^8+1)$. Its rank in characteristic $p>2^{84}$
is the same as in characteristic zero.

To see this, suppose the rank drops to $k$ in characteristic $p$.
Replacing $z$ by $z^{-1}$ reverses the locator coefficients up to a
nonzero factor, since it inverts each root. Reversing the columns exchanges the outer shifted rows and fixes
the middle one when present, up to the same nonzero factor. Hence the **whole
matrix** still has rank $k$ at $z^{-1}$. Every minor of size $k+1$
therefore vanishes at both roots, even when its chosen rows are
not closed under this exchange. Pick a minor that is nonzero in
characteristic zero. Its integral norm is divisible by $p^2$,
using the two independent evaluations on the multiplication matrix
as in [the dyadic transfer](punctured-product-lists.md#dyadic-transfer-and-five-small-half-rate-cases).

We can use the **product** of the row lengths across embeddings
directly. Write $\sigma_h(z)=z^h$. Put
$$
  D(T)=\prod_{h=1,3,5,7}\sigma_h\left(\sum_j c_j\overline{c_j}\right).
$$
Complex conjugate embeddings give equal lengths, so this is the
product of the eight Euclidean lengths, including the zero padding.
It is a positive integer. Rotating a support multiplies each coefficient
by a root of unity. Thus we may require $1\in T$. The transfer script
multiplies the factors in $\mathbb Z[z]/(z^8+1)$ for each of the
$\binom{15}{r-1}$ possibilities. The respective maxima at $r=4,5,6$
are $48226,419968,2072584$. Restricting to fewer columns can only
reduce each length. Hadamard applied in each embedding gives
$$
 |N(\det)|\le 2072584^{k+1}\le 2072584^8,\qquad
 p>2^{84}>2072584^4 .
$$
The required divisibility is impossible.
Rank cannot increase on reduction, since a characteristic-zero
zero minor vanishes identically in the cyclotomic ring.

The sixteen-site five-error case transfers immediately. A hypothetical
four-word family has a positive-dimensional syndrome kernel in the
reference algebraic closure. Equality of two representations forces
the syndrome into the span of at most one common column. A nonzero
multiple of that column can only be represented by sets containing
it, by independence on up to eight sites. Four five-sets meeting
only at that point would need seventeen sites. Thus any nonzero
element of this kernel gives four distinct words, which the
three-row check excludes.

### What if the supports merge?

Write $V_0$ for the kernel in the algebraic closure of the reference
field. Rank can only drop there, so $\dim V_0\ge\dim V$. Suppose a
counterexample to the bounds five, eleven or thirteen in the given
characteristic, proceeding by induction on $r$. Pad its actual
supports to size $r$. They have no common site, by deleting it
and using the preceding bound, starting with the bound four at $r=3$.

If two padded supports give the same message at a syndrome in $V_0$,
that syndrome belongs to the span of their intersection. If none
of these spans contains $V_0$, choose a vector of $V_0$ outside all
of them. This is possible over the infinite algebraic closure by
the finite union of proper subspaces lemma. The syndrome map is
surjective, giving a contradiction to the reference census.

Suppose instead $V_0\subseteq V_S$ for an intersection $S$,
$|S|\le r-3$. Take a nonzero vector there with actual support
$R\subseteq S$. If $|R|\le2$, the columns on $R\cup T$ are
independent for every padded $T$, so $R\subseteq T$ for all $T$,
contrary to the absence of a common site.

Only $r=6$, $R=S$, $|S|=3$ remains. Every $T$ meeting $S$ contains
it, again by independence. Some $T$ is disjoint. For each disjoint
$T$, $V_S\cap V_T$ is one-dimensional, given in the three
coordinates on $S$ by
$$
               \left(\frac1{Z'_S(a) C_T(a)}\right)_{a\in S}.
$$
This is the unique relation on nine sites. Thus $\dim V_0=1$,
and for every $a,b\in S$, $a\ne b$, the ratios $C_T(a)/C_T(b)$
are equal for all disjoint $T$.

These equalities lift. Rotate and swap the two sites to place
them at exponents $0,b$ with $1\le b\le8$. Common scaling cancels
in the ratio. The transfer script groups all $\binom{14}6=3003$
permitted six-sets by their reference-field ratio for each gap.
The eight numbers of groups are $565,914,565,654,565,914,565,242$.
For every group it verifies every cross product against the first
one in $\mathbb Z[z]/(z^8+1)$. Therefore all the lines just described
coincide in the given field too. Supports containing $S$ impose
no further restriction on that line. Since $1\le\dim V\le\dim V_0=1$,
the original syndrome must lie in the span of $S$. The two messages
giving that intersection were then identical, a contradiction.
This proves all three upper bounds.

## Passing to the prize and reproducing the calculation

For a positive interleaving width pack the coordinates using independent
indeterminates over the field. The scalar extension preserves equality
at each site and distinguishes all messages. The upper proof applies
over that field. Repeat a scalar witness in every row for the reverse
direction. Scaling the variable handles every coset.

At four errors the minimum distance nine gives uniqueness. At five
the three-row check gives at most three. For equality use the
four fibres $a,b,c,d$ of $x\mapsto x^4$. Take $H$ vanishing on three
of the four points over $d$. The three messages
$0,H(X)(X^4-a),((c-a)/(c-b))H(X)(X^4-b)$ have pairwise ties on
the first three fibres. Prescribe the ties there and zero over $d$.
At six errors the maximum is 13 by this proof. At seven the
[product-class maximum](punctured-product-lists.md) is 715 and at
eight the interpolation maximum is $\binom{16}8=12870$.
At nine, prescribing any seven sites already permits a full field's
worth of messages. These give every row of the table, including the
zero budget since a codeword is its own centre.

Run the following from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/sixteen_septics/transfer.py
c++ -O3 -std=c++17 scripts/probes/sixteen_septics/census.cpp -o /tmp/septic-census
/tmp/septic-census
python3 -B scripts/probes/punctured_product_lists.py
```

The C++ verifier uses unsigned 64-bit field arithmetic. Four products
before reduction fit because $4(p_0-1)^2<2^{64}$ for the reference
prime $p_0$. Site masks use sixteen bits. No numerical tolerances,
rank heuristics or random samples enter the certificate.
