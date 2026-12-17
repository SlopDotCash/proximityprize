# How many different answers can six labels force?

## A lower bound on the information needed by the last hit

In the [one-site extension](list-separated-marks.md), 33 selected
labels have a prescribed product. Each set $T$ predicts a value at
the unused label $-1$ through
$$
                    L_T(-1)=\prod_{y\in T}(-1-y).
$$
A bound on the largest multiplicity of a prediction is a powerful
way to study an arbitrary subfamily. Here we need just the number
of distinct predictions across a full product class. There is a
shorter route. Move six labels and choose all the others afterward.
Compare the energy of the six moving factors to the distance two
of their products must have if they coincide over the prime field.

**Theorem.** For every prime $p>2^{254}$ with $256\mid p-1$,
every $c\in\mu_{256}$, and $S=\mu_{256}\setminus\{1,-1\}$, the
33-subsets $T\subset S$ of product $c$ containing no antipodal
pair give at least **9388744** different values of $L_T(-1)$.
One can choose 221 independent interpolation checks among the
sets with pairwise distinct predictions. Together these results
give an exact threshold of **$2^{22}+1$ rows** for an obstruction
chosen before assigning query sites in the construction of §4.

This threshold concerns a finite compatibility problem inside
the grand challenge. It is not the first failing error count.

## 1. Euclidean distance between two complex lifts

Let $\xi$ be a primitive complex 256th root and choose a primitive
256th root $\eta$ in the field. Write $\alpha$ in the integer
basis $1,\xi,\ldots,\xi^{127}$, reducing by $X^{128}+1$. Define
$E(\alpha)$ as the sum of squares of these integer coordinates.
By orthogonality at the 128 odd powers of $\xi$ this is the mean
of the squared absolute values under all odd embeddings.

A set $A$ of exponents, of either parity, gives
$$
            \alpha_A=\prod_{a\in A}(1+\xi^a).
$$
Group these sets by their exponent sum modulo 256 and the field
value of the product at $\eta$. In a single group the difference
of two products also vanishes at $\eta^{-1}$, since inverting
all roots multiplies by the same factor. Hence
$$
              \alpha_A\ne\alpha_B
         \quad\Longrightarrow\quad E(\alpha_A-\alpha_B)>244.
                                                               \tag{1}
$$
This is the [negacyclic determinant argument](list-octet-moments.md#1-a-congruence-buys-separation)
with $D=128$ and the two distinct roots $\eta,\eta^{-1}$.
It uses $244^{32}<2^{254}$.

### Exact complex coincidences

The magnitudes $|1+\xi^a|$ for odd $a$ up to sign have no
nontrivial multiplicative relation whose exponents sum to zero.
Here is a proof specific to this power of two.

The 64 classes are indexed by $5^j$ modulo sign. Indeed
$5^d\equiv1+4d\bmod 8d$ for powers of two $d$, by repeated
squaring. Thus 5 has order 64 modulo 256 and its powers are the
units congruent to 1 modulo four. A rational relation among the
log magnitudes can be cleared of denominators and squared to
give an algebraic identity on $(1+\xi^a)(1+\xi^{-a})$.
All its cyclic shifts are therefore relations by Galois conjugacy.

Identify a coefficient vector with its polynomial in
$\mathbb Q[Z]/(Z^{64}-1)$. The rational space of relations
with coefficient sum zero is invariant under multiplication
by $Z$. If nonzero it contains one entire factor summand
for $Z^d+1$ with $d\mid32$, by the Chinese remainder theorem
and irreducibility of these factors. The summand for $Z-1$
is excluded by the zero sum. In particular the following
polynomial, zero on all the other factors, is a relation:
$$
              (1-Z^d)\sum_{j=0}^{32/d-1}Z^{2dj}.
$$
The two groups of exponents in the corresponding products are
exactly the classes 1 and $1+4d$ modulo $8d$. This follows from
the displayed congruence for $5^d$ and the order of $5^{2d}$.
Writing $m=32/d$, their products in absolute value are
$|1-(-\xi)^m|$ and $|1+(-\xi)^m|$. They differ because
$\xi^m$ has order at least eight. This contradiction proves
the assertion. The replay also gives an independent finite
logarithm check with the sign convention for the plus chords.

## 2. A count with six free factors

Partition the odd exponents into 32 four-element classes
$\{a,-a,128+a,128-a\}$. Avoid the class of 1. Take one exponent
from each of six distinct remaining classes. This gives
$$
                  N=\binom{31}{6}4^6=3015806976
$$
sets. All sums are even, so there are at most 128 exponent sums.
The mean energy is **exactly 64**. Under every odd embedding and
in each class the choice between opposite signs of the complex
root has mean squared factor
$(|1+z|^2+|1-z|^2)/2=2$. The six choices are independent.

First discard repeats of the exact complex product. By the
independence proof, an exact coincidence requires the same
inversion classes. Inverting the entries indexed by $J$ multiplies
the product by $\xi^{-\sum_{j\in J}a_j}$. Thus that sum must be
zero modulo 256. The number of inverted entries must be even,
and two are impossible since the four-element classes are distinct.
There remain 15 possible four-sets and one six-set.

For uniformly ordered choices expose all but one of the entries
of a proposed nonempty flip, exposing all entries outside it too.
The last exponent has $4(31-5)=104$ equally likely possibilities
and at most one succeeds. Consequently the number of ordered
nontrivial exact collisions is at most $16N/104=2N/13$.
Removing repeats loses at most half this number, since a class
of size $a$ loses $a-1\le a(a-1)/2$. Retain at least $12N/13$
different complex products of total energy at most $64N$.
An exact product also determines the sum modulo 256 by comparing
it to its conjugate, so discarding duplicates is harmless.

If a joint group from §1 now contains $m$ retained products of
total energy $E$, the centroid identity and (1) give
$$
              244m(m-1)\le2mE,\qquad m-1\le E/122 .
$$
Thus the number of occupied groups is at least
$(12/13-64/122)N$. For some even sum there are at least
$$
       \left\lceil\frac{N}{128}\left(\frac{12}{13}
                         -\frac{64}{122}\right)\right\rceil
                 =9388744
$$
different field values. This proof does not require that any
particular product have small energy.

### Padding to every product

Fix this one even sum. To obtain any target product, add 27
common exponents with the required remaining sum. Use exponent
1 if and only if the remaining sum is odd. Its four-element
class was reserved. Use 24 or 25 arbitrary nonzero even exponents
distinct modulo 128 and avoiding residue zero. At least 76
available even exponents remain. At least $2\cdot76-128=24$
ordered choices give a pair of any prescribed even sum, and
at most four are equal or antipodal. Add a legal pair. No padding
factors vanish. The predictions are multiplied by one common
nonzero scalar including the sign change. This proves the first
assertion.

## 3. A basis whose predictions are all different

We use two different kinds of structure. The six labels in §2
supply many values without telling us much about the span of the
checks. Three labels supply fewer values, but we can move them in
an order that guarantees independence.

Call a triple of exponents legal if it avoids 0 and 128 and its
entries are distinct modulo 128. **For any fixed odd sum $D$
modulo 256, different legal triples have different products
$\prod(1+\eta^a)$.** Indeed, subtract the two lifted products.
The constant and cubic terms cancel. The reduced difference has
coefficient absolute sum at most 12, hence energy at most 144.
By (1), equality over the field implies exact complex equality.

The six middle exponents are $a,D-a$ for each of the three $a$.
They have no antipodal cancellation. Within the original triple
or its reflection this follows from legality. Across the two
triples, $a=D-b+128$ forces the third exponent to be 128 if
$a\ne b$, and forces $2a=D+128$ otherwise, impossible by parity.
Thus the signed coefficients uniquely encode the six exponents
with multiplicities. The reflection $a\mapsto D-a$ is fixed-point
free and a legal triple takes at most one entry from each orbit,
since otherwise its third entry is zero. Equal products can
therefore only reflect a subset of entries. Reflecting one or
three changes parity. Reflecting two while preserving the sum
forces twice the remaining entry to be zero, also impossible.

### A core and a succession of triples

Write $c=\eta^C$. Choose 30 exponents $A$ of sum $C-189$,
fifteen from each of $[3,22]$ and $[-23,-5]$, allowing a final
change by 128 on one exponent. The sums before the change cover
a consecutive interval of width $75+60=135$. Indeed start with
the smallest fifteen in each interval and increase the entries
one at a time, beginning at the right. This suffices modulo 128,
and the change puts the sum right modulo 256. The two intervals
have disjoint nonzero residues modulo 128.

Remove 0, 128, the core and its antipodes. Call the 194 remaining
exponents $R$. Use coordinates shifted by 63, so a triple of
shifted sum zero has actual sum 189. The entire interval of
shifts $[-40,40]$ is available, as are both signs of 67 and 91.
Take the core and shifts $0,1,2$ as 33 free labels.

Each check consists of the core with a legal triple. We use a
triple with two known labels to introduce one new label.

* Begin with $(-1,0,1),(-2,0,2),(-3,1,2),(3,0,-3)$ in shifted
  coordinates. Then introduce both signs of $n=4,\ldots,40$
  using the opposite signs of $1,n-1$.
* For each remaining available shift $\pm n$, use the opposite
  signs of the summands below. Use shift 128 just once.
$$
 n=\begin{cases}
  40+(n-40)&41\le n\le79,\\
  67+(n-67)&80\le n\le107,\\
  91+(n-91)&108\le n\le128.
 \end{cases}
$$

All summands are already known when used. For the first range
the positive sums $n+40,2n-40$ are below 128. In the last two
ranges $n+67$ or $n+91$ lies strictly between 128 and 256 and
$2n-67$ or $2n-91$ is odd. Thus the new shift is distinct modulo
128 from both old shifts. The two old shifts are also distinct
modulo 128. The initial steps satisfy the same test directly.

This gives $194-3=191$ checks with distinct predictions by the
triple result. Each introduces a coordinate with nonzero coefficient
in the interpolation check, so the checks are independent.

For each $a\in A$, replace just this $a$ by its antipode and
use a triple in $R$ of sum 61. This compensates the change by
128. Once the first member $b$ is fixed there are at least
$194-62$ ordered pairs with the required remaining sum, by
reflection. Remove at most two possibilities for each of the two
positions equal or opposite to $b$, and at most four for equal
or opposite partners. At least
$$
                     194(194-62-2-2-4)/6>221
$$
legal triples remain after forgetting order. Their predictions
for this modified core are distinct by the odd-sum result.
Avoid all predictions used so far. Each new check introduces
one more coordinate, the antipode of $a$. This finishes the
221 independent checks. The first two have 31 common labels.

## 4. How many rows force a contradiction?

Let $h=2^{22}$ and suppose $256h\mid p-1$. Use the physical
marks of the [one-site extension](list-separated-marks.md#2-adding-one-site).
A row selects 33 complete fibres, the same $h-1$ sites above
1 and a single site above $-1$. We choose the rows first.
Then someone trying to realize them is free to choose each
last site, all received symbols, any positive interleaving width
and distinct messages of degree below $32h$.

Any collection of at most $h$ different rows of one product can
be realized. Assign different last sites, use the messages in
[the old construction](list-separated-marks.md#1-choosing-the-family)
and change the received symbols just at those sites.

Conversely, start with the 221 checks of §3. Extend to $h+1$
rows of pairwise distinct predictions using §2. On the 254
labels the kernel of these checks has dimension 33 and contains
all functions $g(y)+\lambda(y^{32}-c/y)$ with $\deg g<32$.
These functions already have dimension 33. Applying this separately
to every coefficient on each physical fibre gives
$$
 F_T(X)=G(X)+D(X)g_T(X^h),\quad \deg D<h,\qquad
 g_T(Y)=(Y^{33}-c-L_T(Y))/Y.
$$
Here $G,D$ are common vector polynomials. The
[coefficient argument](list-separated-marks.md#4-lifting-the-checks-to-the-physical-word)
also shows that the first two checks force
$D=\lambda(X^h-1)/(X-1)$ with nonzero vector $\lambda$.
So two rows using the same last site must have identical
$L_T(-1)$. There are only $h$ sites. This proves the exact
minimum of $h+1$ rows, for every product.

The order of the choices matters. **After** the sites have been
assigned, the 221 checks and just two conflicting rows witness
the contradiction. This gives an upper bound of 223 for the
size of a witness seen after the assignment. On the full class
allowing one antipodal pair, [a further argument](list-five-rows.md)
reduces this upper bound to **five**. The earlier lower
bound of $h+1$ concerns an obstruction fixed before any assignment.

## 5. Proof boundary

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListSixChords.lean)
checks the energy bound within a group given separation,
deduplication, the counting inequality and the parity and sum
obstructions to reflections. The cyclotomic argument, the rank
construction and the physical conclusion are written proofs.

[The replay](../../../scripts/probes/probe_list_six_chords.py)
checks the inequalities with rational arithmetic, padding for
every target sum, and the reduced lifts for all 10416 legal
triples at each of sums 189 and 61. It constructs the 221 checks
for each of the 256 products and checks the predictions at the
BLS prime. The uniform argument uses (1) in place of that single
field computation. There is no inference of a bound for arbitrary
agreement sets from the number of predictions in a full class.
