# Twenty-one cubics at six agreements

Let \(z\) be a primitive sixteenth root in a field of characteristic
zero or prime characteristic \(p>2^{80}\). On any coset of the sixteen
roots, the maximum number of distinct polynomials of degree below four
agreeing with one received word in at least six positions is **21**.
The previous [triple-intersection bound](cubic-neighbors.md) gave the
interval from 21 to 43. All counts below allow any positive interleaving
width, with a column counted only when every row agrees.

The [lower example](six-cubic-agreements.md) is already known. The new
[Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/SixHitCubics.lean)
checks its exact hit sets in every characteristic admitting the grid.
For the upper bound Lean checks the
[three deletions and support size](../../../ArkLib/Research/ProximityGap/Frontier/SixHitDeletion.lean).
The reduction to a reference prime and the exhaustive search are
computer-assisted written mathematics. They remain outside the kernel.

## The first failing count

For any integer budget \(0\le B<q\) in a finite field of size \(q\)
and characteristic \(p>2^{96}\), the first error count at which the
maximum list exceeds \(B\) is given by the table. In particular it
applies to the prize budget \(B=\lfloor q/2^{128}\rfloor\). The rank
argument below gives weaker sufficient conditions using the prime
residue. The six-hit maximum itself needs only \(p>2^{80}\).

| Budget | First failing errors |
|---|---:|
| 0 | 0 |
| 1 | 7 |
| 2 through 3 | 8 |
| 4 through 7 | 9 |
| 8 through 20 | 10 |
| 21 through 272 | 11 |
| 273 through 1,819 | 12 |
| At least 1,820 | 13 |

The new result determines the boundary between budgets 20 and 21.
A positive first failure \(e\) means the good real radii stop strictly
below \(e/16\). At budget zero the closed ball at zero already fails.

Together with the [half-rate table](thirteen-septics.md) and the
[eighth-rate table](disjoint-lines.md), this gives the list answer at
all four prize rates on smooth sixteen-site grids in prime fields at
the prize tolerance. A positive budget forces the prime above every
characteristic cutoff used here. The same tables hold for any budget
below the field size in characteristic above \(2^{96}\). For constants
the first failure is \(16-\lfloor16/(B+1)\rfloor\) by disjointness of
the hit sets. The [calculator](../../../scripts/probes/probe_sixteen_list_thresholds.py)
evaluates the four answers from these results.

For completeness, two distinct words coincide at most three times.
Their minimum distance is thirteen, attained using a split cubic. Split
the thirteen disagreements as evenly as possible to get two words at
seven errors. Three words with nine hits need at least \(27-9=18\)
positions. Four words with eight hits exist by the
[quarter-rate construction](sixteen-all-rate-thresholds.md).
Five with eight hits would give at least 32 pairs of coincident marks
by balancing 40 marks over 16 sites. At most 30 pairs are possible.
The remaining adjacent counts are
[eight words with seven hits](seven-cubic-agreements.md),
[273 with five hits](five-cubic-agreements.md), and
\(\binom{16}4=1820\) with four hits. For the latter use the centre \(X^4\)
and interpolate on each four-set. With three hits there are already
\(q\) words through any three prescribed values.

## The field and the lower bound

Normalize the coset by substituting \(X\mapsto cX\). For an interleaved
word, pack the rows as coefficients of a polynomial in an indeterminate
and work over the corresponding rational function field. Equality then
means exact column equality. Conversely, repeat the scalar witness.

The lower witness uses the centre of the earlier construction multiplied
by two. The 21 cubics have coefficients in the basis
\(1,z,\ldots,z^7\). Evaluate each by Horner's rule, reducing by
\(z^8=-1\). The kernel checks 336 entries. The 126 hits form 21
different six-sets. Each of the other 210 differences has norm
\(2^j\) for \(0\le j\le16\). Multiply a polynomial by its value at the
negative argument and express the product in the squared argument.
Three such steps reduce to an integer. A zero of the original
difference would force that integer to vanish, impossible in odd
characteristic. This proves distinctness also after specialization.

## A smaller characteristic bound

The [five-row transfer](five-cubic-agreements.md#transferring-the-entire-pattern-of-agreements)
used the largest row height on a square minor. We keep the volume of the
four omitted columns as well. We also use only two short rows per
six-set when six or more marks are available.

For an odd prime \(p\) put \(b=|\langle p,-1\rangle|\) in the units
modulo 16. In residue order \(1,3,5,7,9,11,13,15\), the values of
\(b\) are \(2,8,8,4,4,8,8,2\). The six-hit answer and the analogous seven-hit bound hold if
\(p^b>2^{160}\). The complete table holds if \(p^b>2^{192}\).
Thus \(p>2^{80}\) and \(p>2^{96}\) respectively suffice without a
residue condition.

A five-set \(S\) is consistent with a cubic precisely when
\[
               \sum_{x\in S} w(x)/Z'_S(x)=0,\qquad
               Z_S(X)=\prod_{x\in S}(X-x).
\]
Work first with a complex primitive root \(z\). Clear each row
by the power of \(1-z\) from the earlier proof, namely the maximum
of \(\sum_{j\in S,\,j\ne i}\gcd(i-j,16)\) over exponents \(i\)
in the set. This gives integral coordinates and changes no test in
odd characteristic. For a row \(R\), call the product of its Euclidean
lengths in the eight complex embeddings its height. The
[original calculation](../../../scripts/probes/sixteen_cubics/heights.py)
checks the maximum 1,597,696 and primality of \(P=2^{128}-159\).
The [additional calculation](../../../scripts/probes/sixteen_cubics/six_patterns.py)
finds that every six-set contains two different five-sets of height
at most 255,748. Their two equations force agreement on the six-set,
since the two cubics through their marks coincide at four sites.

Take any collection of rows of height at most \(H\), with
\(H=1597696\) or \(255748\). Extend a basis of its row span to
twelve independent rows by adjoining some consecutive five-sets.
The twelve consecutive windows starting at 0 through 11 are
triangular on their first nonzero entries, and all have height 7,556.
All the rows kill the columns of the \(16\times4\) matrix \(V\)
whose row at \(x\) is \((1,x,x^2,x^3)\). This proves that the
extension is possible.

Write \(A\) for the resulting \(12\times16\) matrix and \(D\) for
its minor retaining the last twelve columns. Let \(\Delta\) be the
Vandermonde determinant of the first four rows of \(V\).
The complementary minors of \(A\) and \(V\) are proportional up to
the signs of the column permutations. Indeed, solving \(AV=0\) on
any invertible twelve-column minor gives a basis for the kernel by
placing the identity on the other four rows. Block elimination gives
the complementary-minor identity for that basis, and changing the
basis multiplies every four-row minor by the same determinant.
In particular \(D\ne0\).

In each embedding \(V^*V=16I_4\) by orthogonality of the four powers.
Cauchy--Binet on the two matrices and the proportionality give
\[
      |D|^2=\det(AA^*)\,|\Delta|^2/16^4.
\]
Here the star is conjugate transpose. The norm of a difference of
roots at gap \(j\) has absolute value \(2^{\gcd(j,16)}\) by the
dyadic cyclotomic polynomial. The six gaps among exponents 0 through
3 give \(|N(\Delta)|=2^8\). Multiplying Hadamard's inequality over the
eight embeddings now yields
\[
                0<|N(D)|\le 2^8 H^{12}/16^{16}=2^{-56}H^{12}.
\]

A rank drop of the original rows after reduction forces the augmented
twelve rows to be dependent. The same drop occurs at each primitive
root obtained by Frobenius or inversion. Indeed inversion multiplies
the uncleared entry at \(x\in S\) by \(x^3\prod_{y\in S}y\), so it
scales rows and columns by units. Clearing adds only row scalars.
Thus \(D\) vanishes at \(b\) distinct roots modulo \(p\). The matrix
of multiplication by \(D\) on the integral power basis becomes
diagonal in the evaluation basis over the algebraic closure. Its
nullity modulo \(p\) is at least \(b\), so Smith normal form gives
\(p^b\mid N(D)\). The height bounds contradict this under the
respective tests above. Rank cannot increase on reduction because
identically zero minors remain zero.

For the smaller bound impose the two selected equations per marked
six-set. For seven marks use the six-subsets of the marked set.
On a common five-set the resulting interpolants coincide. Thus all
marked incidences persist. To retain distinct words choose, for each
pair, a five-row on the union of their marks which is nonzero on
the original centre. Such a row exists since a cubic through four
marks is unique. Appending this row increases the rank in the
original field. The base rank has been preserved, so the same
increase holds in characteristic zero, even if the appended row is
taller. At the reference prime \(P\) the larger bound preserves
all ranks, including these appended ones. A vector in the common
kernel avoiding the finitely many extra hyperplanes exists since
there are fewer than \(P\) of them.

For the larger bound preserve all five-row tests directly. Each
four-set determines its cubic, and the vanishing five-rows determine
the other sites of agreement. This transfers the entire hit pattern,
as used by the five-hit calculation. The earlier seven-hit and
five-hit searches are on the same reference field.
In both versions one may first relabel exponents by \(j\mapsto aj+c\)
with \(a\) odd, by cyclotomic conjugacy and rotation. Thus the upper
calculation below can use \(z=5^{(P-1)/16}\) in \(\mathbb F_P\).

For the particular tolerance \(2^{-128}\) the table holds already
when \(p^b>2^{160}\). Indeed, for \(0<B<1820\) one has
\(2^{128}\le q<2^{139}\). Let \(f\) be the order of \(p\) modulo 16,
so \(b=f\) or \(2f\). Since \(f\) divides the extension degree,
either \(q\ge p^b\) or \(q=p^f\) and \(b=2f\). The first is impossible,
and in the second \(p^b=q^2\) satisfies the stronger test. Budget zero
and budgets at least 1,820 use only elementary interpolation.

## Three deletions

Suppose 22 different cubics have six or more hits. Mark exactly six
hits of each. Distinct marked sets meet in at most three sites.
On \(s\) sites supporting \(m\) marked sets, some site lies in at most
\(\lfloor 6m/s\rfloor\) of them. Delete it and keep as many complete
sets as needed. This gives a nested chain.

| Sites | Complete marked sets retained | Maximum loss at next deletion |
|---:|---:|---:|
| 16 | 22 | 8 |
| 15 | 14 | 5 |
| 14 | 9 | 3 |
| 13 | 6 |  |

The final six sets cover 11, 12 or 13 sites. In fact their site
degrees \(d_i\) sum to 36 and
\(\sum d_i^2\le36+2\binom62\cdot3=126\). On ten or fewer sites this
contradicts Cauchy--Schwarz. The search keeps their union only.
Unmarked sites can be restored anywhere as long as the later list
counts are attained. At every stage the search permits extra hits.

## Normalizing three words

Any three marked sets covering at most eleven positions contain
a pair meeting in three positions. Otherwise their union has size at
least \(18-6=12\). For such a pair write \(R\) for the three common
sites, \(A,B\) for their two private triples and \(U=R\cup A\cup B\).
Subtract the first word and divide by the nonzero leading coefficient
of the difference. The two words become \(0,Z_R\). The centre is now
fixed on all nine sites of \(U\).

On exponents use \(j\mapsto aj+b\bmod16\) for odd \(a\), and exchange the
two endpoints if necessary. The program keeps the least mask of \(R\)
and then the least unordered pair of masks for \(A,B\) under its
stabilizer. This gives **75,724** normalized pairs. Every cubic with four
or more hits in \(U\) is recovered by four-point interpolation. Retain
each at the lexicographically first four of its hits.

When the three marked sets cover eleven sites, the third word hits
four prescribed sites of \(U\) and fixes the symbols at two of the
seven exterior sites. Try every such word apart from the two endpoints,
and every pair of exterior sites. If its four hits in \(U\) are exact,
we may discard a choice when another pair in this marked triple has a
strictly smaller common-triple orbit. Choosing an initial pair of least
orbit always avoids this discard. If the third word has more than four
hits in \(U\), retain it without that comparison.

## Completing the six marked sets

At eleven fixed symbols every word that can reach six hits after
adding at most two positions is determined, since it has at least four
hits already. Sort the words into classes with four, five, and at least
six hits. The last class has size at most five in this scan. For a
twelve-site union, try symbols that make enough five-hit words advance.
For a thirteen-site union, try each pair of further sites.

* If a four-hit word advances, it prescribes both symbols. For its
  pair of values count all four-hit words prescribing the same pair
  and every five-hit word matching at least one value.
* Otherwise each new site belongs to a selected six-set and hence takes
  a value predicted by an old word with at least five hits. Try products
  of the two sets of values, again counting each word at most once.

The first operation uses buckets of 32-bit fingerprints as a filter.
For a feasible pair, consider the last four-hit word in its bucket
prescribing that pair. Every earlier contributor shares its fingerprint
at both sites. The sum of the two largest single-site five-hit vote
counts bounds the contribution of that class. The program also counts
earlier four-hit words sharing each pair of fingerprints and retests
the surviving choices with full field arithmetic. Hash collisions can
increase the number of trials. They cannot hide an equality.

To form the eleven-site table efficiently, keep all old interpolants
on \(U\). A new four-hit word using one extra site has exactly three
old hits. Its difference from a fixed interpolant through those three
is a scalar multiple of their monic locator, determined at the new
site. After joining the two extensions, the only missing four-hit
words use two old sites and both new sites. Use the same interpolation
rule on an old pair and the first new site. Omit a triple or pair
already covered by a word with more old hits. Every 4,096th table,
starting with the first, is compared with direct interpolation on all
330 four-sets. The check compares the three classes by their exact
five-tuples of predictions. Those tuples determine the cubics.


## When no three cover eleven

There is a short separate check of this case. Use thirteen columns,
padding the union with unused sites if necessary. A column records
which of the six marked sets contain the site. Add each new set by
choosing how many of the sites of each current column type to use.
Sites of one type can be permuted freely. Reject any intersection of
more than three sites and any triple with union eleven. The numbers
of patterns from zero through six sets are respectively
\[
                   1,\ 1,\ 4,\ 47,\ 865,\ 6046,\ 7910.
\]
Permuting the six rows leaves **24** representatives. The
[pattern check](../../../scripts/probes/sixteen_cubics/six_patterns.py)
expands their row permutations and compares the result exactly with
the set of 7,910 column multisets.

Each representative gives an ordering of its first three sets as
above. Eight representatives start on nine sites and sixteen on ten.
For a nine-site start, the third word needs six old marks. For a
ten-site start it needs five old marks and one new site. If it has
six old hits try every choice of five. This yields four nine-site
starts and 168,091 marked ten-site starts. On ten sites no more than
four words are possible among these starts. Indeed any six-hit word
there has five hits on the nine old sites. Try both endpoint orders
and every bijection within the membership classes of the three sets,
then inject the other used columns into the available positions.

Each of the last three words has six, four or three prescribed hits
on the starting sites. A six-hit prescription can be tested immediately.
Four determine the word. The words needing additional sites all
use a common new site, as checked for each pattern. Write \(Z\) for
the symbol there. For each old triple \(T\), choose an interpolant
\(g\) fitting it. The only possible word with that triple and the
new symbol at \(u\) is
\[
                   g(X)+(Z-g(u))Z_T(X)/Z_T(u).
\]
Thus every new value is affine in \(Z\). Enforce equality wherever
two prescriptions coincide. A nontrivial consistent linear system
determines a single centre. Check that all six words are distinct.

Exactly **96** placements leave \(Z\) free. They all use thirteen
sites. The five-row tests on those sites are affine in \(Z\). Retain
every root of a test that is not an identity. At other parameters the
generic hit sets are fixed. They give fewer than nine six-hit words.
At each possible fourteenth site also retain every isolated crossing
of the affine predictions of generic five-hit words. Grouping their
identical predictions never yields enough extra words for nine.
Only the retained parameters can therefore work. There are **38,064**
parameter tests over the 96 placements, counting repetitions between
placements. This handles every specialization of the free families.

## Restoring the deleted sites

The following rules apply to both searches. They keep all candidates
that can still meet the required counts of 9, 14 and 22. At intermediate
steps the search may keep more.

**Twelve known sites.** To reach nine words on fourteen sites, try
all pairs of new positions. For a centre that has fewer than nine,
a four-hit word needs both new values and a five-hit word needs one.
Try the former pairs and the products of the latter predictions.
If one position suffices alone, keep that one and process the resulting
thirteen sites with at least nine words. This also permits the second
symbol to be arbitrary. If the twelve sites already give nine words,
the search checks there are no more than nine. To reach fourteen on
fifteen sites one needs five new words. At most four can require all
three added sites, since their triples on the original twelve must be
disjoint. At least one new value is therefore determined by an old
four-hit or five-hit word. Try each such value.

**Thirteen known sites.** With fewer than nine words, a new site must
advance enough five-hit words to bring the count to nine. For the
fast search, these five-hit words had five, four or three hits on the
initial eleven. In the last case they use both new points. Interpolate
on the old triple and one of the two points, testing the other and
excluding any fourth old hit. With at least nine words already, the
calculation checks that the count is below fourteen and tries pairs
of sites to reach fourteen on fifteen sites. As above, if just one
new value suffices the other can be left arbitrary.

**Fourteen known sites.** Write \(a\) for the number with at least six
hits. If neither remaining site can individually bring the number to
fourteen, discard the centre. Otherwise use the exact two-site count.
For possible symbols \(v,w\) at the two sites this is
\[
            a + N_1(v)+N_2(w) - N_5(v,w) + N_4(v,w).
\]
Here \(N_i\) for \(i=1,2\) counts five-hit words predicting that
value at the indicated site. For \(j=4,5\), \(N_j(v,w)\) counts
exactly \(j\)-hit words predicting the pair. Try all pairs from
four-hit words, the Cartesian product of the two marginal prediction
sets, and the single marginal maxima. Every other choice contributes
no pair bonus and at most one nonzero marginal.

**Fifteen known sites.** A single histogram of the predictions of the
five-hit words gives the exact possible increase. Thus in every branch
a genuine list of 22 would reach a terminal test that counts at least
22 words.

The search can discard duplicate partial centres. Within each normalized
pair the nine starting values are fixed. The key consists of the active
site mask and the full field values at active exterior sites. It does
not depend on which earlier marks produced them.

## Checks and reproduction

The [enumerator](../../../scripts/probes/sixteen_cubics/six_exact.cpp)
uses unsigned 128-bit field elements. The products are reduced using
\(2^{128}=159\bmod P\). An arithmetic control compares 4,096 products
with repeated doubling, including inputs close to \(P\). The integer
counters, projections and final values use no floating-point
comparisons.

These are the combined counts from the two parts of the eleven-site
scan. They count trials after the stated normalizations. Different
starting pairs can lead to the same final list.

| Stage | Count |
|---|---:|
| Normalized starting pairs | 75,724 |
| Eleven sites with three six-hit words | 86,260,859 |
| Eleven sites with four six-hit words | 344,892 |
| Eleven sites with five six-hit words | 2,386 |
| Twelve-site centres reaching six words | 55,531 |
| New thirteen-site centres reaching six words | 52,377,222 |
| Fourteen-site centres reaching nine words | 1,729,183 |
| Fourteen-site centres requiring the final pair calculation | 27,205 |
| Direct fifteen-site calculations | 13,573 |

The twelve-site maximum in these extensions was eight. Among the
thirteen-site extensions the maximum was ten. The final pair and
single-site tests gave a peak of 21. In the separate template run,
99 fourteen-site centres and seven direct fifteen-site cases reached
the corresponding tests. The peak was 19. Hence the chain required by
22 words does not exist.

Run from the repository root with Python 3.12 and a C++20 compiler
supporting unsigned 128-bit arithmetic. Keep assertions enabled.

~~~sh
dir=scripts/probes/sixteen_cubics
python3 -B scripts/probes/probe_sixteen_list_thresholds.py --budget 21
python3 -B "$dir/heights.py"
python3 -B "$dir/six.py"
python3 -B "$dir/six_patterns.py"
c++ -std=c++20 -O3 -Wall -Wextra -Werror "$dir/six_exact.cpp" -o /tmp/six_exact
/tmp/six_exact --templates
/tmp/six_exact
~~~

The final command can instead be split into two disjoint runs with
`--part 2 0` and `--part 2 1`. The residue selects the zero-based index
of the normalized pair modulo the number of parts. Both runs are
needed. The separate template run is always needed.
