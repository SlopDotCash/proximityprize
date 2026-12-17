# Cubic MCA by closing common pairs

**At most 59 projective bad labels** occur at eight errors on any
injective grid of sixteen sites, in every field and at every positive
finite width, for degree below four. This improves the uniform 66 and
guarded 65 in [cubic anchor shortening](cubic-anchor-shortening.md).
The [29-label lower bound](sixteen-cubic-double-extra.md) still applies
under its stated hypotheses. This is a written proof with a finite
incidence check. It does not give an exact maximum or a production
endpoint.

The [saturated example](saturated-cubic-pair.md) attains the local bound
of 15. The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/CubicPairClosure.lean)
proves pair closure for projective labels and arbitrary width, and the
incompatibility of the two remaining triples with a saturated four-line.
The same file derives the weak bound of 60 and the design at equality
from the local extension bounds. The [design exclusion](cubic-design.md),
deletion reductions, rich-head argument and finite searches remain
written or computational.

Use the definitions and shortening lemma of
[§§1–2 of cubic anchor shortening](cubic-anchor-shortening.md#1-exact-shortening).
Retain one full support per distinct projective label. Call a family
weak if every four-site head used by its supports has full joint core
of size at most six. Shortening a weak family at a pair $C$ gives
$x_C$ rows of size at least six on fourteen sites. Call size six short
here, corresponding to eight before shortening.

## Pair closure

Any two sites of a row determine an affine pair of interpolants. Its
full joint core, called a line, has size two, three or four. If two rows
share two sites, their intersection equals this entire line. Indeed
the two projective labels are independent, and each decoder is determined
by two hits. Thus **three rows sharing two sites have identical pairwise
intersections**. We use full supports throughout. Arbitrarily truncating
a support would lose this implication.

We prove four local facts.

1. $x_C\le15$.
2. With fifteen rows and no four-line there are either zero, four or
   eight long rows, all of size seven. In the all-short case exactly
   sixteen three-site lines occur as intersections, each used by three
   rows. At each site the number of these lines through it equals the
   number of rows through it minus three.
3. With fifteen short rows and exactly one four-line $B$, the five
   sections through $B$ leave ten rows making exactly eight hits in $B$
   in total.
4. With fifteen rows, if one is long then at least two are long.

### Two four-lines

Use the longest-line deletion table of
[§2](cubic-anchor-shortening.md#2-pair-restrictions-of-any-weak-subfamily).
A four-line with five rows is saturated. Each such row has exactly two
fresh sites, and these pairs partition all ten sites outside the line.
A saturated four-line $B$ cannot meet another four-line. Otherwise the
section covering one of the other line's three sites off $B$ contains
all three, a contradiction.

Suppose deletion of $B$ and another four-line $A$ leaves six rows.
They need four hits each on six remaining sites. The table forces a
triple $L$ used by three of them, then the complementary triple $M$
used by the other three. Indeed the size-two branch permits only five
and the size-four branch only five. Through $L$ the three rows must
each hit a different site of $M$ by disjointness of fresh hits. Each
therefore uses one site of $A$ and one of $B$. The same holds with
$L,M$ exchanged. Neither triple can extend to a four-line touching $B$.

The three $L$ users have distinct hits on $B$. Two users sharing a hit
there would force their line to extend to that site. The three $M$ users
likewise have distinct hits on $B$. Their sets of three hits overlap in
at least two sites. For any such $b$, let the corresponding two rows
use $L+m$ and $M+\ell$, respectively, with $m\in M$ and $\ell\in L$.
They share $b,\ell,m$. The section through $B$ covering $\ell$ must
also hit $m$ by pair closure at $b,\ell$. Distinct shared $b$ give
distinct fresh pairs joining $L$ to $M$. This is impossible since four
of the five fresh pairs already meet $A$. A pair containing two sites
of $A$ would force all of $A$ into one section through $B$.

This excludes both $5+5+6$ and $5+4+6$. In particular the table rules
out sixteen rows whenever a four-line exists. At fifteen rows at least
one four-line must be saturated if any four-line occurs. Indeed with
no saturation the first costs at most four and the remaining ten
sites cost at most ten. If a saturated line and another four-line occur
at fifteen, both must be saturated by the exclusion just proved.

### No four-line

Each pair belongs to at most three rows by disjoint fresh hits. Each
site belongs to at most $\lfloor13\cdot3/5\rfloor=7$ rows. Hence there
are at most sixteen rows. At sixteen or fifteen rows, some site $z$
has seven users. At sixteen the sum of excess lengths over six is at
most $14\cdot7-16\cdot6=2$.

Shorten once more at $z$. Group the other thirteen sites by equality
of their shortened row pairs. A used class has weight one or two, is
used whole by each of its users, and belongs to at most three rows.
Count unused sites as individual classes with zero users. Two users of
$z$ share at most one class, since two constant decoders in
independent directions determine a unique pair of values.

The following enumeration uses only necessary conditions. Write $D,S$
for the lists of multiplicities of the double and single classes. Take
nondecreasing lists with entries in $1,2,3$ and $0,1,2,3$ respectively
and $2|D|+|S|=13$. Require
$$
 0\le e=2\sum D+\sum S-35\le4,\qquad
 \sum D\le14+e,\qquad
 \sum_{r\in D\cup S}\binom r2\le21
$$
where the union counts repetitions. The seven rows have at most
$13\cdot3=39$ hits off $z$. A row with $5+a$ hits after this
last shortening contains at most $2+a$ doubles. This explains the
middle test.

For each of the sixteen surviving histograms assign the classes to
subsets of the seven rows of their indicated sizes. Reject a repeated
row pair between classes and require each row to receive weight at
least five. Fix the first class by permuting rows. Within each type
use nondecreasing subset indices, allowing repeated singleton users.
Quotient by all permutations of the seven rows, comparing the actual
multisets of weighted user subsets. There are five, two, two, zero
and one possibilities for $e=0,1,2,3,4$ respectively.

Restore $z$ and expand each double into two sites. For $e\le2$ try to
add nine rows avoiding $z$, each of size from six through $8-e$, taking at most
one site of any double since two would force $z$. Require pairwise
intersections of size at most three and the three-row closure test
above. No completion exists.

For all ten representatives try instead to add eight rows of any size
from six through $13-|D|$ under the same intersection and double-class
rules. This covers every possible length, since each double forbids
one site. Every surviving row has size six or seven. The table counts
the completions. Each intersection of size three lies in exactly three
rows.

| Size-seven rows | Distinct three-site intersections | Completions |
| ---: | ---: | ---: |
| 0 | 16 | 264 |
| 4 | 22 | 24 |
| 8 | 28 | 16 |

In all 264 short completions the verifier also checks each of the fourteen
sites. If it occurs in $d$ rows, exactly $d-3$ distinct three-site
intersections contain it. This proves the first two local facts.

### A single four-line at fifteen rows

The four-line $B$ is saturated. After deletion its ten outsiders need
at least five sites each. A residual size-two maximum would allow only
nine rows. Thus a largest residual line is a triple $T$ and the table
forces three users of $T$ and seven further rows. Through $T$ the
three users have disjoint fresh sets of size at least three and hit
at most one site each of $B$. Among the seven sites outside $B\cup T$
they use disjoint sets of sizes $(2,2,2)$ or $(2,2,3)$. Each user of
two exterior sites must hit $B$. The user of three exterior sites may
hit $B$ or miss it. These three patterns fix the rows up to permutations.

No fresh pair of $B$ can contain two members of $T$. Choose three
partners outside $B\cup T$ for the three sites of $T$, in order up to
permuting $T$, and pair the other four sites in any of three ways.
Together the three cases give $3\binom73\cdot3=315$ starting patterns.
Add seven rows of sizes six through nine taking at most one site from
each of $B,T$. Again check three-row closure. Only the five fixed users
of $B$ may share four sites. There are 588 all-short completions, each
with eight hits on $B$ by the ten outsiders. The other 72 completions
have two size-seven rows and thirteen short rows, with ten outsider
hits on $B$. This proves the third fact.

### Multiple four-lines at fifteen rows

All four-lines are saturated and disjoint, with disjoint groups of
five short users. Three lines already account for fifteen short rows.
With exactly two lines $B,A$, write $U$ for the remaining six sites.
Each fresh pairing of one line matches the four sites of the other
to distinct sites of $U$, leaving one pair internal to $U$. Fix the
pairing of $B$ by renaming sites. Up to permuting $U$ and relabeling
$A,B$ internally, the pairing of $A$ is determined by the intersection
size of the two internal pairs. Indeed after fixing the internal pairs
one can name each site in each line by its partner in $U$.

For intersection sizes two, one and zero respectively, the verifier
finds zero, 21 and zero completions. It adds five rows of size six
through eight with at most one site of each line, checking closure and
allowing only the two known groups to share four sites. Every completion
is short. Together with the other cases this proves the fourth fact.

The counts above concern incidence patterns, without any claim that
they can be realized by polynomials. All three searches enumerate new
rows in decreasing index order. After selecting a row, keep only
candidates compatible with it and satisfying
closure with it and every earlier row. Thus each new triple is tested
when its final two rows are compared. A branch with fewer candidates
than the remaining number required can be discarded.

## Extending a full pair to one anchor

Call a pair full if it has fifteen users. Fix such a pair $a,b$. We
will bound **all** users of $a$, including those missing $b$. Neither
the fixed rows nor the new ones are truncated. Call a seven-site
subset of the remaining fourteen sites admissible if it meets each
fixed row in at most three sites.

The finite check gives the following bounds.

* At most fifteen additional rows can use $a$ without $b$.
* If the fixed rows are all short or an admissible set exists, at
  most thirteen can do so.
* Two admissible sets cannot have intersection size two.

### Completing the list of fixed rows

It remains to enumerate the case of three saturated four-lines
$A,B,C$. This is the maximum since the lines are disjoint. There
are two free sites outside these three lines. Each fresh pairing for
$A$ uses at most one member of $B$ and one of $C$ in each pair.
It therefore either pairs $B$ bijectively with $C$ and pairs the free
sites together, or pairs three sites of $B$ with three of $C$ and
matches the two remaining sites to different free sites. Name the
sites of $B,C$ and the free sites to fix one representative of each
type. The sites of $A$ are still interchangeable. In the pairing for
$B$, name them by the order of their partners. This gives one choice
if the free sites pair together, or $4\cdot2$ choices by picking the
member of $C$ matched to a free site and its partner. For the pairing
of $C$ allow all $4!\cdot9$ possibilities. Equivalently take any
bijection from $A$ to $B$ and optionally break one of its four pairs
to match the two sites to the free sites in either order. Of these
$2\cdot9\cdot216=3888$ seeds, fifteen pass three-row closure.

For each number of four-lines collect all the completions, including
the ones with long rows. Identify configurations only by a bijection
of the fourteen sites carrying one multiset of rows onto the other.
For speed we first compare the multisets of pairwise intersection
sizes recorded at each row. When these agree, assign the image of
one site at a time, rejecting a partial assignment if the multisets
of restrictions to the assigned sites differ. The final test on all
fourteen sites is an exact check of the permutation. This preserves
all admissible sets and all possible extensions.

| Four-lines | Completions before this identification | Orbits | Orbits admitting a seven-set | Candidate counts, one per orbit |
| ---: | ---: | ---: | ---: | --- |
| 0 | 304 | 9 | 0 | 71, 214, 405, 405, 405, 405, 420, 420, 597 |
| 1 | 660 | 10 | 2 | 409, 411, 430, 482, 482, 569, 623, 623, 697, 1043 |
| 2 | 21 | 3 | 3 | 632, 636, 636 |
| 3 | 15 | 4 | 3 | 666, 765, 765, 867 |

### Testing the extensions

For each representative test all $\binom{14}7$ seven-sets for
admissibility and all pairs of admissible sets for the forbidden
intersection. Denote the fifteen fixed rows on fourteen sites by $R$,
so their original supports are $\{a,b\}\cup R$. A new support through
$a$ but missing $b$ is $\{a\}\cup S$ with $7\le|S|\le14$. Include
$S$ as a candidate exactly when

* $|S\cap R|\le5$ for every fixed row, and
* $|S\cap R\cap R'|\le2$ for every two distinct fixed rows.

The first condition follows because any two supports meet in at
most six sites. For the second, three shared sites in addition to
$a$ give four common sites. The three labels then use the same
joint cubic head, so their three pairwise intersections coincide.
The two fixed rows also contain $b$, forcing the new row to contain
it. This is impossible.

Connect two candidates $S,T$ if $|S\cap T|\le5$ and for every fixed
row $R$ with $|R\cap S\cap T|\ge3$ one has
$$
 R\cap S=R\cap T=S\cap T.
$$
This again follows by restoring $a$ and applying four-site closure.
The new rows must form a clique. The test does not need closure
among three new rows or any assumption that a surviving clique has
a realization over a field.

For reproducibility, at a node seeking $k$ vertices, return success
at zero and fail if fewer than $k$ remain. Color the candidates
greedily in independent sets. To form a color, take the least
remaining index, then the least still available nonneighbor of all
vertices already given that color, continuing until none is available.
List vertices in color order. Process this list backwards. When
considering a vertex of color $j$, all remaining vertices are in a
prefix colored with at most $j$ colors. Stop with failure if $j<k$.
Otherwise try including the vertex and seeking $k-1$ among its
neighbors earlier in the list. On failure discard that vertex and
continue. Each clique has a last vertex in this order, so the search
is exhaustive. The 22 all-short orbits include all eight orbits with
an admissible set. The search fails at $k=14$ on the 22 and at
$k=16$ on the four remaining orbits. The new rows may have any of
the allowed lengths in either search.

## Weak bound of 60

At a site incident to a full pair, there are at most $15+15=30$
users by the extension check. At any other site, count pairs with
the fifteen remaining sites. Each costs at most fourteen and each
support needs at least seven, again giving at most thirty users.
The number of weak labels is thus at most
$\lfloor16\cdot30/8\rfloor=60$.

At equality all sixty supports are short and every site has degree
thirty. A full pair would then allow at most $15+13=28$ users at
each endpoint. Thus all pairs cost at most fourteen, and the sum
at each site is $30\cdot7=15\cdot14$. Each pair costs exactly
fourteen. This is a $2$-$(16,8,14)$ design.

## Additional checks by counting pairs

These give independent checks of intermediate bounds without the
clique calculation.

### Excluding site degree 32



We show that each site belongs to at most 31 supports in any weak
family. Call a pair full if it has multiplicity fifteen and deficient
otherwise. At any site $a$, summing pair multiplicities gives at most
$15\cdot15=225$, and every support through $a$ contributes at least
seven. Hence the degree of $a$ is at most 32.

Suppose $a$ has degree 32. There can be at most one long support
through $a$ because $225-32\cdot7=1$. Such a support would use the
entire spare unit, so every pair through $a$ would be full. Choose a
pair in this support through $a$. By the fourth local fact there must
be a second long support through that pair, a contradiction. Thus
every support through $a$ is short and the sum at $a$ equals 224.
Exactly one pair through $a$ is deficient, with multiplicity fourteen.
Write $b$ for its other endpoint.

**No six-core used by the family contains $a$.** Suppose $K$ is such
a core. It contains a full pair through $a$, so the four-line obtained
by shortening there is saturated. Among the other 27 supports through
$a$, let $n$ count those meeting $K$ in three sites. None can meet
$K$ in more than three, since four hits would force a section of $K$.
Put $d=1$ if $b\in K$ and $d=0$ otherwise. Summing hits in
$K\setminus\{a\}$ by these 27 outsiders gives $5(15-5)-d=50-d$,
so $n\ge23-d$.

For each of the five pairs $C$ in $K$ through $a$, count the outsiders
through $C$ using a third site of $K$. A deficient pair costs at most
nine since five of its fourteen users belong to $K$. A full pair with
no other six-core costs eight by the third local fact. If another
six-core contains that full pair, it too is saturated. Its five
fresh pairs after shortening cover $K\setminus C$ exactly once,
accounting for four third hits. At most five outsiders remain, so the
cost is at most nine. If $h$ counts full pairs through $a$ in $K$
shared with another six-core, this gives
$$
 46-2d\le 2n\le40+d+h,\qquad h\le5-d.
$$
Thus $d=1$ and $h\ge3$. Every such six-core through $a$ must therefore
contain $b$. Two sharing a full pair through $a$ would share $b$ as
well, contradicting disjointness of their saturated four-lines after
shortening at that pair.

**The remaining case is impossible by divisibility.** For any triple
$T$ containing $a$, at least one of its two pairs through $a$ is full. Shorten
at that pair. There is no four-line since no used six-core contains
$a$. Write $x_T$ for the number of supports containing $T$. The third
site belongs to $x_T$ rows, so the verified incidence identity gives
exactly $x_T-3$ distinct three-site intersections through it. These
are in bijection with five-cores containing $T$ and used by at least
two supports. Each intersection lifts to their full joint core, and
any two users of such a core give it back as their intersection.

Sum over the triples through $a$. Every support through $a$ contributes
$\binom72$ triples, while every counted five-core through $a$ contributes
$\binom42$ triples. Thus the number
$$
 \sum_{T\ni a}(x_T-3)=32\binom72-3\binom{15}2=357
$$
must be divisible by six, which it is not. Hence the site degree is
at most 31. Counting all incidences gives the **weak bound**
$\lfloor16\cdot31/8\rfloor=62$.

### Excluding 64 weak labels

The pair bound gives at most $\lfloor120\cdot15/28\rfloor=64$ labels.
Suppose there are 64. Each site is in at most
$\lfloor15\cdot15/7\rfloor=32$ supports. Since $16\cdot32=64\cdot8$,
every support is short and every site has degree 32. Summing pair
multiplicities at that site gives $32\cdot7=224$, just one below
$15\cdot15$. Consequently the pairs of multiplicity fourteen form a
perfect matching. Call these eight pairs deficient and the rest full.

Suppose a six-core $K$ has five users. It has at most ten other such
cores by the [twelve-core exclusion](sixteen-cubic-coupled-gram.md#4-twelve-critical-six-cores-are-impossible).
Let $d\le3$ be the number of deficient pairs in $K$. Among the 59
other supports let $n_j$ count those meeting $K$ in $j$ sites, $0\le j\le3$.
The site and pair counts give
$$
 \sum j n_j=6(32-5)=162,\qquad
 \sum\binom j2 n_j=15(15-5)-d=150-d.
$$
Twice the second less the first gives $3n_3-n_1=138-2d$.

For each pair $C\subset K$ count third hits in $K$ by these outsiders
through $C$. A deficient pair allows at most nine. For a full pair
with no other six-core through it, the third local fact gives eight.
If a second six-core occurs, it too is saturated by the two-four-line
argument. Its five rows use exactly four sites of $K\setminus C$ in
total by the fresh pairing after shortening. The five remaining
outsiders contribute at most five more. Each other saturated core
shares at most one pair with $K$, so
$$
 138-2d\le3n_3\le120+d+10.
$$
This forces $d=3$ for every saturated core. Each is therefore a union
of matched pairs. Two such cores can now share only a deficient pair.
The upper bound drops to $120+d$, a contradiction.

Without saturation any six-core would make all fifteen of its pairs
deficient. Hence there are no six-cores. Each of the 112 full pairs
then has sixteen three-user triples after shortening. These lift to
five-cores with three users. Each five-core is counted at most ten
times, once for each pair inside it. On a short support there are at
most eight five-cores, since their complementary triples share no
pair and each site belongs to at most three of the triples. This gives
$112\cdot16\cdot3\le64\cdot8\cdot10$, which is false. This proves
the weak bound of **63**.

### Lengths at 63 weak labels

Suppose 63 weak supports are selected. Call a pair full if it has
multiplicity fifteen and deficient otherwise. The number of deficient
pairs plus the sum of $\binom{|E|}2-28$ over supports $E$ is at most
$120\cdot15-63\cdot28=36$.

Suppose $m\ge1$ supports are long. Each costs at least eight, so $m\le4$.
Fix a long support $E$. Each full pair in $E$ occurs in some other long
support by the fourth local fact. Two long supports intersect in at most
six sites by independence of their labels and weakness. If they share
six sites, those sites form a six-core. A full pair in it would give a
saturated four-line after shortening, forcing all users of the six-core
to be short. Thus each other long support shares at most $\binom52$ full
pairs with $E$. The number of deficient pairs is at least
$$
 \binom92-(m-1)\binom52>36-8m \qquad (1\le m\le4),
$$
a contradiction. **All 63 supports must be short**, even when six-cores
are present.

### Alternative count without a six-core

For an independent check on this sector, suppose 63 short weak supports
are selected and none contains a six-core.
For each anchor pair $C$, sum $\binom r2$ over the five-cores
containing $C$, with $r$ the number of selected supports containing
the core. Denote the result by $P_C$. Apply
[the triple inequality](cubic-anchor-shortening.md#a-price-at-one-triple)
to each triple extending $C$. There are no triple classes after this
shortening, and each five-core through $C$ is counted three times
as a double class. Since every support through $C$ has six further
sites, we obtain
$$
 3P_C\ge6(6x_C-5\cdot14),\qquad P_C\ge12x_C-140.
$$
For every full pair the sixteen three-user lines give $P_C\ge48$,
eight stronger. There are at least 84 full pairs. Summing gives
$$
 \sum_C P_C\ge12\cdot63\cdot28-120\cdot140+8\cdot84
 =5040=63\cdot80.
$$
This is also an upper bound. Each five-core contributes
$10\binom r2\le10r$ because $r\le3$, and each support contains at
most eight such cores.

Equality forces precisely 84 full pairs and 36 pairs of multiplicity
fourteen. Every used five-core has three users, so every $P_C$ is
divisible by three. Yet the bound must be tight on each deficient
pair, giving $P_C=12\cdot14-140=28$. This contradiction proves the
**uniform bound of 62** for this sector.

On smooth sixteen-site cosets, in characteristic zero or under the
norm guard of [seven-cubic rigidity](sixteen-cubic-seven-rigidity.md),
the sector in which no selected support contains a head of size six
or larger has the stronger bound of 58. The argument above requires
neither the coset structure nor that guard.

## Rich heads

As in [the rich-head reduction](cubic-anchor-shortening.md#4-rich-heads),
mark seven sites of each head of size at least seven and remove all
their sections. A head contributes at most nine labels. Assign shared
labels only once. The remaining outsiders form a weak family and meet
each marked set in at most three sites. We may use the bound fourteen
for outsider pairs touching a marked set from the
[marked pair restriction](cubic-anchor-shortening.md#marked-pair-restriction).
Exterior pairs now have bound fifteen.

**Pairs inside a marked set cost at most nine.** Shorten at such a
pair. A row hits at most one of the five remaining marks, so it needs
five of the nine unmarked sites. First consider the following three
counts, each at a stage with no remaining four-line.

| Four-lines deleted | Unmarked sites $u$ | Unmarked hits needed $s$ | Rows to exclude $m$ |
| --- | ---: | ---: | ---: |
| None | 9 | 5 | 10 |
| One with zero marks | 5 | 4 | 5 |
| One with one mark | 6 | 4 | 7 |

A pair of unmarked sites serves at most three rows by the deletion
lemma. If it serves three, its line must contain a third unmarked
site. Otherwise the three rows need $3(s-2)>u-2$ disjoint further
unmarked hits. With $m$ rows the slack in the pair count is
$D=3\binom u2-m\binom s2$. At least $\binom u2-D$ pairs serve
three rows. Each resulting triple accounts for three pairs and has
three users, so at least that many row-triple incidences are needed.

On four, five or six unmarked hits a row contains at most one, two
or four triples respectively. Distinct triples never share a pair.
On five sites take complementary pairs and on six count at most two
triples at each site. In the first case $D=8$, allowing at most one
row with six unmarked hits and none with seven. The upper bound
$9\cdot2+4=22$ falls short of the required 28. In the other two cases
$D=0,3$ respectively. Every row then has exactly four unmarked hits.
The upper bounds of five and seven fall short of ten and twelve.

A four-line with zero or one mark costs at most five or three
respectively. With one mark all fresh sites must be unmarked and
only six are available. Deleting such a line leaves the indicated
second or third case of the table unless another four-line remains.
If there are two deletions, the remainder needs three unmarked sites.
This is possible only when each deleted line had one mark and exactly
three unmarked sites remain. Each remaining row uses those three
sites and one of the three remaining marks, since it still needs four
hits. If two rows use the same mark the four sites give a line with
one mark, costing at most three rows. All the remaining rows contain
that line since they share the three unmarked sites. Otherwise the
marks distinguish the rows. This gives at most $3+3+3$.

**Exterior degrees.** In a family of outsiders a full pair disjoint
from a marked set leaves that set admissible after shortening.
Consequently either endpoint has at most $15+13=28$ users. If the
pair is exterior to two marked sets meeting in two sites, it cannot
be full by the test of admissible sets.

**One head.** Each outsider needs five of nine exterior sites.
At an exterior site on no full exterior pair, the other eight
exterior sites give a bound of $8\cdot14/4=28$ users. All exterior
degrees are therefore at most 28. Including the head gives at most
$9+\lfloor9\cdot28/5\rfloor=59$.

**Two heads.** Let $t$ be the size of the marked intersection. Each
outsider needs two of $2+t$ exterior sites, giving at most fifteen
outsiders when $t=0$. When $t=1$ each exterior site has at most 28
users, either by a full exterior pair or by counting the other two
exterior sites at fourteen each. Thus at most 42 outsiders occur.
Equality would require each outsider to use exactly two exterior
sites, three sites of each exclusive cell and no common site. Each
exterior pair would then have fourteen users.

Shorten at such an exterior pair. The common site and the other
exterior site go unused, leaving only twelve available sites.
Without a four-line, each site has at most
$\lfloor11\cdot3/5\rfloor=6$ users, giving at most twelve rows.
A first four-line costs at most four. Among the eight remaining
sites each remaining row needs five hits. Without a second four-line,
each pair serves at most two rows by disjoint fresh hits, giving
at most $\lfloor2\binom82/10\rfloor=5$ more. A second four-line
costs at most four and leaves four sites. Remaining rows must use
all four, so a single pair bounds them by five. Thus at most
$4+4+5=13$ users are possible, excluding equality.

When $t=2,3$, write $x,y$ for hits in the two exclusive cells of
size $7-t$ and $z$ for exterior hits. Each outsider satisfies
$(x+z)(y+z)\ge25$ since each factor counts hits outside one
marked set. Sum this product over all outsiders. Opposite exclusive
pairs and exclusive-exterior pairs each cost at most fourteen.
Use $z^2=2\binom z2+z$, with each exterior pair costing at most
fifteen and each exterior site costing at most 28 by the same
nine-site count as in the one-head case. This gives
$$
 25M\le14\big((7-t)^2+2(7-t)(2+t)\big)
             +30\binom{2+t}2+28(2+t)
$$
for $M$ outsiders. At $t=3$ the right side is 1224, giving at most
48 outsiders. The two heads together supply at most eleven labels.
At $t=2$ the bound gives at most 48 outsiders as well.

At $t=2$ work with a generic scalar projection preserving the selected
supports and head coincidences as in §1 of the earlier proof.
Divide the difference of the cubic pairs by the quadratic vanishing
on the common sites. If the resulting two affine polynomials are
dependent, the opposite exclusive cell supplies at most one direction
to each head, for at most $1+4$ labels per head.

Otherwise an outsider with exactly two exterior sites uses three
sites from each exclusive cell. Fix its triple in the first cell.
Relative to the second head the received vectors on that triple
have distinct projective directions by independence of the affine
polynomials. Thus the
[unique collapsed pair argument](cubic-anchor-shortening.md#at-most-one-collapsed-pair)
applies over any characteristic. After shortening on the triple the
common marks already collapse by the first head. Hence the five
exclusive marks of the second head have distinct values. Two labels
cannot share two such values since the residual decoders are constant.
At most two triples on five marks can pairwise share at most one mark,
by disjointness of the complementary pairs. Thus at most
$2\binom53=20$ outsiders use exactly two exterior sites. All others
use at least three exterior pairs. There are at most
$\lfloor(6\cdot14+2\cdot20)/3\rfloor=41$ outsiders in this case.

**Three heads with the thirteen cell patterns.** Use the
[original pattern enumeration](sixteen-cubic-anchored-prices.md#site-populations-and-the-complete-certificate-table).
When two marked sets share three sites, their heads together supply
at most eleven labels and each supplies at most six. Their difference
is a constant pair times a cubic vanisher, giving one common direction
and at most five exterior sites. The common direction annihilates
that difference and agrees on the union, hence gives a bad label
for both heads by uniqueness of cubic interpolation. These bounds
apply to the sets of available labels before choosing individual
supports.

According as zero, one or at least two marked intersections have size
three, the three heads together supply at most 27, 20 or 16 labels.
In the last case the two common directions either give two duplicate
counts or the same label in all three heads.

For each of the thirteen patterns there is at most one exterior site.
Let $s_1,s_2,s_3$ be the sizes of the three singleton cells, each
belonging to exactly one marked set. Choose an eight-site subset of
each outsider. If it has $z$ exterior sites then it needs at least
$7-2z$ singleton sites since its three marked counts sum to at most
nine. These give at least $5-3z$ pairs within individual singleton
cells by integer balancing. Each such pair costs at most nine.
Writing $Z$ for the number of outsiders using the exterior site in
their chosen subset gives $Z=0$ when there is no exterior site.
Otherwise $Z\le28$ by exterior degree and
$5Z\le14(s_1+s_2+s_3)$ by pairing the exterior site with its
at least five singleton hits in each of these subsets.
Consequently
$$
 5M\le9\sum_{i=1}^3\binom{s_i}2+3Z.
$$
With the head counts above this gives at most 59 labels except in
the first pattern, $(1,4,4,0,4,0,0,3)$.

In that pattern the three nonsingleton sites each belong to all
three heads. Without the exterior site an eligible eight-set must
take eight singleton sites. With it, at most one nonsingleton site
can occur and six singleton sites are needed. The sharpened pair count is at least $7-4z$, giving
$7M\le9\cdot18+4\cdot28$ and at most 39 outsiders. Adding sixteen
suffices.

**Remaining configurations.** Keep the case division of
[the coupled Gram proof](sixteen-cubic-coupled-gram.md#6-rich-heads-and-the-global-theorem).
The constant-direction triple on twelve zero sites has bound 58
without a transverse head and $37+22$ with one by the
[transverse count](cubic-anchor-shortening.md#4-rich-heads).
For all rich heads on a
[constant-direction line](sixteen-cubic-anchored-prices.md#any-number-of-constant-direction-rich-heads)
with thirteen or fourteen zero sites, a new scalar cubic hits at most
six zero sites, so each finite outsider needs a pair of exterior sites.
With thirteen zero sites the same exterior degree count as at $t=1$
gives at most 42 finite outsiders. The old head counts are at most
five and eight respectively. Including infinity gives at most
$42+3\cdot5+1$ and $15+2\cdot8+1$.
Fifteen or sixteen zero sites already give at most sixteen labels.
The remaining quartet and nonconstant collinear bounds are 45 and 19.
This proves the **rich bound of 59**. Together with the
[exclusion of the sixty-support design](cubic-design.md), this gives
the **uniform bound of 59**.

## Reproduction

Run the [incidence verifier](../../../scripts/probes/probe_cubic_pair_closure.py)
from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/probe_cubic_pair_closure.py
python3 -B scripts/probes/probe_cubic_design.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CubicPairClosure.lean
```

The first Python verifier checks all four searches, the permutation tests,
the graphs and clique exclusions, and the marked and rich counts.
It enumerates literal eight-subsets for the two-head product and all
thirteen three-head patterns. The previously published deletion
table, triple inequality, twelve-core exclusion, stencil and Gram bounds are used as stated.
