# Recovering a partition when intersection counts are off by two

Let $h=2^{22}$. On a universe of $256h$ sites take any finite
family of sets $S_i$ of size $34h$ each. These can be arbitrary
markings of agreements of list members with the received word.

**Theorem.** Suppose every intersection of one to seven sets has
size within two of a multiple of $h$. Then there is a partition
into 256 physical blocks of size $h$, and a choice of 34 blocks
$T_i$ for each $i$, with the following properties.

* The nearest multiples in the hypothesis are exactly $h$ times
  the corresponding intersection sizes of the $T_i$.
* Each $S_i$ misses at most **1,422,444** sites in its chosen blocks.
  Thus over 99 percent of every set is recovered simultaneously.
* If each distinct nonempty label pattern is specified among the
  label patterns by at most six membership tests, including at
  least one positive and at most two negative tests, a partition
  with at most **11,296** misses per selector exists.

This is a set theorem. No field or algebraic structure is used.
The blocks need not be power fibres. Neither the residue hypothesis
nor the additional short-test hypothesis follows here from the
existence of a large list.

The [exact test](list-block-pencils.md#7-detecting-the-blocks-from-only-seven-intersections)
works because each nonempty ordinary cell has the mass of a whole
block. With errors there may be many cells of size one. Instead
of summing the errors in all cells, first reconstruct the integer
multiplicities of the membership patterns. Then ask how many tests
it costs to distinguish them. The order of the tests matters.

## 1. A one-sided estimate for a sparse integer measure

Regard a site as a binary string giving all its memberships. A
positive test requires a coordinate to be one and a negative test
requires zero. Let $P$ count sites and let $V$ have nonnegative
integer masses of total $m$. Suppose for every conjunction $A$ of
at most $k$ positive tests, including the empty conjunction,
$$
 |P(A)-hV(A)|\le e .
$$
For a conjunction of $r$ tests, write $U_k(m,r), L_k(m,r)$ for
upper bounds in units of $e$ on excess and deficit respectively.
Use $c=2$ for arbitrary signs and $c=1$ if all tests in the
conjunction are negative. The following recurrence will suffice.

For $m=0$ use $(U,L)=(1,0)$, and for $r=0,m>0$ use $(1,1)$.
For $k=0,mr>0$ use infinity. Otherwise, for either bound $D$
with opposite bound $D'$ use the maximum over $a$ of
$$
 \min\left(2D_{k-1}(m-a,R-1),\
 1+c\sum_{j=0}^{R-1}D'_{k-1}(a,j)\right).
$$
For an upper bound use $0\le a\le m$ and $R=\min(r,m-a+1)$.
For a deficit use $0\le a<m$ and $R=r$. Cap both by $2^r$ when
$r\le k$, by inclusion-exclusion. The bounds are nondecreasing
in $m$ and $r$ by induction, using the same $a$ when $m$ increases
and the monotonicity of each expression.

For the excess, keep only a minimal set of tests excluding all the
ideal units outside the requested cell. This leaves the same ideal
mass and can only increase physical mass. If no test remains the
total error suffices. Otherwise let $a$ be the largest ideal mass
excluded by any remaining test. Every other retained test needs a
different private witness among the remaining $m-a$ units, proving
the limit $R$. For a deficit the desired cell must have positive
ideal mass, so $a<m$ without removing any tests.

Restricting to the successful side of the chosen test gives the
first bound. The tolerance for positive conjunctions on this side
is at most $2e$ by subtraction, with one fewer test available.
Alternatively partition the complement according to the first
failed test. Each piece first restricts to a failure of ideal mass
at most $a$, then imposes the preceding $j$ tests. Failure of a
negative test restricts by a positive test, costing only $e$.
Subtract the errors on these disjoint pieces from the total error
to get the second bound.

## 2. Reconstruct the integer patterns first

Within each anchor $S_i$, round positive conjunctions through
degree six to units of $h$. More generally we construct an integer
measure of total $m$ matching these rounded moments, at successive
levels with
$$
 (m_{\max},k,e)=(34,6,2),(17,5,4),(8,4,8),
                  (4,3,16),(2,2,32),(1,1,64).
$$
The rounded masses of positive conjunctions are consistent under
one restriction and subtraction. Their errors are far below $h/2$,
so subtraction for the negative side gives the unique rounding there
with tolerance at most $2e$. For $m=0$ take the zero measure.
For $m=1$ the singleton moments specify a single pattern. Every
higher positive moment also matches it, by containment when one
required coordinate has mass zero, and the union bound on the
at most six omitted parts otherwise.

Orient every coordinate toward its smaller rounded side, choosing
either in a tie. Construct recursively the integer measures on
these minority sides. To check compatibility use the following
uniqueness fact. Two different integer measures of mass at most
$m$ differ on some positive conjunction of at most
$1+\lfloor\log_2 m\rfloor$ coordinates for $m>0$. Indeed take a
smallest distinguishing conjunction. For positive size $r$ the
differences on the $2^r$ cells of its coordinates alternate between
a nonzero integer and its negative, by inclusion-exclusion.
Either measure thus has mass at least $2^{r-1}$. Unequal totals
are detected by the empty conjunction.

Compare two minority measures restricted to their overlap. If
different, use the distinguishing conjunction there. Each side
needs this conjunction plus the other minority restriction, hence
at most seven tests. Section 1 at the corresponding level compares
both answers to the same physical count. Across all six levels
the largest bound through seven tests is 371. Since
$2\cdot64\cdot371<h$, the integer answers must agree.
Consequently we have one integer measure on the union of minority
patterns, counting a shared pattern once with its common multiplicity.

The mass of this union cannot exceed $m$. Otherwise at most $m+1$
minority sides already witness at least $m+1$ units, by choosing
successive sides adding a new unit. Assign each unit to its earliest
side. On the side at position $j+1$ the $j$ earlier exclusions
cost a deficit of at most $2eL_{k-1}(\lfloor m_{\max}/2\rfloor,j)$.
The [integer replay](../../../scripts/probes/probe_list_rounded_intersections.py)
checks, with $c=2$, that
$$
 e\left(1+2\sum_{j=0}^{m_{\max}+1}
 L_{k-1}(\lfloor m_{\max}/2\rfloor,j)\right)<h
$$
at each nonterminal level. This contradicts the physical total
at most $mh+e$.

Place any remaining units on the all-majority pattern. Every
positive conjunction of degree at most $k$ now has the required
rounded mass. Indeed a cell on at most $k$ specified coordinates
with at least one minority choice is counted inside that minority
measure by inclusion-exclusion on at most $k-1$ further coordinates.
The all-majority cell on those coordinates follows by subtracting
the rest from the total.

Apply the same compatibility test between the anchor measures
on their pairwise overlaps. Their masses are at most 34, so at
most six distinguishing tests plus one anchor suffice. This
glues the measures on all nonempty label patterns.

If they require at least 257 units, the first 34-unit anchor
together with at most 223 further productive anchors already
witness that many. On each anchor the preceding anchor exclusions
are now **all negative**. At $c=1$ the replay gives
$$
 \sum_{j=0}^{223} L_6(34,j)=2087880.
$$
The physical union would have size at least
$257h-2\cdot2087880=256h+18544$, impossible. Add empty patterns
to reach 256 labels. This defines the desired $T_i$.

## 3. Assigning physical sites

Choose anchors greedily, at each step covering the most still
uncovered nonempty labels. Assign every such label to the first
anchor that covers it. On the physical side partition the sites
by the first successful anchor test, retaining the leftover sites
for later filling.

Within each group of at most 34 newly covered labels, recursively
split by a membership test maximizing the smaller of its two child
sizes, until the labels in each leaf have identical patterns.
Use exactly the same tests for the physical sites. Each resulting
cell corresponds to $b$ copies of one pattern. Trim the cell to
at most $bh$ sites and fill its vacancies arbitrarily from unused
sites, including those trimmed. This is possible because the total
required size is $256h$. Split it into $b$ blocks and fill the
empty-pattern blocks too.

Fix a selector $T_i$. For each of its leaves let $r$ be the number
of tests on the path, including the first successful anchor.
Its untrimmed physical cell has excess over $bh$ of at most
$2U_6(34,r-1)$ by applying Section 1 inside that anchor. Its
intersection with $S_i$ has deficit from $bh$ of at most
$2L_6(34,r)$ by using $S_i$ as anchor. Their sum bounds the loss
after trimming. For all $1\le r\le256$, at $c=2$ the replay checks
$$
 U_6(34,r-1)+L_6(34,r)\le560r+6243 .
$$
Indeed there are at most 223 productive anchors and at most 33
further tests within a group. Repeated tests can simply be removed.

Count path lengths with multiplicity on the 34 selected labels.
The sum of the anchor positions is at most **256**. At each step
the number of still uncovered labels of this selector is at most
the number of new labels in the greedy anchor, since the selector
itself was an available choice. Sum over steps.

For the remaining depths use a finite recurrence. If a node of
size $t$ contains $c'$ selected labels, a split with smaller side
$a$ has $a\ge\min(c',t-c')$, since the test for $i$ is available.
The sum of the remaining depths on the selected labels is bounded
by $F(t,c')$, zero for $t=1$ or $c'=0$, and otherwise
$$
 c'+\max_{a,j}\{F(a,j)+F(t-a,c'-j)\}
$$
where $\max(1,\min(c',t-c'))\le a\le\lfloor t/2\rfloor$ and
$\max(0,a+c'-t)\le j\le\min(a,c')$. A terminal with identical
patterns costs zero and also respects this bound. Maximizing the
sum of these bounds for groups of size at most 34, of total size
at most 256 and with 34 selected labels in all, gives 635 by
the replay. Thus the total loss is at most
$$
 2[560(256+635)+6243\cdot34]=1422444<34h/100.
$$

## 4. The short-test case

For each nonempty pattern use its specified isolating conjunction.
The physical cell has size within eight of $bh$, and its intersection
with any selector is within eight of the corresponding ideal size.
These follow by inclusion-exclusion with at most two negative tests
and at most seven tests overall. Any two distinct cells intersect
in at most 16 sites, by testing a coordinate distinguishing them.

Trim the cells to capacity, give each contested site to just one
claimant and fill vacancies as above. For a fixed selector the
initial deficits and trims cost at most $16\cdot34$. Conflicts
between its cells cost at most $16\binom{34}2$. Each outside cell
can take at most eight of its hit sites, so this costs at most
$222\cdot8$. The sum is 11,296 as claimed.

## 5. Exact polynomial relations survive the rounding

Now assume the sets mark agreements of distinct messages of
degree below $32h$ against one word. Any positive width is
allowed. Project to a scalar over the algebraic closure using a
linear functional separating the finitely many messages. A finite
union of proper linear subspaces cannot cover the dual. For a
set $A$ of physical sites let $Z_A$ be its monic vanisher.

Two different messages cannot have 33 labels in common, since
then they agree on at least $33h-2$ sites. So we may index the
messages $F_T$ and their markings $S_T$ by the abstract
selectors themselves. Put
$B=154095187621958656428822154526901524485$ and assume the
population $M$ is at least $B$.

### A common core with many dependencies

Averaging over 30-subsets of labels finds one $I$ contained in
at least
$$
 \left\lceil B\binom{34}{30}/\binom{256}{30}\right\rceil=6290
$$
selectors. Retain exactly 6,290. The residual four-sets have
pairwise intersections of size at most two.

There is a common physical core $C$ of at least $30h-2$ sites.
If two residuals are disjoint, start with the intersection of
their markings and intersect with a new marking whenever this
strictly reduces the size. The initial size is at most $30h+2$.
Every intersection of up to seven of the markings has size at
least $30h-2$. Thus four strict reductions are the most possible,
and even a test for the next reduction is covered by the hypothesis.

If the residuals are pairwise intersecting, they have a universal
label. Otherwise fix one residual and for each of its labels
choose a residual missing it. Every residual must contain one of
at most 16 prescribed pairs, by meeting the first set and the
set missing the chosen label. A pair occurs at most 112 times
because the remaining two labels of these residuals are disjoint.
This contradicts $6290>16\cdot112$. Removing a universal label
leaves triples meeting in at most one label. Two triples must be
disjoint since each label lies on at most 112 triples and
$6290>3\cdot112$. Starting with these two selectors gives the
stronger core size $31h-2$ by the same reduction argument.

Take $C$ to be the intersection of all retained markings. For
each 32-subset $J$ extending $I$ and repeated in this family,
let $C_J$ be the intersection of the markings containing $J$.
Then $32h-2\le |C_J|\le32h-1$. Start with any pair and use
the polynomial degree bound for the upper limit. At most one
strict reduction is possible, since the rounding hypothesis
still applies to a fourth test. Put $P_J=Z_{C_J\setminus C}$.

There are at least **55 independent relations** among these
polynomials, with coefficients of degree at most one. Independence
here refers to the vectors of coefficients over $K(X)$, where
$K$ is the algebraic closure. Use the bipartite graph of selectors
and repeated $J$ with containment edges. Summing the degree minus
one on the $J$ side gives at least
$$
 6\cdot6290-\binom{226}2=12315.
$$
If this sum exceeds 6,289 the graph contains a cycle by the
forest edge bound. On a simple cycle, subtract successive messages
and divide by $Z_C$. Each summand is $L_J P_J$ with $L_J$ nonzero
of degree at most one. The sum telescopes to zero. Delete one
participating $J$ and repeat. A deletion costs at most 111 since
the remaining label pairs for $J$ are disjoint. Even after 54
deletions the sum is at least 6,321. The deleted indices give
successive pivots, proving independence.

### Rational identities shared between different starting messages

There is also a constraint across the entire population. An
exchange goes from $T$ to $U=T-Q+E$ for two label pairs $Q,E$,
one deleted, one gained. Put $D=S_T\setminus S_U$. Then
$$
 |D|=2h+\delta,\qquad \delta\in\{1,2\},\qquad
 F_U-F_T=H Z_{S_T\cap S_U},\quad 0\le\deg H\le\delta-1.
$$
Two deletions with the same $Q$ have at least $2h-8$ sites in
common by inclusion-exclusion on four markings with two negative
tests. Take one physical representative $D_Q$ per pair and put
$V_Q=Z_{D_Q}$. The fraction
$$
 \frac{F_U-F_T}{Z_{S_T}}=\frac{a_{T,U}}{V_Q},
 \qquad a_{T,U}=H V_Q/Z_D
$$
has a correction $a_{T,U}$ with reduced numerator and denominator
degrees at most 11 and 10, since each set misses at most ten
sites of the other.

Fix a gained label $x$. Make a graph on the $\binom{255}2$
possible deleted pairs avoiding $x$. Join $Q,R$ when exchanges
from the same $T$ to $U,V$ respectively both gain $x$. Allow
parallel edges. Distinct destinations give distinct deletions,
since otherwise they share 33 labels. On
$A=(S_U\cap S_V)\setminus S_T$ the two normalized differences
are equal. Clearing the correction denominators gives
$$
 N_{QR} V_R=D_{QR} V_Q\quad\text{on }A,
 \qquad \deg N_{QR},\deg D_{QR}\le21,
$$
with both multipliers nonzero. Orient the edge by using the
fraction $N_{QR}/D_{QR}=a_{T,U}/a_{T,V}$, taking the reciprocal
on reversal.

**The fractions multiply to one around every cycle.** To see
this, choose two occurrences of gained pairs meeting exactly in
$x$ and intersect the two corresponding physical gain sets
$S_U\setminus S_T$. This reference set has size $h\pm8$.
If only one pair occurs use a single gain set, of size at least
$2h$. In either case every edge set $A$ misses at most 24
reference sites. Indeed the reference and its intersection with
$A$ have the same ideal size, with errors at most 8 and 16
respectively, using at most seven markings and three negative
tests. For a simple cycle of length $l$, discard all missed
sites and up to ten more per vertex to avoid the roots of the
representatives there. This works because $A$ avoids the actual
deletion sets. Multiply the cleared identities and cancel the
representatives on the remaining sites. Since
$$
 h-8-34l>21l,\qquad l\le32385,
$$
the products of the two sets of multipliers are identical as
polynomials. Simple cycles include parallel-edge cycles, and
splitting a closed walk proves the general case.

### The budget forces a simultaneous relation

Let $d_T(x)$ count exchanges from $T$ gaining $x$. For a
32-subset contained in $m>0$ selectors there are $m(m-1)$
ordered exchanges, and each exchange has a unique such subset.
Using $m(m-1)\ge2(m-1)$ gives
$$
 \mathbb E_T\sum_x d_T(x)\ge
 4\left(561-\binom{256}{32}/B\right)>732.0879 .
$$
Suppose every connected component for every $x$ consists of at
most six mutually disjoint pairs. At fixed $T,x$ with exchanges
the deletions all belong to one component. Use
$d\le3+\binom d4$ for the 222 outside labels. Every quadruple of
pairs in a component requires eight specified labels in $T$ and
$x$ absent. The number of such $T$ is at most
$\binom{247}{25}/26$, by counting their distinct 33-subsets
retaining the eight labels. Since $\binom j4/j$ increases for
$1\le j\le6$, this gives
$$
 \mathbb E_T\sum_x d_T(x)\le
 666+256\binom{255}2\frac{\binom64}6
 \frac{\binom{247}{25}}{26B}<728.330,
$$
a contradiction.

We can thus take a connected tree of at most seven vertices
containing two intersecting pairs or seven disjoint pairs.
For each vertex $Q$ multiply the edge coefficients on its side
of every cut of the tree, obtaining a nonzero polynomial $B_Q$
of degree at most 126. Adjacent vertices use the same factors
except for their connecting edge. Hence all $B_Q V_Q$ coincide
on at least $h-8-6\cdot24=h-152$ sites.

For two intersecting pairs their representatives overlap on
$h\pm8$ sites by the same four-test count. Cancel the common
vanisher from both products. The two resulting polynomials and
their difference all have degree at most $h+136$ and at least
$h-162$ distinct grid roots each. For the difference we lost at
most ten sites since each vertex belongs to an edge avoiding its
actual deletion. It is nonzero since the two remaining vanishing
sets are disjoint, each larger than 126. In the other case seven
products of degree at most $2h+128$ coincide on the indicated sites
with pairwise representative overlaps at most eight.

None of these dependencies alone contradicts overflow. For
example, vanishing on unions of two power fibres already produces
many dependencies among polynomials in $1,X^h,X^{2h}$. The
constraint to understand is whether the identities for *different*
gained labels force a common parameter.

## Verification boundary

This is a written argument with an integer replay of the recurrences.
The [exact Lean result](../../../ArkLib/Research/ProximityGap/Frontier/ListSevenIntersections.lean)
concerns zero tolerance. The approximate version is not formalized.
