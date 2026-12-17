# How often can a new physical error occur?

## Why the size of the list can help

The [initial common-support argument](list-common-misses.md#1-an-error-visible-in-a-divided-difference)
takes a basis of at most 224 checks, spending a full error allowance
on every one. This allows each check to reveal an entirely private
set of errors. A small list really can do that. A prize-sized list
supplies so many checks of minimum weight that it cannot keep
revealing independent private errors at the same rate.

There is a way to test this without guessing where the errors are.
Each physical site defines a measurement on the space of checks.
Starting with those that fire least often, keep measurements that
are independent of the ones already kept. Each group of $d$ new
sites must give us a new measurement at a low average cost. Now
randomly require most of these measurements to be zero. The low
cost makes many checks survive. Their minimum weight makes this
impossible in a small space.

There is a circularity in this description. Why should an individual
site define a linear measurement? The sparse representations could
be inconsistent. The way out is to add the labels one at a time.
A loss of rank at one stage saves exactly the same amount of
support as we might need to spend to recover the rank at the next
stage. That trade is the point of the proof.

## Statement

Use the eighth-rate physical setting with $256h=2^{30}$,
$Z=X^h$, degree below $32h$, arbitrary word and positive width,
any eligible prime and $B=154095187621958656428822154526901524485$.
Take at least $B$ distinct messages. Each selects 34 labels of $Z$,
and misses at most $d$ physical sites in the corresponding fibres.

**Theorem.** If $d>0$ and $51d\le h$, the union of *all* these
selected misses has size strictly below $49d$. In particular
$d=82241$ is allowed, with union size at most $4029808<h$.
For $d=0$ the union is empty. The
[theorem on the two exceptional labels](list-hole-anchors.md)
therefore applies throughout this range.

This is a conditional inverse theorem. Nothing outside those
selected fibres is assumed. Having $34h$ physical hits somewhere
need not give a selector with this property.

## 1. A dense collection of short checks

For clarity use scalar values over a field extension, taking an
indeterminate linear combination of the components of the word
and all messages. This preserves every equality and inequality
of symbols. For each 33-subset $T$ of a selector let $v_T$ be the
vector on the label set with entries $1/L'_T(a)$ on $a\in T$
and zero elsewhere. Here $L_T=\prod_{a\in T}(Z-a)$. The checks
annihilate every polynomial of degree at most 31 on the grid.
A nonzero vector in their span has support of size at least 33
since evaluations on any 32 sites are independent in that degree.

Applying a check to the degree-below-$h$ interpolants of the word
on the fibres gives a polynomial $s_T$ of degree below $h$ in $X$.
By the [divided difference identity](list-common-misses.md#1-an-error-visible-in-a-divided-difference)
there is a specified formal vector $e_T$ on physical sites, supported
on exactly the selected misses over $T$, such that
$$
 s_T=\sum_u e_T(u) A_u,\qquad A_u=(X^h-u^h)/(X-u).
$$
Its weight is at most $d$. Any at most $h$ distinct atoms $A_u$
are independent. The vector $v_T$ determines $s_T$ linearly.
We have yet to prove it determines the specified $e_T$ linearly.

No two selectors share 33 sites since $33h-2d>32h$. There are
therefore at least $34B$ distinct 33-subsets here, of density at
least $\rho=34B/\binom{256}{33}$. By successively deleting a label
of at most average incidence choose nested sets $S_s$ of each
size $s=33,\dots,256$ in which the surviving checks have density
at least $\rho$ among all 33-subsets. Indeed the fraction removed
is at most $33/s$, the loss in the full collection at this step.
Write $\mathcal F_s$ for the resulting checks and $H_s$ for their
span, with dimension $s-32-z_s$. The deficit $z_s$ is nonnegative
by the 32 independent annihilated polynomial evaluations on $S_s$.

We will use this elementary bound. In a linear code of dimension
$r$ with no nonzero word of weight below $b$, there are at most
$\binom{r+b-1}b$ projective words of weight $b$. For $r=0$ there
are none, and for $b=1$ the coordinate lines are independent.
For $r>0,b>1$ choose an active coordinate. Words vanishing there
lie in a subcode of dimension $r-1$. The others project, after
deleting the coordinate, to projectively distinct words of
weight $b-1$ in a code of dimension $r$ and minimum distance at
least $b-1$. Puncturing is injective since $b>1$. Induction and
Pascal's identity give the bound. In this application distinct
checks are projectively distinct by their supports.

## 2. The support estimate whenever the representations are consistent

Call a stage consistent if $v_T\mapsto e_T$ extends to a linear
map $E$ on $H_s$. Suppose for now this holds, and write $m$ for
the number of physical sites occurring in at least one $e_T$ at
this stage. We will prove
$$
 m+z_s d<49d. \tag{1}
$$

Each of the $m$ sites gives a nonzero linear functional on $H_s$
by reading that entry of $E$. Its cost is the fraction of
$\mathcal F_s$ where it is nonzero. The costs sum to at most $d$.
In any subspace of dimension $i$ of the dual there are **at most
$id$** of these functionals, counted with repetition. In fact the
evaluations on the spanning checks separate the elements of this
subspace. Choose $i$ of the checks giving a basis of its dual.
Any nonzero functional in the subspace fires on at least one of
them and their supports have union of size at most $id$.

Sort the $m$ functionals by cost and greedily retain independent
ones. The $(i+1)$-st pivot costs no more than the functional in
position $id+1$, since the preceding span contains at most $id$
functionals. Thus the first $\lfloor m/d\rfloor$ pivots exist and
have sum of costs at most one. Charge each to the average cost of
its own block of $d$ consecutive entries in the sorted list.

If (1) fails, choose $\max(0,49-z_s)$ such pivots. Pad them
to 49 tests with dummy tests that always vanish, using at most
$z_s$ dummies. For a check let $a$ count its nonzero tests.
The average of $a$ is at most one. Independently require each
test to vanish with probability $8/9$. A check survives with
probability $9^{-a}$. The average survival probability is at least
$1/9$ by convexity, or by $9^{49-a}+8a\cdot9^{48}\ge9^{49}$
for each integer $0\le a\le49$.

If $i$ of the 49 tests were imposed, even counting dummies, the
surviving space has dimension at most $s-32-i$ by independence
and the reserved deficit. In this contradiction case $s\ge81$,
since the number of pivots plus the deficit cannot exceed $s-32$.
The minimum-weight bound gives at most $\binom{s-i}{33}$ surviving
checks. The ratio $\binom{s-i}{33}/\binom{s}{33}$ increases weakly
with $s$, by viewing it as the chance that a uniform 33-set misses
$i$ specified sites. Comparing expectations gives
$$
 \frac{\rho}{9}
 \le \frac{\sum_{i=0}^{49}\binom{49}i8^i\binom{256-i}{33}}
           {9^{49}\binom{256}{33}}.
$$
The numerator on the right is strictly below
$0.969\cdot34B\cdot9^{48}$ by integer calculation. This is a
contradiction, proving (1).

## 3. Recovering consistency

At $s=33$ the density is positive and there is only one check,
so consistency holds. Suppose we have consistency and (1) on
$S_s$. Extend a basis of $H_s$ to a basis of $H_{s+1}$ using
actual checks on the larger set. There are at most $1+z_s$ new
basis elements, since $\dim H_{s+1}\le s+1-32$. Extend $E$ by
the specified vectors of those elements.

For any check on $S_{s+1}$ the image by the extended map and
the specified vector give the same polynomial in the atoms, by
linearity of $v_T\mapsto s_T$. The combined supports have size at
most
$$
 m+(1+z_s)d+d < 51d\le h.
$$
The first term covers all old basis vectors, the second the new
ones and the last the check being tested. Independence makes the
two vectors equal. This proves consistency at the new stage, so
Section 2 applies again. Induction gives the claim at $s=256$
because every selected miss occurs in at least one of the formal
expansions of a 33-subset.

## A sharper test using monomials

We can strengthen the theorem to **$91d\le2h$ and a union
strictly smaller than $44d$** for $d>0$. This allows $d=92182$
and at most $4056007$ sites in the union. The preceding proof
can be used without this refinement. The new idea is to keep
track of the checks surviving *any one* failed test simultaneously.

At a consistent stage, take the $z_s$ dummy coordinates first and
the independent greedy pivots next, extending these to coordinates
of an ambient space of dimension $s-32$ containing $H_s$. More
explicitly extend the independent pivots to a basis of $H_s^*$
and pad the resulting embedding with $z_s$ zero coordinates.

Replace each check by the vector of all its monomials of degree
33 in these coordinates. These vectors are **linearly independent**.
Indeed, for each support $T$ the product of the 33 original label
coordinates on $T$ is a homogeneous polynomial of degree 33 on
the ambient space, extending the linear forms from $H_s$. It
vanishes on every other check and is nonzero on this one.
This gives a separating functional on the monomial vectors.

For the first $k$ coordinate tests let $C_k$ be their sum of
costs and $N_i$ the number of checks firing on exactly $i$ tests.
Put $N=|\mathcal F_s|$. Monomials involving no distinguished
variable number $\binom{s-k}{33}$. Allowing exactly one
distinguished variable with any positive exponent adds
$k\binom{s-k}{32}$ by summing over its exponent. By independence,
$N_0$ is at most the first count, and $N_0+N_1$ at most their
sum. Hence
$$
 (2-C_k)N\le2N_0+N_1\le
 D_k(s):=2\binom{s-k}{33}+k\binom{s-k}{32}.
$$

At a preterminal stage $s\le255$, suppose
$m+z_s d\ge43.5d$. Then there are at least 44 coordinates after
including the dummies. The greedy argument now gives
$(C_{43}+C_{44})/2\le1$. Charge a full block for each nondummy
among the first 43 and only half a block for the last pivot,
whose cost is bounded by every remaining entry in the sorted
list. For odd $d$ there are at least $\lceil d/2\rceil$ remaining
entries. If there are at least 44 dummies the cost is zero.
Averaging the two monomial inequalities gives
$$
 N\le(D_{43}(s)+D_{44}(s))/2<\rho\binom{s}{33},
$$
a contradiction. The replay checks the strict inequality at every
integer length from 76 to 255. Thus at every such stage the
cost in the consistency induction is strictly below
$(43.5+2)d\le h$. For $s<76$ the contradiction assumption
already exceeds the available number of coordinates. At the
terminal stage $m+z_s d\ge44d$ would give $C_{44}\le1$, whereas
$D_{44}(256)<34B$. This proves the strengthened theorem.

## 4. Why the population condition matters

With only 217 messages take 37 clean labels. By pigeonholing
$\binom{37}{33}=66045$ sets by product, choose 217 distinct
33-sets of one product $\gamma$. On the clean labels use the
word $Z^{32}-\gamma/Z$ and the messages
$Z^{32}-\gamma/Z-L_T(Z)/Z$, of degree at most 31 in $Z$.
Give each message a private further label and set the word on that
fibre to its predictions except at exactly $19329$ sites. These
34-label selectors have a miss union of size $217\cdot19329=h+89$.
The two remaining fibres have enough space for disjoint groups of
19329 extra hits per message, so the messages may even reach
$34h$ physical agreements. In particular neither small individual
error sets nor that last physical requirement suffices for the
common support bound on a small list.

## Verification

Run `python3 scripts/probes/probe_list_dense_checks.py` for the
[integer calculation](../../../scripts/probes/probe_list_dense_checks.py)
and the example sizes. The
[Lean module](../../../ArkLib/Research/ProximityGap/Frontier/ListDenseChecks.lean)
treats the block cost estimate, survival inequality, the numerical
comparison at full length conditional on the displayed integer
bound, and the dimension budget for the extension. The rank and
minimum-weight arguments, the sharper monomial test and the assembly
of the proof are written here.
