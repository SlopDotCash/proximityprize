# Ten is sharp at four errors on the sixteen-site half-rate code

Let $q$ be a prime power with $16\mid q-1$ and
$10\le B=\lfloor q/2^{128}\rfloor\le14$. On every coset of the order-sixteen
subgroup of $\mathbb F_q$, for dimension eight, the maximum number $M_4$ of
bad finite MCA scalars at four errors is **ten**.

This is a written proof with an
[exhaustive integer certificate](../../../scripts/probes/probe_mca_eleven.cpp).
Lean checks the [incidence argument](../../../ArkLib/Research/ProximityGap/Frontier/McaElevenIncidence.lean)
and the [ratio comparison for two moment relations](../../../ArkLib/Research/ProximityGap/Frontier/McaQuarticFibers.lean).
The geometric case split and the exhaustive calculation are outside Lean.

## Why look at the supports around one hit?

The [two-head construction](apolar-unique-range-all-rates.md) already gives
ten scalars. The general apolar bound permits fifteen. Searching the field
for received words is infeasible, and counting possible locator polynomials
loses an important compatibility condition. All the locators must come
from the **same line** of syndromes.

The idea here is to project away the four columns of one support. Each
neighbor sharing one site gives a cubic vanishing under the same linear
functional. Many cubics can meet this test. The missing information is
which of the four projected sites each neighbor used. Recording that site
as a color recovers ratios of the coefficients of the original syndrome
at the center. Different pairs of neighbors repeatedly prescribe the
same ratios. This is a local application of the nine-column dependence,
related to the [overlapping triangles at length 32](mca-quartic-triangles.md).
A second moment forces enough prescriptions somewhere, even if three
supports already lie in one six-site span.

The characteristic restriction matters. A degree-five pencil can have two
complete five-site fibers and a four-site part of a third fiber in some
small characteristics. For example, modulo 97 with $z=8$, take exponent
sets $U=\{0,1,3,4,9\}$, $J=\{6,8,10,13,15\}$ and $K=\{2,11,12,14\}$.
Then $V_U/V_J=55$ on $K$. The first power of 97 with budget at least
ten is $97^{20}$, with budget fifteen. The calculation retains all possible
specializations into the eligible fields, including nonsplit primes.

## From bad scalars to a line

Scale the grid to $H=\mu_{16}$. Write $V_S(X)=\prod_{x\in S}(X-x)$,
$h_x=(1,x,\ldots,x^7)$, and $W_S=\langle h_x:x\in S\rangle$.
Use parity-check columns $h_x/V'_H(x)$, absorbing the nonzero
denominators into the lift coefficients. Lagrange interpolation shows
that the check kills every polynomial of degree below eight. Rank eight
then identifies its kernel exactly.

An explanation off $S$ is equivalent to membership of the syndrome in
$W_S$. For a joint explanation both row syndromes must belong to $W_S$.
If the syndromes are dependent, at most the scalar making their combination
zero can be bad. Otherwise they span a projective line $L$, with distinct
finite parameters giving distinct points. Each bad parameter has a unique
lift on at most four sites, since any eight columns are independent.
Take the support of its nonzero coefficients. No such support can contain
another one, since their two points would put all of $L$ in the larger
span, giving a joint explanation on the original witness.

Assume eleven bad scalars and choose exactly eleven of their supports.
For two of them put $U$ equal to their union. Then $L\subset\mathbb P W_U$.
Any other support $K$ with $|K\cup U|\le8$ must be contained in $U$ by
independence. Nine columns on $R$ have the unique dependence up to scale
$$
                        \sum_{x\in R}\frac{h_x}{V'_R(x)}=0.
\tag{1}
$$
This follows by extracting the coefficient of $X^8$ in Lagrange interpolation.

## Excluding a five-site union

For $|U|\le5$ the line lifts uniquely to the coordinates in $U$,
each active somewhere by the choice of the original pair. A bad hit
supported inside $U$ must omit a site of $U$. Otherwise the whole
line lies in the span of its actual support, so both rows have a joint
explanation on the original witness. Each coordinate vanishes at only
one projective parameter. Hence at most $|U|$ hits lie inside $U$.
For $|U|\le4$, independence forces all eleven hits inside, a contradiction.
For $|U|=5$ at most five lie inside. Every further hit must have
four sites $K$ disjoint from $U$. By (1), after the diagonal change
multiplying coordinate $u$ by $V'_U(u)$, the point is
$$
                 P_K=[1/V_K(u)]_{u\in U}.
$$
We would need six collinear such points. Their 24 incidences outside $U$
force three four-sets through a common site. If their union has at most
eight sites, a dependence among the three distinct points induces a
coordinatewise dependence with three nonzero coefficients. Every used
site occurs at least twice and the shared site occurs three times.
Thus their union has size at most five, necessarily exactly five.

For unions of size nine or ten the certificate removes one common root
from the three quartics by row scaling. It tests the three-by-three
minors of the five-by-three matrix of reciprocal cubic values. None of
the 20,990,200 triples over 47 representatives for $U$ can have rank
two or less in an eligible characteristic. The arithmetic and symmetry
rules are below.

Let $J$ be the resulting five-site union. The line through any two
$P_{J\setminus\{j\}}$ contains all five, since their coordinates are
$(u-j)/V_J(u)$. A sixth $P_K$ forces
$$
                V_J=(aX+b)V_K+cV_U
$$
by evaluation on $U$ and the degree bound. Here $c\ne0$ because
$K\not\subset J$, so evaluation at any common root of $J$ and $K$ is
impossible. Thus $U,J,K$ are disjoint and $V_U/V_J$ is constant on $K$.
The certificate excludes this for all $47\binom{11}5\binom64=325710$
choices. Hence every two chosen supports have union at least six.

## Multiplicities and the second moment

Call a four-set full and a smaller support short. If two supports have
union $U$ of size six, their line lifts to six coordinates. Each of the
six coordinates vanishes at exactly one projective point. Any hit inside
$U$ has at least two zero coordinates. There are at most three inside hits,
and if there are three then all are full, with complementary pairs of
zeros partitioning $U$. Every outside hit meets $U$ in at most one site.
Consequently each such group of three is disjoint as a group of hits
from every other such group. Indeed two full supports sharing two sites
with the same full support would both lie in the same six-site span.

There is a full support, since otherwise all eleven would be pairwise
disjoint triples. Write the eight affine syndrome moments as $s_i(t)$ and
form the four-by-five matrix $A(t)=(s_{i+j}(t))_{0\le i<4,\,0\le j<5}$.
At a hit of size $h$ its rank is $h$, by Vandermonde factorization.
At a full hit its signed maximal minors form a nonzero vector proportional
to the coefficients of the degree-four vanisher of the support. At any
hit of size $h$ all minors vanish to order at least $4-h$ by constant row
operations followed by expansion. Thus for $D=\sum(4-h)$ we have $D\le4$,
and division by these common linear factors with multiplicities leaves
a polynomial vector of degree at most $4-D$.

There are at least seven full hits. They cannot all use the same site.
If they did, after removing it each remaining triple could meet at most
one other triple, in at most one site. Two such neighbors would force a
group of three on six sites, in which no site occurs three times.
Seven triples would require at least $21-3=18$ other sites. Hence at
each site the divided vector evaluated as a locator is a nonzero polynomial
in $t$. The number of full hits using the site is at most $4-D$.
If $D\ge2$, counting full incidences gives
$4(11-D)\le16(4-D)$, impossible. We have eleven full hits or ten full
hits and one triple. In both cases each site occurs at most four times.

If there is a short support $S$, it meets every other support in at most
one site. Restrict the syndrome functionals to $V_S F$ with $\deg F<5$.
The line projects to a single projective point. The neighbors meeting
$S$ each represent it on a triple outside $S$, with all coefficients
nonzero. Any two such triples are disjoint, since otherwise independence
on at most five sites forces identical triples, giving two original
four-sets of union at most five. There are at most four neighbors.

Let $f_x$ be the site multiplicities, $m=\sum_x f_x\ge43$, and
$w(I)=\sum_{x\in I}f_x$. Partition the hits into the groups of three
on six sites and all remaining singletons. There must be either

1. a full singleton $I$ with $w(I)\ge12$, or
2. a group of three with total weight at least 33.

Indeed the short singleton has weight at most seven. If both possibilities
fail, every part $C$ satisfies
$\sum_{I\in C}w(I)+5|C|\le4\sum_{I\in C}|I|$.
Then $\sum_x f_x^2+55\le4m$, whereas
$(f_x-2)(f_x-3)\ge0$ gives $5m\le\sum_x f_x^2+96$,
forcing $m\le41$. This is the step checked in Lean.

## Projecting a center and recovering its coefficient ratios

For a full center $I$, restrict the line to $V_I F$ with $\deg F<4$.
The kernel in the eight-dimensional space of functionals is $W_I$.
Every other hit projects to the same point $[g]$, because the center
lies on the line and the line is not contained in $W_I$. A neighbor
meeting $I$ once gives a triple $T$ outside $I$ with a full representation
of $g$ on $T$. Its color is its one site in $I$. Two such triples meet
in at most one site. Otherwise they would coincide by independence on
four sites, contradicting the five-site exclusion. The same independence
makes a projected pair disjoint from every projected triple.

Two intersecting triples, or a pair and a triple, have union $R$ of
size five. The lifts of those two hits and the center are dependent
with all three multipliers nonzero. Their dependence on $I\cup R$
is nontrivial as a coordinate vector because there is a private site
outside $I$. Write $d_y$ for the lift coefficient of the center.
For any two sites $i,j$ of $I$ unused by the two other hits, (1) gives
$$
          \frac{d_i V'_I(i)}{d_j V'_I(j)}=\frac{V_R(j)}{V_R(i)} .
\tag{2}
$$
Thus a second prescription $R'$ on the same two sites forces equality
of the two vanisher ratios. This comparison is independent of the labels.

For a full singleton of weight at least twelve, the other hits meet it
at least eight times counting multiplicity. The following are the only
possibilities.

* **Eight triples.** With no neighbor giving a projected pair, choose
  eight of the triples. Among them some two $B,C$ meet at $x$, and
  some $D$ misses $x$ since $f_x\le4$. The three monic cubics
  $V_B,V_C,V_D$ are independent. The first two are distinct and vanish
  at $x$, and the third does not. All three are killed by $g$, so their
  signed three-row minors determine $[g]$. Each other cubic $V_T$ must
  satisfy $g(V_T)=0$. For each of the eight triples and each $y\in T$,
  $g(V_{T\setminus\{y\}})\ne0$ is necessary for the coefficient at $y$
  to be nonzero.
* **One projected pair.** A second hit $J$ has $|I\cup J|=6$. There
  is no other hit inside that union since $I$ is a singleton. Put
  $P=J\setminus I=\{u,v\}$. If $J$ is short it supplies one incidence,
  leaving at least seven triples. If full it supplies two, leaving at
  least six. For every triple, $g(V_T)=0$ now says $V_T(u)/V_T(v)$
  is the same, since $g$ has a full representation on $P$.

In both searches choose the center from the four-site subsets avoiding
all the projected sites. In the pair case also try every possible
$J\cap I$ of the required size. Enumerate all colors, respecting the cap
of four occurrences including the center and any inside hits. Apply (2)
whenever available. If two intersecting triples have the same color,
their original supports have union six. Every other selected colored
triple meets that union at most once. Indeed, an inside third hit would
have to miss their common two sites, including their color, and would
therefore miss $I$ entirely. These are all necessary tests.

## Three hits on six sites

Let $r$ outside hits meet the union $U$. Each site is used twice inside,
so the internal contribution is $6\cdot 2^2=24$. Thus the **total weight is
$24+2r$** and the weight threshold 33 forces $r\ge5$.
Every such outside hit is full and consists of one site in $U$ and
a triple $T$ on its ten-site complement.

Partition $U$ into pairs $A,B,P$ according to which inside hit omits
each site. An outside hit touches one of these pairs. Choose the two
most frequently touched pairs as $A,B$. Each pair can be touched at
most four times, since two of the four allowed occurrences at each
site are internal. Among at least five touches, the two largest groups
therefore contain at least four hits together and both are nonempty.
Choose four of those hits using both groups. Take $I=A\cup B$ as
center. The other inside hits both project to $P$ and their sites on
the center are respectively $A$ and $B$. The four chosen hits give
triples as in the preceding search. We can fix the unordered partition
$A,B$ of $I$ without ordering the two other hits.

In the lift to $U$, the two coordinate forms of each pair vanish at
the same inside point, so they are proportional. Scale each coordinate
$y\in U$ by $V'_U(y)$. For an outside hit touching $z\in U$, the circuit
on $U\cup T$ gives coordinates proportional to $1/V_T(y)$ for
**all** $y\ne z$ with one common multiplier. Hence for a pair missed by
two hits the two cubic ratios at its sites must be equal. Any two
outside triples miss a common pair, so they meet in at most one site.
Indeed if they share two roots, cancellation makes the equality an
equality of linear-factor ratios, forcing identical triples and a
forbidden five-site union.

Enumerate a fifth triple and each possible pair it touches. Compare
its ratios on the other two pairs with those of any previous hits
missing those pairs. For each of the three pairs $Q$ choose a reference
hit $R_Q$ among the four missing it. For every hit $T$ choose a site
$y\in Q$ outside its touched site. Form the five-by-three matrix
$$
                        Y_{T,Q}=8V_{R_Q}(y)/V_T(y).
\tag{3}
$$
Here subscripts on vanishers denote the outside triples. This entry
divides the coordinate at the hit by that at the reference, up to row
and column scaling. Since the coordinate forms of the pair are
proportional, either unaffected site gives the same ratio. The three
columns are evaluations of three fixed linear forms on a line, up to
scaling, so the rank is at most two. Both possible choices for the
fifth touched site are tested. The minors exclude every remaining case.

## Arithmetic and reproducibility

All sites are powers of $z$ in $\mathbb Z[z]/(z^8+1)$. Translating
exponents scales the grid. Multiplying all exponents by an odd unit
corresponds to **changing the chosen primitive root**. We range over
all specializations, so neither operation requires a field automorphism
at a fixed prime. For the five-site test take the least mask for $U$
under these operations. For projected pairs normalize $P$ to exponents
$0,d$ with $d=1,2,4,8$. In the eight-triple search choose an intersecting
pair of least orbit index in the selected eight, normalize its shared
site to exponent zero, then take $D$ least among the chosen triples
missing zero. The code rejects a smaller orbit only when adding a triple
to the selected set. The color search tries all assignments.

For sites $u,x$ with $x/u$ of order $2h$,
$2/(u-x)=u^{-1}\sum_{i=0}^{h-1}(x/u)^i$. Thus $8/V_T(u)$ for
triples is integral. Every required equality gives an element of the
cyclotomic ring which must vanish in the supplied field. Its integer
norm must be divisible by the characteristic $p$. This is a one-way
test. A common prime factor is retained even if different equations
would require different primitive roots. Required nonvanishings in
the cubic search are used only to discard identically zero expressions.

The norm computation twice replaces $a(z^2)+zb(z^2)$ by
$a(Y)^2-Yb(Y)^2$, leaving $s+ti$ of norm $s^2+t^2$. The program
asserts on every use that $s=0$, $t=0$ or $s=\pm t$, so the odd prime
divisors are exactly those of the odd part of either nonzero component.
A zero result leaves all characteristics possible. The sieve tests
successive powers of each odd prime up to the first reaching
$10\cdot 2^{128}$, checking the upper cutoff and the residue modulo
sixteen. Primes above the sieve range are never discarded merely for
being large. For the initial cubic and pair comparisons the program
checks that the odd part fits the sieve and has at most one eligible
prime divisor. It groups any additional triples separately for that
prime, retaining every identically compatible triple in each group.
Subsequent tests take gcds, retaining any value beyond the sieve.

The small products in (2) have coefficient one-norm at most $2^{11}$
after subtraction. A four-by-four cubic determinant has one-norm at most
$24\cdot3^2$ by its column bounds. Two norm steps therefore fit in
signed 64 bits. For (3) each inverse cubic factor has one-norm at most
$8^3$, and multiplication by a cubic value costs at most a factor eight.
The three-by-three determinants fit in signed 64 bits. Before the norm
the program checks a one-norm below $2^{31}$, so its first descent fits
in signed 64 bits and its second in signed 128 bits.

Run from the repository root with assertions enabled.

```sh
c++ -std=c++17 -O3 -Wall -Wextra scripts/probes/probe_mca_eleven.cpp -o /tmp/eleven
/tmp/eleven
```

| Calculation | Cases examined | Survivors |
|---|---:|---:|
| Five-site common-site triples | 20,990,200 | 0 |
| Quintic configurations | 325,710 | 0 |
| Projected pair, including the three-inside case | 54,276 choices of center | 0 |
| Eight projected triples | 1,034,137 choices of center | 0 |

The final row uses 559 normalized intersecting pairs, 59,965,048 cubic
comparisons and 632,599 selected families before choosing centers.
The largest odd part in those cubic comparisons is 106,879.

Thus eleven bad finite scalars are impossible. The two-head lower bound
uses two disjoint five-sets, so $M_4=10$. At five errors the
[four-head example](mca-budget-fifteen.md) gives sixteen bad scalars.
The first failing count is five throughout the stated budget range, at
every positive width by interleaving stability.
