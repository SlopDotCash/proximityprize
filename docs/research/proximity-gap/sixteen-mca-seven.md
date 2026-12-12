# Exactly sixteen bad scalars at seven errors for the smooth [16,4] code

Let the evaluation set be a multiplicative coset of $\mu_{16}$.
In characteristic zero or prime characteristic $p\ge449$, the largest
number $M_7$ of bad scalars in one MCA instance is **16**. At eight
errors $M_8\ge18$. Thus at field budgets 16 and 17 the first failure
is **eight errors** under that characteristic guard. This covers every
finite field with either budget at tolerance $2^{-128}$.
[Interleaving stability](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean)
gives the same cutoffs at every positive width.

This is a computer-assisted written proof. Lean checks the
[overlap bound and partition arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/McaSeventeenIncidence.lean).
The list constraints, structural argument and finite computations
remain external. Rescale to $\mu_{16}$ and call a polynomial of degree
below four a cubic.

## 1. Turn the other decoders into a list

The decoders for different challenges generally have different
received words. But fix a challenge and restrict to the sites where
its decoder works. On these sites the difference quotients of the
other decoders all try to decode **the same word**. A large total
overlap forces many good list members or repeated difference quotients.
The latter are controlled by how many fresh sites a single pair of
cubics can supply. At length sixteen the two counts differ by just
one after the exceptional groups are accounted for.

Write the received pair as $u,v$. A head is a pair of cubics $(A,B)$
and its core consists of the sites where it agrees with both rows.
A label $z$ using the decoder $A+zB$ can use sites outside the core
at most once across all such labels. With core size $c<9$ at most
$\lfloor(16-c)/(9-c)\rfloor$ labels can reach nine agreements. When
$c\ge9$ every bad witness still needs a site outside the core to
exclude a joint explanation, so at most $16-c$ labels are possible.
The maximum is eight, and the bounds at $c=5,6,7$ are $2,3,4$.

### A core of size at least eight

Subtract its head, leaving $m=16-c\le8$ sites outside the zero core.
At most $m$ bad labels use the zero polynomial. Any nonzero decoder
needs six agreements on the outside sites. If any head fits both
rows at six outside sites, every such decoder agrees with its section
at $12-m\ge4$ sites and hence equals that section. This gives at most
$m+8\le16$ labels. Otherwise every such local hit at six sites is
nonjoint. For $m<6$ there are none. For $m=6,7,8$ the bounds are
$1,2,7$ respectively, as follows.

In the quotient by the cubic code any $m-4$ of the coordinate columns
are independent by minimum distance. The mixed syndrome belongs to the
span of the at most $m-6$ error columns and the direction syndrome is
outside that span. If the received syndromes are dependent at most one
label qualifies, since only a zero combination can work and a zero
direction would prevent badness. Otherwise let $L$ be their plane.
The mixed directions are distinct. At length six none is zero and at
length seven at most two coordinate columns can lie in $L$.
At length eight project all columns modulo $L$. At most $b\le2$
project to zero. Each projective class of $a$ nonzero images has
$a+b\le3$, by four-column independence. Independent images cannot
contribute. One zero image with a nonzero one only contributes the
direction of that zero-image column, and two zero images span $L$
and preclude a nonjoint hit on that pair. Each nonzero class contributes
at most $\binom a2$. For $b=0$ the maximizing partition $3+3+2$
gives seven. For $b=1,2$ the bounds including the singletons are
four and two. This settles the large-core case.

## 2. Seventeen labels force an overlap score of 226

Assume henceforth every core has size at most seven. Choose 17 distinct
bad scalars $z_i$ and witnessing decoders $f_i$. Use the full agreement
sets $A_i$ and let $m_i=|A_i|\ge9$. Put
$$
 t_{ij}=|A_i\cap A_j|,\qquad g_{ij}=\frac{f_j-f_i}{z_j-z_i}.
$$
The head $(f_i-z_i g_{ij},g_{ij})$ has core exactly $A_i\cap A_j$.
Thus $t_{ij}\le7$ counts matches of the slope $g_{ij}$ to $v$ on $A_i$.
For fixed $i$ equal slopes give the same head. At $5,6,7$ matches
the numbers of other labels using one slope are at most $1,2,3$.

Define a score $s_i=\sum_{j\ne i}(t_{ij}-4)-18(m_i-9)$.
If $d_x$ counts how many $A_i$ contain $x$, then
$d_x(d_x-1)\ge18d_x-90$ by integrality. Consequently
$$
 \sum_i s_i\ge18\cdot153-90\cdot16-4\cdot17\cdot16=226 .
$$
Equivalently $s_i=\sum_{x\in A_i}d_x+98-19m_i$, the form used in Lean.

## 3. Three facts about nine-site lists

Write $n_j$ for the number of distinct cubics with exactly $j$ matches
to a word on nine sites. Section 5 verifies the following facts.

1. If $n_6\le1$ and no cubic has seven or more matches, then
   $n_5+4n_6\le13$.
2. If $n_6\ge2$ then either $n_6=2,n_5\le5$ or $n_6=3,n_5=0$.
   A six and a seven cannot coexist by cubic uniqueness.
3. For a seven-set $C$ and an outside pair $P=\{a,b\}$ define
   $w(C,P)$ to be the largest multiplicity among the 35 ratios
   $V_T(a)/V_T(b)$ for triples $T\subset C$, where
   $V_T(X)=\prod_{x\in T}(X-x)$. Then $w\le5$.
   Assign each pair an upper bound on $w$ of at most five as in
   section 5. For four disjoint pairs in the nine-site complement
   let $W$ be the sum of those bounds. If $W>16$, then $C$ contains three
   antipodal pairs and at least two of the four outside pairs are
   antipodal. Either $W=18$ with three and four core sites in the two
   exponent parity classes, or $W=20$ with all seven in one class.

For the interpretation of the last fact, subtract a cubic agreeing
exactly on $C$ in the nine sites $C\cup P$. Every other cubic with
five matches must use both outside sites and three in $C$. It is a
nonzero multiple of $V_T$. The two outside values prescribe the
ratio and each eligible triple gives precisely one cubic. Conversely
any such ratio can be prescribed. Thus the maximum $n_5$ with this
seven-core is $w(C,P)$, a property of agreement patterns.

## 4. The upper score is at most 225

For $m_i\ge11$ the score is at most $16\cdot3-36=12$.
For $m_i=10$ without a seven-match slope, complements of six-match
sets have size four and meet pairwise in at most one site. A site
lies in at most three complements, so there are at most seven such
slopes, accounting for at most 14 labels. The score is at most
$16+14-18=12$. If a seven-match slope occurs it is unique. A six-match
slope uses all three outside sites and three of the seven, and these
triples in the seven are disjoint. Hence at most two six-match slopes
occur, and the score is at most $16+2\cdot3+2\cdot2-18=8$.

Now let $m_i=9$. A cubic agreeing with $v$ on eight sites would give
a forbidden large core through $f_i$. Without a seven-match cubic
the score is at most $n_5+4n_6$, hence at most 13 by facts 1 and 2.
With a seven-match cubic, at most five other cubics have five matches
by fact 3. Unless three other labels use the seven-match slope, the
score is at most $2\cdot3+5=11$.

Call four chosen sections on one head of core size seven a group.
Each member has at least two fresh sites outside the core, disjoint
across members. Hence its agreement set has size nine or ten. Two
groups cannot share a member since two seven-cores in its at most
ten sites would share four sites, forcing identical heads. Each group
with a ten-site member scores at most $8+3\cdot14=50$. Otherwise its
four fresh pairs give a group score at most $36+W$. Only groups
with all lengths nine and $W>16$ can exceed 52. Call these exceptional.

Two exceptional cores $C,D$ meet in $r\le3$ sites. A label outside
a group can match at most three sites on its core. Four would make
its decoder another section of that head, exceeding the four-label
limit. Thus $r=0$ is impossible since an outside label then reaches
at most $3+3+2=8$ sites. Each of the first group's four fresh pairs
uses at most $3-r$ sites of $D\setminus C$. Together they cover at
least $6-r$ such sites, whence $4(3-r)\ge6-r$ and $r\le2$.
For $r=2$ each pair must meet $D$ exactly once. At least two pairs
are antipodal, so $D$ has two sites without their antipodes in $D$.
This contradicts fact 3.

Therefore two exceptional cores meet in exactly one site. Three would
occupy at least $21-3=18$ sites. A weight-20 group cannot meet another
exceptional core in one site, since two monochromatic cores meet in
zero or at least six sites, and a mixed core meets a monochromatic one
in at least two. The extra allowance above 13 per label is thus at
most four, either from one weight-20 group or from at most two
weight-18 groups. This gives $17\cdot13+4=225$, a contradiction.

## 5. Reproducing the finite proof

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all \
  scripts/probes/sixteen_cubics/mca_seven.cpp -o /tmp/mca-seven
/tmp/mca-seven
```

The [enumerator](../../../scripts/probes/sixteen_cubics/mca_seven.cpp)
works in $R=\mathbb Z[z]/(z^8+1)$, representing points by powers of
$z$. The first check multiplies out the powers of each odd prime below
449 until reaching $2^{132}$. In each case the first power that large
is at least $18\cdot 2^{128}$. Even characteristic cannot supply
sixteen distinct roots. This proves the characteristic guard for both
budgets, including nonprime fields.

**Detecting collisions.** If an expression in $R$ vanishes after
reduction at any primitive root in characteristic $p$, then $p$ divides
its norm. Indeed multiplication by the expression has a left null
vector given by evaluation at that root. Compute the norm by replacing
$P(z)$ by $P(z)P(-z)$ as a polynomial in $z^2$ three times. For every
nonzero difference used here the program checks by exact squaring
that the odd part is a square, then factors its square root. This
saves time without making an assumption on which roots realize a
collision. At a fixed prime it counts *all* partners that might agree
with a given expression, even at incompatible roots. Translation of
exponents rescales coordinates and odd multiplication changes the
primitive root. Hence it suffices to take the 111 representatives
of seven-sets under these operations and to allow all reductions.

For two triples compare $V_T(a)/V_T(b)$ and $V_U(a)/V_U(b)$ by
cross multiplication. The largest square root above is 4,513.
For intersecting triples the code checks that there is **no** new
equality at primes at least 449. The lookup table uses four outside
pairs up to affine relabeling, with first exponent zero and second
exponent $1,2,4,8$ respectively.

**Fact 1.** A violation without a six requires fourteen fives.
A violation with one six requires ten fives. A random deletion
retains each five with probability $4/9$ and a six with certainty.
Thus some eight-set has at least six cubics with five or more hits.
A further deletion retains at least a fraction $3/8$ on average,
so some seven-set has at least three such cubics. On seven sites
two different cubics with at least five hits each have exactly five,
with disjoint miss pairs. Hence three is the maximum.

For each possible three disjoint miss pairs $a,b,d$ on a seven-set
$C$, subtract the first cubic and scale the second to
$V_{C\setminus(a\cup b)}$. The word is zero off $a$ and equals
this locator on $a$. The third cubic must be proportional to
$V_{C\setminus(a\cup d)}$. The two triples intersect, so the required
ratio equality holds in the field exactly when it holds in $R$.
There are 150 seeds after ordering the three pairs by their masks.

Extending a word by a site preserves its old list. Every new cubic
had exactly four old hits and predicts the new value by interpolation.
For old cubics use just the first four hits. Multiply all values by
eight at each step, since each difference of distinct roots has an
inverse after multiplication by two, as the code checks. Group
predictions by exact equality and then test possible modular mergers
against each group in turn.

To make a six-member list on eight sites we need three fresh
predictions. None of the 38 possible merger groups reaches three.
Thus every eligible extension comes from an exact group that
cannot merge with anything else. We know its full list and hit sets.
There are 92 extensions of list size six and seven of size seven.
On the ninth site, again at least one fresh prediction is necessary
for a violation. Count the old list plus all fresh predictions in a
candidate group. Add three if a six is already present or any old
cubic can gain a hit, an upper bound on $n_5+4n_6$ when there is at
most one six and no longer hit. The maximum over 32,036 checks,
including 663 potential mergers, is twelve.

**Fact 2.** Two six-match cubics have disjoint miss triples $a,b$
and common triple $d$. Normalize the word to zero off $a$ and $V_d$
on $a$. Three sixes force disjoint miss triples covering all nine
sites. Each further match then uses two of the at most nine pairwise
agreements of a new cubic with these three. Thus no fourth cubic
has five hits.

With just two sixes, a five hitting $d$ must hit one site there and
two in each of $a,b$, by the three-intersection bound. Its three
zeros determine a locator meeting $d$, so again the ratio test on
the two hits in $a$ is exact. A five missing $d$ hits all of one
miss triple and two of the other. If it hits all of $b$ it is
proportional to $V_b$, and the required ratio $V_d/V_b$ must repeat
on $a$. At most one such repeated value is possible on three sites.
Subtracting the second cubic gives the reverse test. For the 93,240
cases the program counts the first type exactly and allows both
additional types whenever the count is at most three. Above three
it tests both potential repetitions by the norm sieve. The combined
upper bound is five.

**Fact 3.** For each seven-core representative, bound the largest
ratio class at each outside pair by the exact class size plus the
largest number of possible extra partners at any single prime.
Then omit one outside site and pair the other eight recursively.
Of 104,895 matchings, four have upper bound 18, one has 20 and all
others have at most 16. The program checks the antipode and parity
conditions on each exception. In the grouping argument we use
these upper bounds as the weights, so no simultaneous realization
of the maxima is required.

## 6. Attainment and the next radius

At seven errors take $u=X^8,v=X^9$. For each grid point $x$ the label
$z=-1/x$ and decoder $-x^8(1+zX)$ give agreement on the eight sites
of opposite eighth power and at $x$. The first row is constant on
those eight and different at $x$, so no joint cubic explanation exists.

At eight errors give seven sites the pair $(0,0)$ and seven the pair
$(1,X)$. Each of these fourteen sites $x$ gives the label $-1/x$ to
the other head. At each of the two remaining sites choose two labels
$r,s$, all four distinct and outside the entire negative inverse grid.
Put $v(x)=(1+sx)/(s-r)$ and $u(x)=-rv(x)$. At $r$ the first head
agrees there, at $s$ the second. None of these fresh sites is jointly
on the corresponding head. Four of the seven core sites already
determine a joint cubic pair, proving badness for all 18 labels.
