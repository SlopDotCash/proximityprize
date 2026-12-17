# Five rows suffice once the last sites are known

## Why the padding should do two jobs

In the [one-site construction](list-separated-marks.md), let the
family consist of **all** 33-sets of one product in
$\mu_{256}\setminus\{1,-1\}$ with at most one antipodal pair.
Take the same prime and degree assumptions as there, and assign
one site above $-1$ to every row in any manner.

**Theorem.** For each assignment there is an impossible subfamily
of at most **five rows**. The choice of those rows may depend on
the assignment. No optimality of five is claimed.

The [previous bound of 223](list-six-chords.md#4-how-many-rows-force-a-contradiction)
used checks on all 254 labels. Here a collision involves rows
differing on at most five labels. We need to understand the
received word only on their union. The labels common to both
can pay for the extra checks. We make their exponents an additive
basis in advance. This is the reason to leave a large part of the
circle unused while producing distinct predictions.

## 1. The reserved labels

Take exponents modulo 256. A padding set $K$ has 28 even exponents.
We will want the following properties.

1. The sum of $K$ can be any prescribed even residue.
2. Pairs of distinct elements of $K$ give every even residue as
   their sum. So do triples of distinct elements.
3. The exponents in $K$ come from a fixed reserve of 31 residues
   modulo 128, all nonzero, with no two chosen from one residue.
   The reserve is invariant under negation and includes 64.

Here is a finite certificate. Double the following 31 numbers to
get the actual exponents available for padding.
~~~text
  9  18  22  23  24  25  26  28  32  36  38  41  42  46  55  63
 65  66  67  72  83  91  94  98 101 103 104 109 120 125 126
~~~
For each of the $\binom{31}3$ deletions of three numbers, compute
the pair sums of the 28 remaining numbers modulo 128. When all
residues occur, record the total sum modulo 128. The recorded set
has size 128. This small enumeration is part of the proof and can
be checked by [the verifier](../../../scripts/probes/probe_list_five_rows.py).
Property 3 follows directly by reducing the displayed numbers
modulo 64 before doubling.

There is also a short proof for triples given the pair property.
Work before doubling. If a target $s$ is missed by all triples,
for each retained $z$ a pair of sum $s-z$ must include $z$.
Thus $s-2z$ also belongs to the retained set. Seven iterations
of this map reach a fixed point $u$ modulo 128, since $2^7=128$.
Now $s=3u$, and a pair of distinct entries of sum $2u$ cannot
contain $u$. Those two entries together with $u$ are the required
triple.

## 2. Make five choices away from the reserve

The usable exponents avoid 0 and 128, the reserve and all its
antipodes. They form 32 odd and 16 even four-element classes
$\{a,-a,128+a,128-a\}$. Choose from five different classes, one
entry per class. If the target product has odd exponent, choose
three or five odd entries. Otherwise choose two or four.
The numbers $N$ of choices are respectively
$$
 \begin{aligned}
 4^5\left(\binom{32}3\binom{16}2+\binom{32}5\right)&=815693824,\\
 4^5\left(\binom{32}2\binom{16}3+16\binom{32}4\right)&=873594880.
 \end{aligned}
$$

Lift the product $\prod(1+\eta^a)$ to $\prod(1+\xi^a)$ in
the notation of [the six-label estimate](list-six-chords.md#1-euclidean-distance-between-two-complex-lifts).
The mean squared coefficient length is 32 by independent
antipodal choices. Distinct complex products with a common exponent
sum and field prediction have squared distance greater than 244.

### Recovering the inversion classes

For the exact collisions we need the even factors as well.
Take exponents modulo inversion $a\sim-a$. Use the identity
$$
            (1+\xi^u)(1+\xi^{u+128})=1+\xi^{2u+128}.
$$
The nonzero classes other than 128 form a binary tree, rooted
at 64. For an even exponent $a$, solve $2u=a-128$. Its two
children are $u$ and $u+128$ up to inversion. Replacing $a$ by
$-a$ preserves the unordered pair of classes. The valuation at
2 decreases by one at each step downwards. The 64 odd classes
are the leaves.

Equality of the magnitudes forces equality of the multiplicity
vectors on the leaves. Indeed expansion gives a product of odd
chord magnitudes on both sides. The
[odd chord proof](list-six-chords.md#exact-complex-coincidences)
covers relations of coefficient sum zero. For an arbitrary
relation, clear denominators, square and multiply its Galois
conjugates. Every odd factor $1+\xi^a$ has absolute norm 2
by evaluating $X^{128}+1$ at $-1$. The resulting equality
forces coefficient sum zero.

One selected node contributes one copy of every leaf below it.
At most one of any two siblings is selected, by the four-class
rule. At the bottom level the two multiplicities are $x+a,x+b$
with $a,b$ the selection bits and $a+b\le1$. Their minimum
recovers $x$, the contribution from higher levels. The differences
recover the two bits. Collapse that pair to the value $x$ and
continue. Thus the five selected inversion classes are determined.

### How many different field predictions?

Every exact coincidence therefore inverts a subset of entries
whose sum is zero modulo 256. A nonempty such subset has size
at least three. There are at most $10+5+1=16$ possibilities.
For a specified subset containing an odd entry, expose all but
that entry in a uniform ordered choice of the given parity type.
At least $4(32-4)=112$ possible exponents remain, at most one
of which succeeds. An entirely even subset is possible only
when the choice has two odd entries. Then it uses all three
even entries, with probability at most $1/56$. The other
possibilities must use both odd entries and one or more evens.
There are seven of them, each with probability at most $1/124$.
Thus in all cases the number of ordered nontrivial collisions
is at most $N/7$.

Deduplication loses at most $N/14$ choices. The total energy of
the retained choices is at most $32N$. The
[centroid estimate](list-six-chords.md#2-a-count-with-six-free-factors)
now gives at least
$$
       \left\lceil\frac{N}{128}
         \left(1-\frac1{14}-\frac{32}{122}\right)\right\rceil
           \ge 4245918 > 2^{22}
$$
distinct values at some fixed sum of the chosen parity.
Add the same padding $K$ to reach the desired product. It
multiplies the prediction by a common nonzero constant.

### A second proof that avoids the finite search

A shorter fixed basis with three adjustable entries also works.
This lets us prove a bound of 4451465 predictions without testing
the 31-entry certificate above. In halved exponents take
$$
 P=32+\left([-5,5]\cup
    \{\pm11,\pm21,\pm31,\pm41,\pm51,\pm58\}\cup\{30,34\}\right).
$$
These 25 residues are distinct and nonzero modulo 64 and closed
under negation there. For pair sums before translating, the central
interval gives $[-9,9]$. Adding each of the six positive entries
to that interval covers $[6,63]$. Negating supplies the other side
and $30+34=64$. Translation preserves coverage modulo 128.

This leaves 38 nonzero residues modulo 64 in 19 inverse pairs.
For each possible sum of the five moving exponents, choose three
distinct adjustable residues among the 38 to complete the required
padding total. Fix the first. For the last two there are at least
$2\cdot38-64=12$ choices by reflection, with at most four exclusions
due to equality among the three. Lift the sum from modulo 64 to
modulo 128 by adjusting one orientation. Doubling gives a 28-set
whose pairs and triples cover every even sum. For triples, take
any one adjustable entry and a pair from $P$.

Start with all 19 even four-classes in the count. We must discard
any moving set meeting one of the three corresponding residues
of the padding for **its own sum**. For $i$ odd entries the
initial count is $N_i=4^5\binom{32}i\binom{19}{5-i}$. A specified
even residue before choosing its orientation occurs with probability
$(5-i)/38$. Conditional on this, exposing an odd entry last gives
probability at most $1/(132-4i)$ of a specified sum. Summing over
all 128 sums costs at most
$$
              N_i\frac{3(5-i)}{38}\frac{128}{132-4i}.
$$
This order of the count matters since the three forbidden residues
depend on the sum. The collision and energy costs may both be
charged on the entire initial population. In units of $4^5$ the
initial totals and upper bounds for discarded sets are respectively
$(1049536,142848)$ and $(1163864,177024)$ for odd and even target.
For either pair $(N',D')$ we obtain
$$
       \frac{4^5}{128}\left[
          N'\left(1-\frac1{14}-\frac{32}{122}\right)-D'
       \right]>4451464.
$$
Pigeonholing gives a single sum and its own common padding.
The rest of the proof uses only the resulting predictions and
the pair and triple coverage.

## 3. Complete the checks just on the union

Two padded rows $A,B$ now have the same assigned site and
different predictions $L_A(-1),L_B(-1)$. Put $J=A\cup B$,
$U=B\setminus A$ and $r=|U|$. Then $2\le r\le5$ by the
common product and common padding. Both rows have no antipodal
pair. Call an incoming exponent in $U$ paired if its antipode
is in $A$.

We construct $r$ independent interpolation checks supported on
$J$. Start with $A$. Each further row replaces a pair or triple
of $A$ by the same number of elements of $U$ with the same sum.
The first added check introduces two new labels. Each subsequent
check introduces one. Every coefficient on a check's support is
nonzero, so this proves independence by triangularity.

Any two incoming labels of the same parity can be inserted.
If both are paired, remove their two antipodes. The sum changes
by 256. Otherwise remove a pair from $K$ of the desired sum.
In either case at most one antipodal pair remains in the row.

* If $r=2$, just use $A,B$.
* If one parity has at most one member and $r>2$, select $r-1$
  members of one parity. Choose one of them as centre and insert
  it with each of the others in turn, always starting from $A$.
  Finish with $B$, which introduces the remaining label.
* If both parities have at least two members, first introduce
  one whole parity by the same pairs through a centre. Insert
  one member of the other parity by the bridge described below.
  Pair this new member with the other members of its parity,
  except for one label that we leave for $B$ to introduce.

There are three cases for the bridge, which also specify which
parity to introduce first.

1. If each parity has a paired member, start with the odd group.
   Insert one paired odd and one paired even together by removing
   their antipodes.
2. If there are paired odds and no paired evens, start with the
   even group. Insert two evens and a paired odd. Remove the odd
   member's antipode and two padding entries with the required
   remaining sum. That sum is even.
3. If there are no paired odds, start with the odd group. Insert
   two odds and one even, removing three padding entries of the
   same sum. At most the incoming even can form an antipodal pair.

All these rows belong to the full class. In the mixed case the
first group gives its size minus one checks. The bridge gives
one, the second group gives its size minus two, and $A,B$ give
two. Thus there are exactly $r$ independent checks, with $B$
always introducing a new label. The space of checks has dimension
at most $|J|-33=r$ because the 33-dimensional Laurent space
passes all of them. The constructed checks attain that rank.

Consequently the scalar words satisfying the chosen checks on
$J$ are exactly $g(y)+\lambda(y^{32}-c/y)$, $\deg g\le31$.
The dimension is 33 since $|J|\ge35$. As in the
[physical lifting argument](list-separated-marks.md#4-lifting-the-checks-to-the-physical-word),
the two rows sharing 31 labels force the common multiplier to
vanish on the $h-1$ prescribed sites above 1. It is nonzero
at the last site by distinctness and the degree bound. Hence
$A,B$ must have the same prediction there, a contradiction.

The argument uses the full class to guarantee the intermediate
rows. For an arbitrary subfamily the
[auxiliary-coordinate theorem](list-auxiliary-product.md)
instead gives a population bound. The threshold of $h+1$ for
an obstruction [chosen before the assignment](list-six-chords.md#4-how-many-rows-force-a-contradiction)
concerns a different order of the quantifiers.

## 4. Why two separate parity groups can fail

It is tempting simply to insert same-parity pairs covering all of
$U$ and then append $B$. Here is a failure with four new labels.
Take the incoming pairs of exponents $\{8,10\},\{3,15\}$.
The outgoing labels are their four antipodes. Keep a fifth variable
7 and the 28 padding labels fixed, using the first reserve. These
are legitimate choices and both pairs have product $q=\eta^{18}$.
The two predictions are different. After removing common factors,
the complex product difference has eight nonzero coefficients of
size two, at exponents $8,10,3,15$ and their reflections in 36,
so its energy is 32. The separation argument rules out a field
coincidence.

Take all four rows obtained by independently flipping each pair
to its antipodes. The four interpolation checks are dependent.
Indeed a check is the vector of coefficients $1/L'_T(y)$ on $T$,
zero elsewhere. It is the vector of residues of $1/L_T$ at the
simple poles. Multiply all four rational functions by the same
vanisher of their union. Each numerator is now a product of two
quadratics $Y^2-sY+q$. All four belong to the space spanned by
$$
         (Y^2+q)^2,\qquad Y(Y^2+q),\qquad Y^2 .
$$
This proves the dependence before taking residues. The bridge in
§3 keeps at least one coordinate private to the last row.

## Checks

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/ListFiveRows.lean)
verifies the sibling step, the passage from pair sums to triple
sums, the counts, the final energy arithmetic and the antipodal
identity. The first reserve check is in the Python verifier. The
second proof replaces that search by the interval calculation.
It also checks all 316 possible parity counts and subsets of
paired incoming labels for the schedule, and tests sample
exchanges for every padding sum. The argument identifying
the complex products and the interpolation proof remain written.
