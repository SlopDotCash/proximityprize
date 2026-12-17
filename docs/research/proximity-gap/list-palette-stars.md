# When the prediction alphabet copies the evaluation grid

## The temptation

The degree restriction itself suggests a way of choosing the last
predictions. Deleting one label from an interpolation sample makes the
prediction an affine function of the reciprocal displacement of that
label from the query. Give the decoder **all** such values. Now a
whole star of exchanges could succeed at once.

There is a compatibility issue. At a fixed exterior label, the stars
of the same message use different slopes, even though all the stars
pass through the same prediction. An affine map that sends many
reciprocal labels back into the grid is cheap to use once. It
cannot be used a second time at the same mark. To see the effect
one should count **the sum of the 33 largest overlaps**. Bounding
only the largest gives too much away.

The arithmetic issue is that the maps live modulo a particular
prime. A choice among three pairings of four points gives room in
a height bound, including when there are antipodal points. This
also lets us use auxiliary finite geometry at **every** prime
under consideration. This application of the
[local height comparison](list-local-heights.md) needs no
exceptional-prime estimate.

## Results

Use [the query problem](list-structure.md#5-the-remaining-mathematical-question)
on 254 labels $S\subset\mu_{256}$ over an eligible prime $p$.
Write $B=154095187621958656428822154526901524485$. Messages have
degree below 32, at least 33 agreements with a single arbitrary
received word, and a prediction constraint at a missing label.
For vectors count joint agreements. Write
$$
 t_x=(1-x)^{-1},\qquad D=\{t_x:x\in\mu_{256},\ x\ne1\}.
$$

* If every scalar prediction belongs to an affine copy of $D$,
  the list has size **less than $0.769B$**.
* At **any positive width**, if the prediction in each coordinate
  belongs to a fixed affine copy of $D$, the list has size **less
  than $0.931B$**. Coordinates may use different copies. Even
  their query labels may differ, provided they are outside $S$.
* The scalar result extends to unions of copies with no mixed
  triples of the kind in §4. It allows some mixed triples at a
  cost. For an arbitrary alphabet, a list of size at least $B$
  requires a message-weighted mean of more than **6209** mixed
  incidences, even after choosing the most favorable copy through
  each colour.
* There are scalar prediction sets of size $255^9$ for which
  the list is **less than $0.916B$** at every eligible prime,
  with the set chosen in the field in question. They arise as
  linear images of $D^9$. More generally almost every linear
  projection of any fixed subset of $D^{14}$ of cardinality at
  most $2^{22}$ gives a bound below $0.998B$. See §6 for the
  precise probability and the deterministic condition.
* A uniformly sampled set of $2^{22}$ distinct integers below
  $p_{\rm BLS}$ works simultaneously at every eligible prime,
  at every width with common query, with failure probability
  below $2^{-520}$. Section 7 gives the stronger scalar estimate.

In all these results the word can depend on the allowed predictions.
The alphabet conditions still matter. None of the upper bounds
covers all scalar alphabets of size $2^{22}$.

## 1. What a star costs

Choose one 33-set $T$ of hits per message $f$. Use the
[exchange graph and integer counting inequality](list-palette-planes.md#1-from-a-deletion-to-an-exchange).
At a label $a\notin T$ of the data, put an edge $xy$ on $T$ when
some other chosen selector is $T-\{x,y\}+\{a,d\}$. This is a
simple graph, even for vector messages. With query normalized
to 1, write $c=f(1)$ and $r_a(x)=(a-x)/(1-x)$.
The new prediction is
$$
 c+s r_a(x)r_a(y),\qquad
 s=(w(a)-f(a))L_T(1)/L_T(a). \tag{1}
$$
When there is an edge, $s\ne0$. In a vector problem take any
coordinate with nonzero component of $s$. The same formula holds
in that coordinate. In fact, after fixing the coordinate one
can also use its own query label by rescaling *all* the labels.

Since $r_a(y)=(a-1)(t_y-t_a)$, the neighbors of $x$ in this graph
give predictions
$$
 c+\alpha_x(t_y-t_a),\qquad \alpha_x=s r_a(x)(a-1).
$$
The 33 slopes $\alpha_x$ are nonzero and distinct. Normalize the
affine alphabet by its inverse map, so the center is $t_e$ for
some grid label $e$. For given $e,a$ group all pairs $(u,y)$
with $u\ne 1,e$ and $y\ne 1,a$ by
$$
 \frac{t_u-t_e}{t_y-t_a}. \tag{2}
$$
A star of degree $k$ uses $k$ entries in one group. Distinct
stars use distinct groups. The groups omit no possible neighbor,
although they can include labels outside $T$.

## 2. All cross ratios lift

An equality in (2) between distinct pairs has distinct first
entries and distinct second entries. After rearranging it says
that two ordered triples of reciprocal coordinates have the
same ratio of differences. Each ratio is a cross ratio on the
original grid with fourth site 1. For example
$$
 \frac{t_u-t_e}{t_v-t_e}
  =\frac{(u-e)(1-v)}{(v-e)(1-u)}.
$$
Fix **any** identification of the field roots with the complex
256th roots by a primitive generator. We claim the equality holds
over the complex numbers as well.

For a quadruple $x,y,z,w$ put
$$
 A=(x-y)(z-w),\quad C=(x-w)(y-z),\quad
 B'=(x-z)(y-w).
$$
Then $A-B'+C=0$, and all three terms are nonzero.
Equality of a ratio of corresponding terms for two quadruples
implies proportionality of the three entries. Any pairing can
therefore be omitted from the comparison. In a quadruple all
antipodal pairs occur in one pairing, since two such pairs are
disjoint. Omit the pairing containing them in the first quadruple,
or any pairing if there are none. After cross multiplication
there are four differences on each side with **at most two**
antipodal differences altogether.

For clarity, the norm argument also applies to differences
of roots. Conjugation takes $x-y$ to $-(x-y)/(xy)$, and both
sides use each entry of each quadruple once. Hence the same
phase occurs on both sides. A nonzero discrepancy has norm
divisible by $p^2$. Apply [the local inequality (5)](list-local-heights.md#4-a-finite-replacement-for-the-limit-over-primes)
to pairs of differences, taking the exponent of the quotient
of their endpoints as chord index. Unit phases have no effect.
The integer computation gives $C_4<2^{450}$ for a pair with no
antipodal chord and $C_4<2^{561}$ otherwise. It uses the seven
previous spacing representatives and 128, with all partner
spacings through 128. Thus a nonzero discrepancy would require
$$
 p^8\le \prod C_4 <2^{2\cdot450+2\cdot561}<2^{4\cdot508}<p^8 .
$$
This proves the claim. Proportionality recovers the original
pairing if it was changed. In particular we can apply common
odd powering and reduce the equality to **any** prime with
256th roots of unity.

## 3. The slope table

Use common odd powering to take the exponent of $e$ to
$d\in\{1,2,4,8,16,32,64,128\}$. As $a$ varies this permutes
the possible marks. The [finite calculation](../../../scripts/probes/probe_list_palette_stars.cpp)
takes $q=2013265921$ and $z=31^{(q-1)/256}$ modulo $q$. It
verifies primality and order. At each mark, count (2) by its
reciprocal in this field. Equality in the original field implies
equality here by §2. Different groups may merge. This only
increases the sum of the largest group sizes at a fixed number
of available slopes.

Two groups can be set aside before this step. If $a=e$, the
diagonal $u=y$ has slope 1. If $a=e^{-1}$, $u=y^{-1}$ has
slope $-1$, by $t_{1/y}=1-t_y$. Each is a complete group in the
original field. When both apply they are disjoint, since then
$y=-1$ is excluded. Charge 32 degrees for each such group,
the maximum possible for one vertex, taking one of the 33 slots
each time. This is safe even if a group is unused, since a slot
elsewhere also costs at most 32. From the remaining groups use
the largest sizes, padding by ones if needed. Divide by two and
round up to obtain an edge bound $C_e(a)$.

| $d$ | Maximum | 221st largest | Sum of largest 221 | $\sum_a (C_e(a)-42)_+$ |
|---:|---:|---:|---:|---:|
| 1 | 80 | 39 | 8761 | 124 |
| 2 | 80 | 39 | 9105 | 220 |
| 4 | 80 | 39 | 9089 | 220 |
| 8 | 80 | 39 | 9089 | 220 |
| 16 | 80 | 39 | 9089 | 220 |
| 32 | 80 | 39 | 9087 | 220 |
| 64 | 80 | 40 | 9290 | 196 |
| 128 | 94 | 33 | 7916 | 100 |

If $M$ is the number of messages and $N=\binom{254}{31}$, a
per-message edge cost $E$ gives, by counting extensions of
31-sets, the inequality
$$
 (2112t-E)M\le 2t(t+1)N\qquad (t\in\mathbb Z). \tag{3}
$$
The scalar case follows with $E=9290$ and $t=9$.

## 4. Allowing arbitrary other colours

For every $c\in P$ choose any affine copy $D_c$ through $c$. Take
each $a\in\mu_{256}\setminus\{1\}$ and each unordered pair of
distinct labels $y,z\notin\{1,a\}$ from the group. Count the slopes
$\alpha\ne0$ for which
$$
 c+\alpha(t_y-t_a),\quad c+\alpha(t_z-t_a)
$$
are both in $P$ and at least one is outside $D_c$. Denote the
sum by $G_c$. This is a statistic of the palette alone.

If a star has degree $d$ with $j$ predictions in the copy, it
contributes $\binom d2-\binom j2\ge d-\max(1,j)$ to this count.
There is no reuse within a fixed message because the slopes
at a mark are distinct. The sum of the $\max(1,j)$ costs is
covered by the slope table before rounding, since the table
allows at least one degree in every slot. Rounding up in §3 ensures the sum
of these degrees at a mark is at most $2C_e(a)$.
Consequently the edge count for a message is at most
$9290+G_c/2$.

If each $G_c\le6000$ this gives $M<0.992B$ by (3) with $t=12$.
In general (3) holds with the mean cost. At $M\ge B$ it requires
$$
 \mathbb E_f G_{f(1)}
 \ \ge\ 2(2112\cdot12-9290)-4\cdot12\cdot13\,N/B
 \ >6209.
$$

For example, take disjoint translated copies or subsets of copies
such that no triple as above uses more than one block, where the
triple includes the center. Then $G_c=0$ for the containing copy.
This is possible even with $2^{22}$ colours. Start with indexed
subsets totaling at most $2^{22}$ elements and shift each block
independently and uniformly. Each mixed triple of indices and
choice of ordered labels gives one nontrivial linear equation on
the shifts, since a block occurring once has nonzero coefficient.
The probability of any such equation is at most
$255\cdot254\cdot253\,(2^{22})^3/p<2^{-164}$.
Coincidences between blocks have probability at most $2^{44}/p$
in total.

## 5. Why a single coordinate often suffices

At any mark with some exchange we can use a coordinate in which
the residual is nonzero. If we could use one coordinate throughout,
the scalar bound would follow. Using a different coordinate each
time without any other information would allow up to 94 edges at
every mark, too many for (3).

First reduce the number of coordinates. Interpolate $w$ on any
fixed 32 sites by a vector polynomial $F_0$. The residuals
$w(x)-F_0(x)$ span a space of dimension at most 222. Every
$f-F_0$ has all coefficients in this space by interpolation on
32 hits. Therefore at most 222 of the **original** coordinate
functionals suffice to separate these polynomials and residuals,
by choosing a basis of the restricted coordinate functionals.
Keeping original coordinates preserves the grid assumptions.
If the space is zero there is at most one message.

In one retained coordinate group messages by their scalar
polynomial. Write $m$ for the size of its full agreement set in
that coordinate. Distinct scalar polynomials have agreement sets
intersecting in at most 31 labels. The number with a fixed size
$m$ is at most
$$
 J(m)=\min_j\frac{\binom{254}j}{\binom mj}
 \frac{(254-j)(m-31)}{(m-j)^2-(254-j)(31-j)},
$$
using $0\le j\le31$ with positive denominator. Indeed, fix $j$
common labels and remove them. For $q'$ remaining sets, Cauchy
on point multiplicities gives
$$
 \frac{q'^2(m-j)^2}{254-j}
 \le q'(m-j)+q'(q'-1)(31-j).
$$
Count the choices of the common labels. Each scalar polynomial
accounts for at most $\binom m{32}/33$ vector messages since
their 32-subsets of selected hits are disjoint. Discard messages
with $70\le m\le142$ in any retained coordinate. Their number
is bounded by
$$
 222\sum_{m=70}^{142}J(m)\binom m{32}/33 < 0.00645 B.
$$
In a coordinate, at most one scalar polynomial can have $m\ge143$
since $2\cdot143-254=32$. At most one vector message has this
property in every retained coordinate.

Now each remaining message has **one coordinate** with $m\le69$.
Use it at every mark where it has an error. At the other marks
with an exchange use any retained coordinate with an error.
There are at most $69-33=36$ such changes, and each mark
can be charged 42 plus an excess of at most 52. The first
coordinate's total excess over 42 is at most 220 by §3.
This argument also works if each coordinate is normalized at
a different query label, since the first coordinate sees a
subset of distinct marks and we use a pointwise bound elsewhere.
Consequently
$$
 E\le 42\cdot221+220+52\cdot36=11374.
$$
With $t=11$ in (3), restoring both discarded groups gives
$M<0.931B$.

## 6. Combining grids inside a scalar alphabet

There is a different way to get many colours. Take a fixed set
$A\subset D^r$ of tuples. Project by a linear functional $L$
to the scalar palette $P=L(A)$. Call an equality
$$
 L(u-c) R_a(Q')=L(v-c) R_a(Q),\qquad c,u,v\in A
 \tag{4}
$$
accidental if the two vectors *before* applying $L$ are unequal.
Here $R_a(Q)=r_a(x)r_a(y)$ for a pair $Q=\{x,y\}$ outside
$\{1,a\}$. Allow all marks $a$ and both pairs in the full grid.

Assume there are no accidental equalities. Choose a representative
tuple for each predicted colour. At a mark with at least one
exchange take a first edge $Q$, its prediction representative $u$
and the center representative $c$. Some coordinate of $u-c$ is
nonzero. Apply (4) to this first edge and each other edge $Q'$.
All predictions at this mark then satisfy (1) in that coordinate
of the representatives, with one common nonzero scale. We can use
the scalar slope table even though the representatives need not
be the values of vector messages. The coordinate may depend on
the mark. The sum of positive excesses over 42 costs at most 220
per coordinate. Hence
$$
 E\le42\cdot221+220r .
$$
For $r=14$ this is 12362, giving $M<0.998B$ at $t=12$. For $r=9$
it is 11262, giving $M<0.916B$ at $t=11$.

Each possible accidental equality has probability $1/p$ for a
uniform linear functional. A union bound costs at most
$$
 \frac{255\binom{254}{2}^2 |A|^3}{p}.
$$
This is below $2^{-150}$ for $|A|\le2^{22}$, and below one
even for $A=D^9$. The condition implies injectivity on $A$
by taking $Q=Q'$ in (4). This proves the existence claim.

### A test the product example defeats

Take $A=D^2$ with a projection avoiding all accidents. This
palette has only 65,025 colours. For every colour, the two
coordinate lines through its representative give two affine
copies of $D$ meeting just at that colour by injectivity.
Any choice of $D_c$ in §4 has only 254 other slots. Thus
on at least one line it contains at most 127 other points. At the mark corresponding to its center,
all unordered pairs of its other points give slopes in §4,
and all but at most $\binom{127}{2}$ are mixed. Hence for
every $c$ and every choice of copy,
$$
 G_c\ge \binom{254}{2}-\binom{127}{2}=24130 .
$$
Yet the two-coordinate estimate gives $E\le9722$ and a list
below $0.802B$ by (3) at $t=10$. A high count of mixed triples
can coexist with a strong upper bound on the list. Retaining the
common scale across disjoint pairs in (4) makes the difference.

The construction is also a warning about the remaining gap.
One can encode arbitrary small scalar alphabets in a higher
dimensional cube by using two values per coordinate and choosing
the coefficients freely. This does not preserve (4) in reverse.
The topology of the actual exchange graph determines which
equalities would have to lift. We have no general argument for
their simultaneous lifting.

## 7. A single set of integers that works simultaneously at all primes

The constraint on triples also gives a different statement without
a prescribed form of the scalar palette. Write $h=2^{22}$. Draw
$h$ distinct integers uniformly without replacement in
$[0,p_{\rm BLS})$. With probability greater than $1-2^{-1220}$,
**the same integers**, used as the prediction set in every eligible
field, keep the scalar list below $B$ for every received word on
every 254-label data set. The prime, word and missing query label
can all be chosen after the integers.

Here is the structural reason. At any one prime, introduce one
formal variable $X_c$ per colour. For every star with two different
neighbors $y,z$ at a mark $a$, name the two predicted colours
$d,e$ and impose the actual equation
$$
 (X_d-X_c)(t_z-t_a)=(X_e-X_c)(t_y-t_a). \tag{5}
$$
The three colours are distinct and all three coefficients are
nonzero. If the row rank is $k$, choose $k$ pivot variables, so
there is no nonzero row combination supported entirely on the
remaining variables. Discard messages using the pivot colours.
For one fixed colour the 31-subsets of selected hits are disjoint,
since agreement at the query supplies a 32nd interpolation site.
Thus each discarded colour costs at most $N/528$ messages.

There is no remaining star of degree two or more. Every remaining
mark costs at most 16 edges on 33 sites. By (3) with $E=3536$ and
$t=4$ the remaining population is below $0.338B$. Even adding eight
discarded colours costs in total less than $0.967B$. Hence an
overflow requires **at least nine linearly independent equations**
of the form (5). This is independence of linear equations in the
colours, a different property from independent cycles in a graph.

At each prime fix any generator after normalizing the query to 1.
There are fewer than $2^{24}h^3$ choices of a row, by the three
nonquery labels and three colour indices. For nine independent
rows reveal the nonpivot integers first. The remaining integers
have prescribed residues and at most one representative each.
The probability is at most $(p_{\rm BLS}-h)^{-9}$. Union bounding
over ordered rows and even over $2^{256}$ possible primes gives
$$
 2^{256}\left(\frac{2^{24} h^3}{p_{\rm BLS}-h}\right)^9
 <2^{256-9\cdot164}=2^{-1220}.
$$
The argument does not assume that labels, selectors or lists are
random. It does assume that the prediction set is sampled. An
adversary choosing those integers could deliberately impose (5).

### A simultaneous bound at every positive width

Use the same random palette, allowing an arbitrary invertible affine
change in each coordinate, at a **common** query site. With probability
greater than $1-2^{-520}$ the list is below $0.884B$ for every positive
width, every eligible prime, every word and every choice of data
and query labels.

To prove this, choose for every message and mark with edges a
coordinate with nonzero residual. Undo its affine change. Collect
the equations (5) from all stars in these coordinates, in variables
indexed by the **same** integer palette. The coordinate choice stays
fixed across the whole graph at the mark. If there is no star of
degree four or more, the cost is at most $221\cdot49=10829$.
This suffices by (3) with $t=11$.

Otherwise choose four neighbors on a star. Together with the
center prediction they give five distinct colours, forming an
affine copy of five reciprocal labels. Their values are determined
by any first two of them, with the correspondence to labels fixed.
The three equations comparing the other three with these first two
are independent, since each adds a new variable.

If these span all the rows, *every* star of degree at least two
has all its colours among those same five. Indeed any comparison
using a different colour has a nonzero coefficient outside their
support. Fix the affine copy of $D$ containing these five, using
the initial correspondence. At any mark having some star of
degree at least two, §3 now applies with one of just five possible
center labels. Stars of degree zero or one are already paid by
the one degree allowed per slot. At marks with only isolated
edges the cost is at most 16. Since the query site is common,
the same exterior label cannot be used twice in any one profile.
Thus $E\le42\cdot221+5\cdot220=10382$, also sufficient.

Failure therefore requires the chosen configuration of five and
**one additional independent row** of (5). There are fewer than
$2^{40}h^5$ ordered choices of the five labels and five colours,
and at most $2^{24}h^3$ choices of the extra row. The same pivot
argument with four independent equations at one prime bounds the
probability of failure over all the primes by
$$
 2^{256+40+24} h^8/(p_{\rm BLS}-h)^4 < 2^{-520}.
$$
Width is absent from the count because every witness uses a
finite list of equations on the same scalar variables.

## Checks and scope

Run `python3 scripts/probes/probe_list_palette_stars.py` for the
[height and budget checks](../../../scripts/probes/probe_list_palette_stars.py)
and compilation and replay of the C++ table. The
[Lean lemmas](../../../ArkLib/Research/ProximityGap/Frontier/ListPaletteStars.lean)
treat the pairing identities, distinct slopes, numerical costs
and parts of the projections. The argument uses the
[integer count](../../../ArkLib/Research/ProximityGap/Frontier/ListPalettePlanes.lean)
as a separate result. The finite-field enumeration, height transfer,
and derivation of the population hypotheses are outside the
formalization. The scalar and vector bounds here use 254 data
labels and a constraint at a missing label. They do not give
the Grand list threshold for unrestricted physical words.
