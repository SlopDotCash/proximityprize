# Six crossings among eleven four-hit words

**Lemma.** Let $S_1,\ldots,S_{11}$ be four-element subsets of a
sixteen-element set, with $|S_i\cap S_j|\le1$ for $i\ne j$. Some pair
$S_i,S_j$ has at least six other sets meeting both at **distinct**
sites. This holds whether or not all sixteen sites are used.

[SixCrossingSets.six_crossings](../../../ArkLib/Research/ProximityGap/Frontier/SixCrossingSets.lean)
proves this lemma from the marked sets. Its
[counting argument](../../../ArkLib/Research/ProximityGap/Frontier/SixCrossingCounts.lean)
handles the two multiplicity cases separately. The geometric exclusions
after selecting the anchors are still external computations.

Call such a third set a crossing of the pair. If the pair meets, the
common site cannot be either of the crossing's two sites. Crossings
can share an endpoint with one another, but two crossings cannot use
the same two endpoints. All counts below concern only the chosen sets.

## Counting pairs

Let $v_a$ be the number of sets containing site $a$. Write $N_i$ for
the indices of sets disjoint from $S_i$, $s_i=|N_i|$, and
$c_{ij}=|N_i\cap N_j|$. These are the neighbourhoods, degrees and
common-neighbour counts in the graph whose edges are disjoint pairs.
Every set through $a$ uses three distinct further sites, disjoint from
the further sites of the other sets through $a$. Thus $v_a\le5$.

For each $i$, the ten other sets either miss $S_i$ or meet it once.
Consequently
$$
 s_i=10-\sum_{a\in S_i}(v_a-1)=14-\sum_{a\in S_i}v_a.
$$
There are $44$ marks. Summing over sites, including unused ones, gives
$$
 \sum_a v_a(v_a-1)=110-\sum_i s_i,\qquad
 \sum_a(v_a-2)(v_a-3)=30-\sum_i s_i.                     \tag{1}
$$
The second identity follows from the first by subtracting $4\cdot44$
and adding $6\cdot16$. Each summand on its left is nonnegative.

For a disjoint pair, $N_i\cup N_j$ includes both indices, and its
complement consists precisely of the crossings. For a pair meeting
at $a$, the same complement includes the $v_a$ sets through $a$,
which must all be discarded. The crossing count is therefore
$$
 \begin{cases}
  11-s_i-s_j+c_{ij},& S_i\cap S_j=\varnothing,\\
  11-v_a-s_i-s_j+c_{ij},& S_i\cap S_j=\{a\}.
 \end{cases}
$$

Assume for a contradiction that every count is at most five. Then
$$
 \begin{aligned}
 s_i+s_j&\ge6+c_{ij} &&\text{for disjoint pairs},\\
 v_a+s_i+s_j&\ge6+c_{ij} &&\text{for pairs meeting at }a.    \tag{2}
 \end{aligned}
$$

## A site used five times

The five sets through this site partition the other fifteen sites
into five triples. Each of the six outside sets uses four distinct
triples, so it misses exactly one of the five sets. Let $r_i$ count
the outside sets missing the $i$th set through the site. For these
five sets $s_i=r_i$ and $\sum r_i=6$.

At most one $r_i$ can vanish, since two zeros contradict the second
line of (2) at a site of multiplicity five. Hence $\sum r_i^2\le12$.
Indeed at least four entries are positive, and moving units from a
smaller positive entry to a larger one increases the sum of squares
whenever that move leaves at least four positive entries. The maximum
is attained at $(3,1,1,1,0)$ up to order.

An outside set missing set $i$ has degree at least $6-r_i$ by the
first line of (2). Thus
$$
 \sum_i s_i\ge6+\sum_{i=1}^5 r_i(6-r_i)\ge30.
$$
But the site used five times contributes six to (1), giving
$\sum_i s_i\le24$. This rules out multiplicity five.

## All site multiplicities at most four

Let $r$ count sites used four times. By (1),
$\sum_i s_i\le30-2r$. Let $b,o,z,t,x$ count sets of disjointness
degrees $0,1,2,3,\ge4$, respectively, and let $y$ count the sets of
degree at least five. In particular
$$
 b+o+z+t+x=11,\qquad y\le x.
$$

Two sets of degree zero cannot coexist, nor can a degree-zero and a
degree-one set, by the second line of (2). Thus $b\le1$ and $bo=0$.
A set of degree one misses a set of degree at least five. Two
degree-one sets cannot miss the same set. They would meet each other
by the first line of (2), and their common neighbour would force
$v_a\ge5$ by the second. This proves $o\le y$.

We need both a lower and an upper bound on $z$.
The sum of degrees is at least
$o+2z+3t+4x+y=33-3b-2o-z+x+y$. On the other hand every edge from
a vertex of degree one or two goes to a vertex of degree at least
four by (2). Those high-degree vertices must therefore account for
at least $o+2z$ incidences, in addition to the $o+2z+3t$ incidences
at the lower-degree vertices. Comparing both estimates with $30-2r$
and eliminating $t$ gives
$$
 3+2r+x+y-3b-2o\ \le z\ \le 3x-3-2r+3b+o.                \tag{3}
$$

**If $b=1$**, then $o=0$. The four multiplicities on the degree-zero
set sum to fourteen. With at most one four they would sum to at most
thirteen, so $r\ge2$. Now (3) gives $2r+x\le z\le3x-2r$, whence
$x\ge2r$. Thus $z+x\ge6r\ge12$, whereas $z+x\le10$.

**If $b=0$**, use $y\ge o$ in (3). We obtain
$$
 3+2r+x-o\le z\le3x-3-2r+o.
$$
Since $z+x+o\le11$, the lower bound gives $x\le4-r$. Comparing the
two bounds gives $x\ge3+2r-o$, hence $o\ge3r-1$. Combining this
with $o\le x\le4-r$ gives $4r\le5$. Only $r=1$ and $r=0$ remain.

* **One site used four times.** Here $5-o\le x\le3$ and $o\le x$,
  so $x=3$ and $2\le o\le3$. Also $z\ge8-o\ge5$. Every degree-one
  set contains the unique site of multiplicity four, since its four
  multiplicities sum to thirteen. The $o$ degree-one sets miss
  distinct members of the three high-degree sets. Each degree-two
  set misses two of those same three sets, so shares a missed set
  with at least one degree-one set. The two sets must meet since
  their degrees sum to three. By (2) their common neighbour forces
  $v_a\ge6+1-3=4$ at the meeting site. Thus all $z$ degree-two
  sets contain the unique site used four times, impossible for $z\ge5$.

* **No site used four times.** Now $o=0$, since four multiplicities
  at most three cannot sum to thirteen. Thus $3\le x\le4$.
  If $x=3$, (3) gives $z=6$ and $y=0$, leaving $t=2$. The three
  degree-four vertices have all twelve incidences used by the six
  degree-two vertices. The two degree-three vertices cannot connect
  to degree-two vertices by (2) and have only each other left.
  If $x=4$, the bounds $z\ge3+x$ and $z+x\le11$ give $z=7$.
  There are only $\binom42=6$ possible pairs of high-degree
  neighbours. Two degree-two sets have the same pair. They meet
  since their degrees sum to four, and (2) with $c_{ij}=2$ forces a
  site used at least four times, again impossible.

This proves the lemma.

## Consequence for four agreements at length sixteen

Suppose eleven distinct affine messages agree with one received word
at four or more of sixteen distinct evaluation coordinates. Mark any
four hits on each message. Two distinct messages cannot share two
marks, since two evaluations determine an affine polynomial. This
also holds for vector-valued affine messages, by applying uniqueness
coordinatewise.

For the pair supplied by the lemma, each crossing is determined by
one marked point on each of the two messages. When the marked sets
are disjoint there are at most $4\cdot4=16$ endpoint pairs. When
they meet there are at most $3\cdot3=9$, after removing their
common point. At least six **different** endpoint pairs must give
other messages in the list. Each of those messages needs two more
marks outside the union, since it already shares one mark with each
member of the pair. Disjoint marked sets can still have unmarked
agreements, so a search using this reduction must allow them.

[TenSmoothLines.lean](../../../ArkLib/Research/ProximityGap/Frontier/TenSmoothLines.lean)
gives ten words at four agreements on smooth length-sixteen domains.
The lemma restricts what an eleventh word would require. Whether the
resulting configurations can be realized on a particular grid still
requires a geometric or arithmetic argument.
