# Excluding sixty weak cubic supports by design counts

In the [sixteen-site cubic problem](cubic-pair-closure.md), every weak
family has **at most 59 projective bad labels**. This is a written proof
with a finite incidence search. It applies over every field, on every
injective grid and at every positive finite interleaving width. Rich
heads require a separate bound.

## The equality case

Assume there are sixty weak labels. Use one full support per label.
By the [weak bound of 60](cubic-pair-closure.md#weak-bound-of-60),
the supports form a $2$-$(16,8,14)$ design. Every support has size
eight, every site occurs 30 times and every pair occurs fourteen times.

Four common sites determine a head, the pair of cubic interpolants.
Any two supports sharing four sites intersect in its entire joint core,
by independence of their projective labels. Every support containing
four sites of a core contains the whole core. Hence distinct supports
intersect in at most six sites, and whenever three share at least four
sites, all three pairwise intersections coincide. Distinct cores meet
in at most three sites, and users of one core have disjoint fresh hits
off it.

Suppose a used six-core $K$ has $r$ users. Then $1\le r\le5$ by
disjointness of the fresh pairs. Let $n_j$ count other supports meeting
$K$ in $j$ sites, for $0\le j\le3$. Counting sites and pairs gives
$$
 \sum j n_j=6(30-r),\qquad \sum\binom j2 n_j=15(14-r).
$$
Twice the second sum less the first gives
$$
 240-24r=3n_3-n_1\le3n_3\le15(14-r).
$$
Thus $r=4$ or $5$. Distinct used six-cores intersect in at most two
sites. If they shared three, the fresh pairs of the first would cover
at least one of the other three sites of the second, forcing an
eight-site support to contain the nine-site union. Also the twenty
triples of $K$ have total multiplicity $20r+n_3>120$. **Some triple
in $K$ has at least seven users.**

With no six-core, the mean triple multiplicity is
$60\binom83/\binom{16}3=6$. The alternatives are again a triple with
at least seven users, or a design with every triple used six times.

## A triple with at least seven users

Write the triple as $a,b,z$. In the six-core case take it inside $K$
as above. Remove $a,b$ from their fourteen common supports, obtaining
fourteen rows of size six on fourteen sites. In these rows closure
starts at two common sites and intersections have size at most four.

* **Without a six-core**, all intersections have size at most three.
  Each site has degree at most seven in these rows, as each residual
  pair has at most three users. Use the
  [seven-user enumeration](cubic-pair-closure.md#no-four-line) at $z$
  with excess zero. Complete each of the five representatives by
  adding seven rows avoiding $z$, taking at most one site of any
  double class. Impose the same pair and three-row tests as there.
* **With a six-core**, label $K$ off $a,b$ by $0,1,2,3$, with $z=0$.
  Its $r$ users take the first $r$ disjoint consecutive pairs among
  sites 4 through 13, up to permutation. Choose another $7-r$ users
  of $z$. Each takes five sites off the four-line and no other site
  on it. Among these new users intersections have size at most three,
  since another four-line through $z$ would lift to a second six-core
  containing $a,b,z$. Check closure. Quotient by permuting the $r$
  fresh pairs and flipping each one, also flipping the two unused sites
  if $r=4$. There are twelve starting patterns for $r=4$ and eleven for
  $r=5$. Append seven size-six rows using at most one site of the
  four-line, allowing further users of $z$. Intersections have size
  at most four. Require closure and retain only disjoint four-lines
  each with at least four users.

In both cases reduce the completed families by site permutations.
Degree and intersection profiles only narrow the comparison. To discard
a duplicate the verifier finds a bijection carrying the whole multiset
of rows onto its representative. No subsequent test needs the identity
of $z$ or $K$.

### Restoring the other supports

First add the sixteen supports containing $a$ but missing $b$. Write
them as seven-site subsets of the fourteen sites, with $a$ implicit
in all rows. Then restore $b$ to the original fourteen rows, and test
for thirty more supports missing $a$, now eight-subsets of fifteen
sites with no implicit anchor.

In the first step put $k=3$, in the second $k=4$. A new row meeting
the intersection of two fixed rows in $k$ sites would be forced to
contain the very site it omits. Reject these rows, and reject
intersections larger than $k+2$ with a fixed row. Join two candidates
when they meet in at most $k+2$ sites and satisfy closure with each
fixed row at threshold $k$.

A completion is a clique. In the first step impose three-row closure
also among the new rows, and require that each of the fourteen sites
occurs fourteen times across the thirty supports through $a$. In the
second step even the graph alone has no clique of size thirty.
The verifier recursively selects candidates, keeping only neighbors
and applying any required closure tests. A greedy partition into
independent sets bounds the clique size of each prefix by its number
of colors. Branches are visited from the last candidate to the first,
so only the corresponding prefix is still available at each test.

| Starting assumption | Fourteen rows | Representatives | Completions through $a$ | Final graph orders |
|---|---:|---:|---:|---|
| No six-core | 2,720 | 28 | 1 | 160 |
| Six-core present | 61,296 | 148 | 4 | 110, 110, 110, 120 |

These are counts in the stated relaxations. Neither case admits a
completion. In particular no six-core can occur.

## Every triple used six times

Fix an eight-site support $E$ and let $n_j$ count the other supports
meeting $E$ in $j$ sites. Now $0\le j\le5$, $n_0\le1$, and
$n_5\le16$. Indeed each five-core in $E$ has at most two other users.
The complements of distinct five-cores in $E$ are triples sharing at
most one site. Each of eight sites belongs to at most three such
triples, so there are at most eight five-cores.

Counting subsets of sizes zero through three gives
$$
 \left(\sum n_j,\sum jn_j,\sum\binom j2 n_j,\sum\binom j3 n_j\right)
 =(59,232,364,280).
$$
Trying $0\le n_5\le16$, $0\le n_4\le59$ and solving downwards leaves
exactly three nonnegative vectors satisfying the bounds:
$$
 (0,1,6,2,37,13),\quad (0,2,2,8,33,14),\quad (1,0,0,16,26,16).
$$

If $E$ meets $F$ only at $u$, let $v$ be the unique site outside
their union. Every further support meets $E,F$ in at least seven
sites counted with multiplicity, hence meets each in at least two.
Thus $n_1=1$. Each of the six supports meeting $E$ in two sites
must meet $F$ in five, contain $v$ and omit $u$. Their five-subsets
of $F$ are distinct, since repetition would give a sixth common site
$v$. Their complements in $F$ are six triples containing $u$ and
pairwise sharing at most one site, impossible on eight sites.

Only the last vector remains. Every support has its complement and
lies on eight five-cores each with three users. Let $E,S,T$ be the
three users of one such core $J$. Their fresh triples are disjoint.
The complements of $S,T$ intersect in five sites including $E\setminus J$.
This five-core also has a third user. Its fresh triple must lie in
$S\cap T=J$, since it avoids both complements. That user thus meets
$E$ in at least six sites, a contradiction. It differs from $E$ since
the complementary five-core has two sites outside $E$.

## Replay

Run the [design verifier](../../../scripts/probes/probe_cubic_design.py)
after the [pair-closure checks](cubic-pair-closure.md#reproduction).

```sh
python3 -B scripts/probes/probe_cubic_design.py
```

The incidence searches and the design argument are separate from the
Lean arithmetic for the equality case. This result concerns the weak
sector at length sixteen, with no production-length consequence.
