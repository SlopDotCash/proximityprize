# Entire fibres and independent products of coordinates

At half rate put
$$
 n=2^{30},\quad D=2^{29}-1,\quad A=549453955,\quad
 e=n-A,\quad g=A-D,\quad
 B=154095187621958656428822154526901524485.
$$
Here $B$ is the BLS scalar budget at tolerance $2^{-128}$.
On any injective grid of length $n$, take distinct messages of degree
at most $D$ with a common centre and at least $A$ agreements each.
Mark exactly $A$ hits for every message. Work in characteristic zero or
greater than $n$. Use the [secant notation](secant-rank.md) with $M$
messages, their translated span $U$ of dimension $r$, and the span
$V$ of their monic complementary locators of dimension $m=s+1$.
Write $d_V$ for the degree of the base-point-free series of $V$ in
its own rational parameter.

**Theorem, written proof.** If $M>B$ and $r+s=133$, then
$$
 \boxed{d_V\ge s+4,\qquad \dim V^2\ge 2s+5.}                  \tag{1}
$$
Also, for **every** nonconstant rational function $t$ over an
algebraically closed extension of the coefficient field,
$$
                         \dim(V+tV)\ge m+3 .                  \tag{2}
$$
Both statements hold for every marking and every positive finite
interleaving width. By the [degreewise contraction](pp26-sandwich.md)
it suffices to consider $61\le r\le72$. Packing rows with successive
powers of a transcendental preserves hits and distinctness. It preserves
locator rank and can only lower message rank. A decrease at sum 133
would invoke the sum-at-most-132 exclusion, so we use scalar messages
and extend scalars freely in the proof.

The earlier plane count for $d_V\le s+3$ can exceed the budget at
central splits. We use quadratic multiples of the locators and charge
the loss of dimension to pairs of fibres. If the loss is too large,
most message variations must be supported on very few fibres of one
marked set. This case admits a different count by partial subsets.
Neither argument assumes that every unmarked site is an actual error.

## A lemma on products indexed by bases

Let a finite family of vectors spanning a space of dimension $r$ over
an infinite field be partitioned into groups. Give each group $a$ a
linear form $\ell_a$ in three variables, with any at most three of
the distinct group forms linearly independent. A basis contributes the
degree-$r$ product of the forms of its elements, counting repetitions
of groups. Suppose deleting any single group leaves rank $r$.
Let $d_{ab}$ be the rank drop on deleting groups $a,b$. Then the span
of the basis products has dimension at least
$$
             \binom{r+2}2-\sum_{a<b}\binom{d_{ab}+1}2.         \tag{3}
$$

First consider binary linear forms, pairwise independent. Allow
single deletions to drop the rank, by amounts $d_a$. The binary bound
is $r+1-\sum_a d_a$. Both arguments start at rank zero with the
empty product. In positive rank, contract a generic nonzero vector
in the span of a nonzero group $a$. Every basis in the quotient
yields its product times $\ell_a$ in the original span. Indeed, some
element of $a$ completes the chosen representatives to a basis since
the contracted vector is a linear combination of that group. All
generic choices here avoid only finitely many proper subspaces.

In the binary case take a group with $d_a>0$ if possible. Contraction
reduces that drop by one, since the vector can be chosen outside the
span of the other groups. The drops for groups different from $a$
do not change. This gives the claimed bound by induction. If no group
has positive drop, all drops stay zero, and a basis avoiding $a$
gives an extra dimension modulo $\ell_a$.

For three variables take any nonzero group $a$. Single deletions
remain of full rank after contraction. A pair drop away from $a$
is unchanged. For a pair $(a,b)$ with $d_{ab}>0$ the drop decreases
by one. Indeed, deleting $b$ alone leaves full rank, so the span of
$a$ escapes the span outside $a,b$. Zero drops stay zero.
The loss sum in (3) thus decreases by $\sum_{b\ne a}d_{ab}$.
Modulo $\ell_a$ the bases avoiding $a$ contribute at least
$r+1-\sum_{b\ne a}d_{ab}$ by the binary argument on the deletion,
since the projected forms are pairwise independent. Adding these
dimensions proves (3).

## Complete fibres in locator supports

Use [the rational parameterization](secant-rank.md#1-first-remove-linear-series-of-small-degree)
to write, in homogeneous coordinates,
$$
 V=G\,\mathcal H(a,b),\qquad
 t=a/b,\qquad h=\deg t,\qquad d=d_V ,
$$
where $a,b$ are coprime forms of degree $h$ and $\mathcal H$ is
an $m$-dimensional base-point-free space of binary forms of degree
$d$. Then $\deg G=e-hd$ and $s\le d$. In particular $h\le e/s<g$.
If $d\le s+2$, multiplying each locator by $a,b$ gives
$M(r+1)\le\binom{r+s+3}r$ by [subspace separation](shared-locator-rank.md#restriction-to-whole-subspaces).
The numerical check below rules this out. Suppose henceforth that
$d=s+3$, so $\mathcal H$ has codimension three.

Write $L_i$ for locator $i$ and $T_i$ for its marked hit set.
The roots of $L_i$ are exactly the $e$ distinct grid sites outside
$T_i$. Therefore $G$ has $e-hd$ distinct grid roots and the remaining
roots form $d$ entire fibres of $t$, each with $h$ distinct sites.
Indeed each parameter factor of its binary form pulls back to a
degree-$h$ factor of the squarefree locator. This includes the
parameter value at infinity if present. Let $S_i$ be the $d$-set
of parameter values. The fibres so obtained across all labels are
disjoint from the roots of $G$.

Two different labels cannot have a common $(d-1)$-subset of their
$S$-sets. Otherwise the messages agree on at least
$n-\deg G-(d+1)h=A-h>D$ sites. This packing argument also applies
after modifying the sets, provided that all **actual** errors still
lie among the roots of $G$ and the chosen fibres. Dummy positions
representing empty sets of sites are allowed.

## Quadratic multiples

Fix a label $i$. Take the evaluation vectors on $U$ at all sites of
$T_i$ and group them by $t$. Ignore zero vectors. The vector family
has rank $r$, even after any single group deletion, since $A-h>D$.
Every nonzero group belongs to a complete fibre as above. At some
site of the group a message differs from $f_i$ and hence has a
locator zero there. This site lies outside the roots of $G$.

Give each label the space
$$
 P_i=\{L_i\,Q(a,b):Q\text{ a binary quadratic}\}
$$
evaluated on the grid. Its dimension is three since $2h<A$.
All the spaces lie in an ambient space of dimension at most $d+3$
by the binary form representation. A basis of the evaluation
vectors on $T_i$ gives a product of $r$ coordinate functions on
that ambient space. It vanishes on every other $P_j$, since the
nonzero $f_j-f_i\in U$ differs from zero at some basis site,
forcing $L_j$ to vanish there. On $P_i$ the restriction is a
nonzero multiple of the basis product in (3), with forms given by
evaluation of $Q$ at the parameter values. These forms satisfy the
independence assumption by quadratic interpolation.

Let $H_i=\sum_{a<b}\binom{d_{ab}+1}2$ for this evaluation family,
where $a,b$ here index groups. Restricting ambient forms to all the
$P_i$ at once now gives
$$
       \sum_i\left(\binom{r+2}2-H_i\right)\le\binom{r+d+2}r.   \tag{4}
$$
The independent contributions occupy different summands of the
restriction target. In particular (4) uses only the specified
coordinate products, without any hypothesis on intersections of
the spaces $P_i$.

## A graph of rank drops

For fixed $i$, give each pair of groups the weight $d_{ab}$.
This is the dimension of the subspace of $U$ supported on those
two groups when restricted to $T_i$. There is no nonzero vector
supported on only one group. The subspaces for any forest form a
direct sum. Indeed at a leaf only its incident edge can contribute,
and a vector on that edge vanishing at the leaf must be zero.
Delete leaves successively.

For $\ell\ge1$ let $E_\ell$ consist of edges of weight at least
$\ell$, and let $q_\ell$ denote the size of a maximal forest in
$E_\ell$. Taking edges in decreasing order of weight and avoiding
cycles produces a forest containing exactly $q_\ell$ edges from
each $E_\ell$. Therefore
$$
 q_1\ge q_2\ge\cdots,\quad
 \sum_\ell q_\ell\le r,\qquad
 H_i=\sum_\ell \ell\,|E_\ell|.
$$

First suppose that, for every target, all weights are at most $r-2$
and every component of $E_1$ has at most $r-1$ vertices. Write
$T(u)=u(u+1)/2$. A component contributing $u$ to the forest size
has at most $T(u)$ edges. By convexity, since $u\le r-2$ and
$q_\ell\le r$, we have
$$
 |E_\ell|\le f_r(q_\ell):=
 T(\min(q_\ell,r-2))+T(\max(q_\ell-r+2,0)).
$$
For each $61\le r\le72$ the maximum of
$\sum_{\ell=1}^{r-2}\ell f_r(q_\ell)$ on the indicated partitions
is $T(r-2)+6$. The verifier evaluates this small recursion. At level
$\ell$ with previous part $p$ and remaining total $v$, choose
$0\le q\le\min(p,v)$ and add $\ell f_r(q)$ to the optimum at
$(\ell+1,q,v-q)$. Start at $(1,r,r)$ and return zero after level
$r-2$. This leaves at least $3r-6$ dimensions per label in (4),
enough for $M<B$.

Otherwise choose a target $i$ with a larger edge or component.
One of the following holds.

* All of $U$ is supported on at most $r+1$ groups on $T_i$.
  This applies if some component has at least $r+1$ vertices, by
  taking a tree with $r$ edges.
* There is a subspace of dimension at least $r-1$ supported on at
  most $r$ groups there. This follows from an edge of weight at
  least $r-1$ or a tree with $r-1$ edges.

Here support on a group allows any sites within that group.
We only need one such target.

## Compression and extra hits

Include the indicated groups and $S_i$ in a base of $N$ parameter
positions, using $N=d+r+1$ in the first case and $N=d+r$ in the
second. Pad with unused formal parameters if needed. For every
label whose difference from $f_i$ vanishes on $T_i$ outside the
base, all actual errors outside the roots of $G$ are in the base.
Call these the inside labels. We claim their number is at most
$$
 C(N,d)=
 \frac{3\binom{N-3}{d-3}+\binom{N-3}{d-4}}{d}
 +\frac{\binom N{d-1}}{1+(d-1)(N-d+1)} .                      \tag{5}
$$

First count inside labels whose full $S_j$ lies in the base.
Each of their $d$ subsets of size $d-1$ admits a nonzero member of
$\mathcal H$ vanishing there. Distinct labels supply disjoint
collections of these subsets. To count potential subsets, draw
$d-1$ distinct positions uniformly without replacement. Keep the
subspace vanishing on the positions drawn so far. If it ever becomes
zero the draw cannot contribute. Say that after $u$ draws there have
been $b_0$ dependent ones, meaning that the corresponding evaluation
failed to decrease the dimension. Divide the surviving forms by
the $u$ distinct linear factors. The residual degree is $d-u$ and
the dimension is $d-2-u+b_0$. Hence there are at most $3-b_0$
further common roots, by the dimension of binary forms after
removing a common factor. The conditional probability of dependence
is at most $(3-b_0)/(N-u)$.

The count of dependent draws is thus dominated by the number of
marked positions drawn from $N$ with three marked. Couple successive
draws with a common uniform random number whenever the counts are
equal. When they differ, a unit increment cannot reverse the order.
A surviving space after $d-1$ draws needs at least two dependences.
The ordinary hypergeometric count for two or three marked positions
gives the first numerator of (5).

For every other inside label, drop all positions of $S_j$ outside
the base. This loses only unmarked agreements. Extend its remaining
positions arbitrarily to one fixed $(d-1)$-set in the base and use
**all** $d$-sets extending that set. The distinct $(d-1)$-faces of
these extensions consist of the original set and all one-element
replacements. They number $1+(d-1)(N-d+1)$. Counting each shared
face just once matters here. Across different labels the faces are
disjoint by the packing argument, giving the second term of (5).

In the first case this finishes the count. In the second, restriction
of $U$ to $T_i$ outside the base has rank at most one. If nonzero,
all outside labels therefore differ from $f_i$ on **the same nonempty
set of sites** there. These force the same $t_0\ge1$ fibres outside
the base into every such locator. Other missed fibres outside
the base can be dropped because they contain only actual hits.
Here and in (5), the roots of $G$ are kept throughout. Pad to
$d-t_0$ positions in the base and choose just one padding per
outside label. Since the forced fibres are common, the same
one-coordinate packing applies to their base sets. Thus the two
cases give the respective bounds
$$
       C(r+d+1,d),\qquad C(r+d,d)+\max_{0\le j<d} P(r+d,j),
$$
where $P(N,0)=1$ and $P(N,j)=\binom N{j-1}/j$ for $j\ge1$.
Both are below $B$ by the comparisons below. This proves the degree
bound in (1). The [generic-root bound for powers](pp26-squares.md#direct-proof-and-higher-powers)
now gives
$\dim V^2\ge m+\min(d_V,2m-3)\ge2s+5$.

## A different obstruction for every rational pencil

To prove (2), suppose $t=a/b$ is any nonconstant rational function
in lowest terms with $\dim(aV+bV)\le m+2$. In this section $t$
need not generate the locator parameter field. Put
$V_j=\{v\in V:v,tv,\ldots,t^j v\in V\}$. Passing from $V_j$ to
$V_{j+1}$ loses at most two dimensions, since the condition is
$t^j v\in V_1$ and $\operatorname{codim}_V V_1\le2$. Taking
$j=\lfloor s/2\rfloor$ gives a nonzero member. Both $v,t^j v$
have degree at most $e$, hence
$$
         h=\deg t\le e/\lfloor s/2\rfloor<2g .
$$
On every fibre of $t$ the restriction of $V$ has rank at most
two. Indeed, in $aV+bV$ a full $m$-dimensional subspace vanishes
on the fibre, obtained by multiplying by its defining linear
combination of $a,b$. The other coordinate is nonzero throughout.

Now use the planes $P_i=L_i\langle a,b\rangle$ and fix $i$.
For $j\ne i$ write $u_j=y-f_j$. The support of $u_j$ on $T_i$
has at least $g$ sites. If all are in one fibre, call the competitor
exceptional for that fibre. At most $\lfloor A/g\rfloor=43$ fibres
can have such competitors. For a given one, restrict all their
locators to its intersection with $T_i$. Each has at least $g$
zeros there, so any two have a common zero since $h<2g$.
The evaluation at a common zero is nonzero as a functional on the
restricted $V$ because $L_i$ does not vanish. Rank at most two
therefore makes all the nonzero restricted competitor locators
proportional. Choose a site in the overlap of one such competitor,
or any exceptional overlap there if all restrictions vanish.
Its coordinate kills the entire exceptional group on their planes
and is a nonzero linear form on $P_i$.

Use one such coordinate per exceptional fibre, say $b_0$ in all.
The corresponding evaluations are independent on the span of
the error rows, since the chosen error rows restrict to a diagonal
matrix with nonzero diagonal on these sites. Their common kernel
there has dimension at most $r+1-b_0$ and contains $u_i$.
Discard every plane on which the product of the chosen coordinates
vanishes identically. This removes all exceptional competitors,
[even if their error rows are still in the kernel](pp26-fiberrank.md#audit-boundary-and-remaining-gap).
It also removes every competitor outside the kernel, since a nonzero
error at a chosen site forces the locator to vanish there.
Each remaining competitor has overlap on at least two fibres, so
the coordinates of its overlap on $T_i$ span $P_i^*$ on
restriction. The [restriction argument](shared-locator-rank.md#restriction-to-whole-subspaces)
now prescribes arbitrary forms of degree $r-b_0$ on $P_i$ while
annihilating the surviving competitors. Indeed each retained
linear factor cuts the error span properly while preserving
$u_i\ne0$, and after the competitors disappear the remaining
forms extend freely. Multiplication by the $b_0$ chosen factors
is injective on the polynomial ring of $P_i$.

Summing the resulting independent dimensions in degree $r$ gives
$$
                M(r+1-43)\le\binom{r+s+2}r .
$$
Again the right hand side is too small for overflow. This proves
(2), including pencils of height at least $g$.

## Exact checks and scope

[The verifier](../../../scripts/probes/probe_locator_fibres.py)
uses integer and rational arithmetic. The maxima of the integer
floors over the twelve splits are as follows.

| Case | Largest ceiling for the number of labels |
|---|---:|
| $d\le s+2$ | 86218923998960285726185640663701108500 |
| Quadratic multiples, ordinary graph | 117608584208105567239485261355550732850 |
| Compression, all variations | 87818931129187525249051528368026436783 |
| Compression, codimension at most one | 130614679134857349608761014337345257666 |
| Arbitrary pencil with growth at most two | 120347248081882065492800790093082797281 |

It also tests (3) on small finite examples including repeated
groups, checks the partial-subset estimate on explicit polynomial
spaces, and enumerates small common-zero configurations. The
universal statements are written mathematics. These results
restrict the survivors at dimension sum 133. They leave larger
degrees and the unrestricted first failure open.
