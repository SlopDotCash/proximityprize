# A common partner set can require almost every posterior

This is a written result on the [paired-product distribution](paley-paired-products.md).
The [adaptive dictionary criterion](paley-dictionary.md) gives a sufficient
condition for cancellation. Here is a limitation even with **one common set**
for all anchor pairs.

Let $p$ run through odd primes and $n=p^{α+o(1)}$ with $1/3<α<1/2$.
Choose $B$ uniformly from the $n$-subsets of the field. With probability
$1-o(1)$ the conclusion below holds simultaneously for **every**
$n$-set $A$ disjoint from $B$, every first anchor $a∈A$ and every
dictionary of $R$ probability vectors on $A∖\{a\}$.
As usual $b$ is uniform among the other anchors and $c,d$ are
independent uniform members of $B$. After seeing $a$ and the output
$Y=M_{ab}^{-1}(M_{ab}(c)M_{ab}(d))$, one may select any vector in the
dictionary. If $R=o(p)$, the mean total variation distance from the
conditional law of $b$ tends to **one**. There are at most $p$ relevant
outputs for each first anchor, so $p$ entries suffice for zero error.

Thus any proof using small dictionaries in total variation must exploit
a special property of rectangles with a large bias. The random sets
here already have cancellation by elementary sampling bounds. The result
does not rule out methods which approximate only a signed test.

## Coordinates and three estimates

Fix $a∉B$. Use coordinates
$$
 C=(c-a)^{-1},\quad D=(d-a)^{-1},\quad t=b-a,\quad
 z=(Y-a)^{-1}=C+D-tCD=:F_t(C,D).
$$
Infinity corresponds to $z=0$. The identity follows by expanding
$1-tz=(1-tC)(1-tD)$. Write $U=(B-a)^{-1}$ and use only nonzero $t$
with $1/t∉U$. Define $N_t(z)$ to count the ordered pairs in $U^2$
giving $z$, and $S_t$ to be its support. At a fixed $a$ any prescribed
$v$ distinct nonzero coordinates have probability at most $(n/p)^v$
of all being present and $a∉B$. This follows by going back to the
corresponding distinct sites of $B$. All constants below may depend on $α$.

We prove the following estimates simultaneously for all admissible parameters
with probability $1-o(1)$ over $B$.
$$
 \max_{a,t,z}N_t(z)≤K,\quad
 \sum_z N_t(z)N_u(z)≤K n^4/p\quad(t≠u),\quad
 \left|\bigcap_{i=1}^r S_{t_i}\right|≤H                         \tag{1}
$$
for some constants $K,H,r$ and all distinct $t_1,\ldots,t_r$ at a common $a$.

**Multiplicity.** For given $a,t,z$, each $C$ determines
$D=(z-C)/(1-tC)$, an involution on the participating vertices.
There are at most two loops. Distinct unordered nonloop pairs are
disjoint. The probability of $l$ such pairs is at most
$p^l(n/p)^{2l}$. Choose a fixed $l$ with $l(1-2α)>4$ and take a
union bound over at most $p^3$ parameters.

**Pair collisions.** Fix $a,t,u$ with $t≠u$, both nonzero.
Count ordered solutions $F_t(C,D)=F_u(E,G)$ with all four coordinates
in $U$ and avoiding $1/t,1/u$. Count zero if $a∈B$.
For $m=\lceil20\log p\rceil$ expand the $m$-th moment, exposing the
quadruples in order. At each step there are at most $4m$ old values.
If $v≥1$ distinct values are fresh, there are
$O((4m)^{4-v})$ patterns including the assignments of the old values,
and at most $2p^{v-1}$ assignments of fresh values for each pattern.

For the last claim, fix all but one fresh value. A singleton has nonzero
linear coefficient. A value repeated on one side has nonzero quadratic
coefficient even if it occurs on the other side once. If it fills both
sides the quadratic coefficient is $u-t$. A value $x$ occurring once
on each side must solve $x(uw-ty)=w-y$ for fixed partners $y,w$.
An identity would give $w=y$ and $(u-t)y=0$, impossible. These cases
cover every multiplicity.

Pay $(n/p)^v$ at each step for the new vertices. This uses the bound
on the probability of the union of all the assigned vertices, without
assuming independence between quadruples. With no fresh values use
$(4m)^4$ possibilities. The moment is at most
$$
 \left((4m)^4+O\left(\sum_{v=1}^4(4m)^{4-v} n^v/p\right)\right)^m
 ≤ (K_0 n^4/p)^m
$$
for some constant $K_0$, since $n^4/p$ grows polynomially.
Markov at $2K_0n^4/p$ and a union bound over at most $p^3$ choices
prove the middle bound.

**Many distinct supports.** Choose $r$ so large that
$(1/2-α)v_0>3$, where $v_0$ is the least integer with
$r≤v_0+v_0(v_0+1)/2$. Put $m=r+2$ here. For fixed $a,t_1,\ldots,t_r$,
a common label has a witness consisting of one unordered pair for each
$t_i$, allowing loops. All $r$ edges are distinct since $CD≠0$.

Suppose there are more than $H$ common labels. Choose $m$ rows of
witnesses successively. At each step let $V$ consist of all previously
used coordinates, at most $2rm$ values. Exclude the following labels.

* Exclude previous labels and all outputs of edges with both ends in $V$.
* Exclude labels where two distinct functions
  $z↦(z-C)/(1-t_i C)$ with $C∈V$ agree. They are distinct affine
  functions, since the slope and intercept recover $C$ and then $t_i$.

At most $m+r(2rm)^2+(2r^2m)^2$ labels are excluded, so use this as $H$.
Each retained edge has at least one fresh vertex, and each fresh vertex
is joined to at most one old vertex. Thus if $v$ vertices are fresh,
$r≤v+v(v+1)/2$ and $v≥v_0$.

For a fixed label and incidence pattern, a component of fresh vertices
with a loop or an edge to an old vertex has at most two assignments.
Indeed a loop gives a quadratic and an old vertex determines its neighbor.
Propagation along edges is unique. Every other component has at least
two fresh vertices and at most $p$ assignments. Hence there are
$O_r(p^{v/2})$ choices. There are only constantly many patterns,
including choices of old vertices. Charging all fresh vertices as above,
and allowing $p$ choices for each new label, the union bound is
$$
 O_r\left(p^{r+1+m}(n/\sqrt p)^{mv_0}\right)=o(1).
$$
This proves the last bound in (1).

## From the three estimates to total variation

Fix any admissible $A,a$. Let $w(z)$ be the output law at this first
anchor and $T_z$ the other anchors for which the label is possible.
The conditional output law at a second anchor is $N_t(z)/n^2$.
Expand the collision probability of their average. The diagonal
contributes at most $K/((n-1)n^2)$ and the off-diagonal at most $K/p$,
so $\sum_z w(z)^2=O(1/p)$.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPosterior.lean)
checks the finite mixture and exceptional-mass inequalities used here.
The random-set estimates above and the rest of this proof are written.

Total variation equals one minus the sum of the pointwise minima of
the two probabilities. Bound the mean of that overlap. For each
dictionary entry discard its atoms larger than $1/s$, for $s≥1$.
At each label the selected entry loses at most $s$ possible anchors.
Their true joint mass summed over all labels is at most
$Kps/((n-1)n^2)$ by the first bound of (1).

Fix $0<λ<1$ and $s≥2r/λ$. For a single truncated entry of mass at
most one, at most $H(2/λ)^r$ labels have mass greater than $λ$ on
$T_z$. Indeed draw $r$ times independently, treating missing mass
as a cemetery state. For each such label the probability of drawing
distinct anchors in $T_z$ is at least $(λ/2)^r$, by subtracting at
most $(r-1)/s$ at each draw. Each resulting tuple of distinct anchors
can serve at most $H$ labels by the last bound of (1).

Take the union over $R$ entries and use Cauchy with the collision bound.
For the mean total variation $τ_a$ this proves
$$
 1-τ_a≤λ+\frac{Kps}{(n-1)n^2}
       +O_α\left(\sqrt{\frac{R}{pλ^r}}\right).
$$
For fixed $λ$ take $s=2r/λ$ and send $p$ to infinity, then let $λ$
decrease to zero. The bounds are uniform in $A,a$ and in all choices
of the dictionary and selector. This proves the claim.
