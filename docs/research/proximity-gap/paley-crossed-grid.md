# Crossed determinant products with two moving sides

Assume weak Bombieri–Lang over number fields, as in
[the parity-cover grid estimate](paley-grid-moments.md). The argument
here uses that note's family and grid induction. It counts a single
square condition on a **complete bipartite** product. Both sets of
variables contribute to the saving.

Fix a number field $K$ and even integers $r,s$. At each of $r+s$
positions take any grid in $\mathbb P^1(K)$ of size at most $b\ge1$.
For $c\in K^\times$ count the tuples with $x_1,\ldots,x_r$ distinct,
$y_1,\ldots,y_s$ distinct, and
$$
                c\prod_{i,j}[x_i,y_j]\in K^{\times2}.
$$
Here $[x,y]$ denotes the determinant of homogeneous lifts. The condition
is independent of the lifts by evenness, and it excludes all cross-side
equalities. For each integer $6\le h\le\min(r,s)$ the count is
$$
           O_{K,r,s}\left(
           b^{2h+\lfloor (r+s-2h)2h/(3h-2)\rfloor}\right).            \tag{1}
$$
This is uniform in the grids and the nonzero twist. For balanced
large $r,s$ take $h$ of order $\sqrt{r+s}$, giving exponent
$2(r+s)/3+O(\sqrt{r+s})$. Holding one whole side fixed and applying
the original grid bound costs approximately $3(r+s)/4$ at equal
sizes. For example $r=s=64$, $h=9$ gives exponent $97$, compared
with $64+\lfloor64\cdot64/(2\cdot62)\rfloor=97$ by direct
conditioning. At $r=s=128$, $h=9$ gives $189$, compared with $193$.

## The branch count

Fix the first $h$ variables on each side, spending $b^{2h}$.
Call these anchors. Each remaining variable $t_i$ has $h$ protected
roots given by the opposite anchors. Let $D_i$ be the pullback
of this reduced degree-$h$ divisor to any smooth projective model
of a geometric piece of the open parity cover. Write $H_i$ for
the pullback of $\mathcal O(1)$. Other factors may have one or two
moving variables. In the induction, after any further positions
are fixed, the additional unary factors are determinants with
the newly fixed points of the other side. Their roots are disjoint
from the protected roots in the same coordinate because all fixed
points are distinct. Keep the original anchors throughout. The
multidegree at every variable remains even, so a parity cover is
defined also at infinity after using the appropriate line bundle.
The open restrictions continue to exclude all equalities and zeros.

Put $\theta=2h/(3h-2)$. As in the grid proof, if every nonempty
coordinate subset $S$ has projection rank $>\theta |S|$, we can
choose a rational distribution on bases $I$ with all
$\pi_i=\Pr(i\in I)>\theta$. We show that this makes the piece of
general type. For a prime divisor $E$ on its smooth projective model
write $e_i=\operatorname{ord}_E D_i$ and $u=\sum e_i$. Write $R_I$
for the Jacobian divisor of projection to the basis. We claim
$$
             \mathbb E R_I\ \ge\ \sum_i (\pi_i-2(1-\theta))D_i.           \tag{2}
$$

For $u=0$ this is immediate. For $u\ge2$ the wedge of differentials
gives the lower bound $\sum_i \pi_i e_i-1$ at $E$, sufficient since
$\theta\le3/4$.

For $u=1$ there is one protected encounter, say at $i$, of multiplicity
one. In local trivializations all determinant factors are regular.
Their total order along $E$ is even by the square relation in the
function field, since changes of trivialization have even order. Thus
there is at least one more vanishing factor.

* If unary at $j$, then $j\ne i$ by disjointness of the two sets
  of roots. The coordinates $i,j$ both specialize to constants.
* If binary at $j,k$, then their specializations coincide. If $i$
  is among them, both specialize to the protected constant.
  Otherwise the three coordinates satisfy $t_i=\text{constant}$
  and $t_j=t_k$ along $E$.

In either case, for every basis containing all the indicated (at
most three) coordinates, $E$ maps to codimension at least two in
the basis target. Its Jacobian vanishes along $E$: the differential
on the divisor has rank at most $\dim X-2$, and the normal direction
can add at most one. This reasoning uses projective equalities,
so includes exceptional divisors and poles of affine charts.
By the union bound the probability of such a basis is at least
$\pi_i-2(1-\theta)$. This proves (2).

Averaging the canonical formula and using $D_i\sim hH_i$ gives
$$
 K_X\sim_{\mathbb Q}\sum_i\big((h-2)\pi_i-2h(1-\theta)\big)H_i
             +\text{effective}.
$$
Every coefficient is positive because $(3h-2)\theta=2h$. The sum
of the pullbacks is big by generic finiteness to the image.

## Uniformity and iteration

Use the finite-type induction of the grid proof on the open cover
and its auxiliary locally closed pieces. For general-type pieces
the [fibered power theorem of Abramovich, Theorem 0.1](https://arxiv.org/pdf/alg-geom/9604024#page=1)
and weak Bombieri–Lang give the same proper cuts of bounded
complexity. To apply the complex statement over a finite extension,
spread out a smooth projective target model and the dominant map over
a finite-type subalgebra of $\mathbb C$ over the field of definition.
Spread out also finitely many sections of a fixed pluricanonical
bundle giving a generically finite map on the target. After shrinking,
the target is smooth and geometrically integral and both rational
maps retain their image dimensions by constructibility. Taking a
closed point gives a finite extension over which the target is still
of general type and the map dominant.

If a nonempty subset $S$ has projection rank $\le\theta|S|$, the
projected grid costs $O(b^{\lfloor\theta|S|\rfloor})$ uniformly.
Fix those entries, absorb all nonzero constants in the twist and
retain the complementary determinant condition. No protected
root has been lost, so induction on the number of moving coordinates
costs $O(b^{\lfloor\theta(m-|S|)\rfloor})$ for $m$ initially
moving coordinates. The argument allows either side to be empty
at this point. The floors combine to give (1).

This is a conditional square count over number fields. It is
independent of any zero-free half-plane and does not provide a bound
for arbitrary sets at one fixed prime.
