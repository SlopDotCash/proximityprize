# Four field draws for a three-output fold

At the BLS scalar prime $q$, three simultaneous linear replies per input
row suffice with **four uniform base-field draws** at all four
[pinned list radii](pinned-list-floors.md). No additional mask randomness
or public table is needed. This improves the seed length of the
[quartic extension with a random projection](deep-linear-checks.md).
A separate [higher-moment argument](deep-flat-moments.md) reduces the
reply count to two with a longer seed.

Use the same modified scalar-fold experiment. Inputs are fixed before
the seed, replies arrive before the independent folding coefficients,
and every successful explanation must preserve the selected codeword,
the individual replies and the full chosen support. The overall bound is
$2^{-128}$, including arbitrary finite interleaving width and any number
of independent coefficients with an optional constant term. This
written argument does not change the ordinary MCA or list thresholds.

## The map

Let $n=2^{30}$, $k=nR$, $h=k/4$, $m=6h$. Write
$K=\mathbb F_q[\theta]$ with $\theta^4=5$. Draw a single uniform
$z\in K$, using its four power-basis coordinates. Define
$$
 w(X)=(X-1)^{5h}(X^h-\theta).
$$
Return $f(z)$ modulo the one-dimensional base-field span of $w(z)$.
If $w(z)=0$, use the span of $1$ instead. For an explicit encoding,
take $v=w(z)$ or its replacement, choose the first nonzero coordinate
$v_i$, and return $v_i f(z)_j-v_j f(z)_i$ for the three $j\ne i$.
This is linear in the message, and the kernel is exactly as specified.
The denominator costs $O(\log k)$ multiplications by repeated squaring.

Since $k$ is a power of two dividing $q-1$ and $5$ is a nonsquare,
$X^k-5$ is irreducible. Indeed Frobenius multiplies each root by
$5^{(q-1)/k}$, of order exactly $k$. This also proves irreducibility
at degree four. In particular every root of $X^h-\theta$ has degree
$k$ over $\mathbb F_q$. None is in $K$ and none can be a root of a
nonzero base polynomial of degree below $k$. Only $z=1$ needs
the replacement.

## Annihilation of a fixed nonzero message

For every nonzero $f\in\mathbb F_q[X]$ of degree below $k$, we show
$$
 \Pr[\Phi_z(f)=0]\le q^{-3}
  \left(1+\frac{6m^4}{\sqrt q}+\frac{8m^2+2}{q}\right).        \tag{1}
$$
Outside $z=1$ this event is $f(z)/w(z)\in\mathbb F_q$.
A direct root count for each possible ratio would lose a factor $m$.
Instead we count points on a curve obtained from four conjugate maps.

### Why the rational maps are primitive

Work over an algebraic closure. Substitute $Y=1/(X-1)$ and set
$$
 Q_\theta(Y)=(Y+1)^h-\theta Y^h,\qquad
 R_\theta(Y)=\frac{Y^{6h}f(1+1/Y)}{Q_\theta(Y)}.
$$
The denominator has $h$ distinct roots and there is no cancellation
there. The numerator has degree $D=6h-\operatorname{ord}_1 f$ and
a zero at zero of order $\lambda=6h-\deg f>2h$. There is a unique
multiple pole, at infinity, of order $e=D-h>h$. In particular
$e>D/2$, $D\le m<q$ and $3\lambda>D$.

For later use, make $Q_\theta$ monic and translate to eliminate its
degree $h-1$ coefficient. The coefficient of degree $h-i$ is then
$$
 a_i=\binom hi\frac{(-1)^i(\theta^i-\theta)}{(1-\theta)^{i+1}}.
$$
In particular $a_2,a_3$ are nonzero. The affine invariant of the
simple pole set
$$
 \frac{a_3^2}{a_2^3}=
 -\frac{\binom h3^2}{\binom h2^3}\frac{(1+\theta)^2}{\theta}
$$
is unchanged by a further scaling, since the two powers cancel.
The formulas use $h\ge4$ even and characteristic greater than $m$.

Suppose $R_\theta=A\circ B$ with both degrees at least two. The outer
map must be ramified at $B(\infty)$, since otherwise
$e\le\deg B\le D/2$. Every other preimage of this value under $B$
would give a second multiple pole. Hence after a change of intermediate
coordinate $B$ is a polynomial. Its finite pole fibers for the
composition are simple, so $Q_\theta=C(B)$ for some polynomial $C$,
including a possible scalar. Since $Q_\theta'(0)=h$, $B$ is
unramified at zero. The entire fiber of $B(0)$ contributes at least
$\lambda\deg B$ zeros to $R_\theta$, counted with multiplicity.
This forces $\deg B=2$. A polynomial in a quadratic is even after
translation to the vertex. This contradicts $a_3\ne0$, as the unique
translation eliminating the degree $h-1$ term would also eliminate
the odd degree $h-3$.

Thus the map is indecomposable. By the intermediate field correspondence
and Lüroth's theorem its geometric monodromy action on $D$ sheets
is primitive. All inertia is tame since $q>D$ is prime. An inertia
generator at the target infinity is an $e$-cycle fixing $h\ge3$ sheets.
[Jones, Corollary 1.3](https://arxiv.org/pdf/1209.5169#page=2)
therefore puts $A_D$ in the geometric monodromy group. The cycle
length is allowed to be composite.

### The conjugates have a connected product

Write $\theta_i=\theta^{q^i}$ for $0\le i<4$. The four rational
maps $R_{\theta_i}$ are pairwise inequivalent as covers of the same
target. An isomorphism of source lines must carry the unique multiple
pole to itself, so is affine. Equality of the displayed invariant
would imply $\theta_i=\theta_j$ or $\theta_i\theta_j=1$.
The first is excluded by the orbit length. The second is impossible
because all $\theta_i$ are base-field multiples of $\theta$ while
$\theta^2\notin\mathbb F_q$.

Consider the geometric Galois group $G$ of the compositum of the
four Galois closures in the permutation representation on the four
sets of sheets. The commutator subgroup projects onto $A_D$ in
each factor, since each projection of $G$ is $A_D$ or $S_D$.
A subgroup of $A_D^4$ surjecting to each factor is either the whole
product or has a pair of projections linked by an automorphism.
Indeed, induct on the factors. If the preceding projection is full,
the kernel in the last simple factor is either that whole factor
or trivial. In the latter case the last coordinate is a quotient
of the preceding product, and only one simple factor can map onto
it since the images commute.

For $D\ge7$ every automorphism of $A_D$ comes from a permutation
of the sheets, and the centralizer of $A_D$ in $S_D$ is trivial.
See [Wilson, The alternating groups](https://webspace.maths.qmul.ac.uk/r.a.wilson/FSG/notes1.pdf).
After relabeling, a linked pair would have identical actions of the
commutator subgroup. Normality then forces each element of $G$ to
induce equal permutations in that pair, by conjugation and the
trivial centralizer. Identical sheet actions yield isomorphic covers
by taking the fixed fields of the sheet stabilizers. This contradicts
the pole invariant. Consequently $G$ contains $A_D^4$ and acts
transitively on the $D^4$ tuples of sheets.

### Point count

Off the union of the branch loci, the fiber product of the four
conjugate covers is therefore geometrically connected. It descends
to $\mathbb F_q$ by cyclic Frobenius permutation. Concretely, on
finite source charts one writes a variable $Y$ in the four power-basis
coordinates over $\mathbb F_q$ and imposes $R_\theta(Y)=a$ for a
base-field target coordinate $a$. Over the algebraic closure the
four embeddings of $K$ change these coordinates invertibly to the
four conjugate source variables. Each eligible $z\in K$, $z\ne1$,
with nonbranch target gives a distinct rational point by $Y=1/(z-1)$.
On this étale locus the points lift to the smooth projective model.

For a permutation on one factor let its deficit be the degree minus
the number of cycles. On a product of four sets the deficit is at
most $D^3$ times the sum of the four deficits. Factor the permutation
into coordinate actions and use subadditivity of transposition length.
By tame Riemann–Hurwitz each factor has total deficit $2D-2$.
The genus $g$ of the product model thus satisfies
$$
 2g\le 2-2D^4+4D^3(2D-2)\le6m^4.
$$
The [Hasse–Weil bound](https://people.stat.ucla.edu/ywu/Weil.pdf#page=5)
gives at most $q+1+6m^4\sqrt q$ rational points. There are at most
$4(2D-2)$ branch values from the four maps together. At each rational
one there are at most $D$ original inputs $z$, since only the first
map need be solved to bound their number. Allow $8m^2$ more inputs
there, and one at $z=1$. Dividing by $q^4$ proves (1).

## Numerical comparison

Use the [projected triple estimate](deep-linear-checks.md#the-experiment)
with the rate-specific pinned list cap $L$, errors $e_0$ and
$H=(q/(q-1))^2$. The allowable correction to $q^{-3}$ in (1) is
$$
 \left(\frac{(q-1)^2-2^{128}q(e_0+1)}{2^{128}qL}\right)^3-1 .
$$
Here are conservative parts-per-million comparisons. The correction
is rounded up, the allowance down.

| Rate | Safe errors in this sampled experiment | $m$ | Correction at most | Allowance at least |
|---|---:|---:|---:|---:|
| $1/2$ | 347,262,783 | 805,306,368 | 11,020 | 23,674 |
| $1/4$ | 594,075,856 | 402,653,184 | 689 | 13,291 |
| $1/8$ | 756,446,318 | 201,326,592 | 44 | 1,740 |
| $1/16$ | 862,745,373 | 100,663,296 | 3 | 9,555 |

The [replay](../../../scripts/probes/probe_deep_quartic_projection.py)
checks the exact integer inequalities, including the projection loss
and the line term. It implements the map, checks the power-basis
arithmetic and tests the exceptional point. The group and curve
arguments are written. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/DeepQuarticProjection.lean)
checks the cleared invariant, degree and genus arithmetic, and the four
integer probability comparisons. The checks use short messages. No production
prover or full protocol is implemented. As with the random projection, the map
requires linear measurements of the coefficient vector and is not
a scalar point-opening interface.

~~~sh
python3 -B scripts/probes/probe_deep_quartic_projection.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DeepQuarticProjection.lean
~~~
