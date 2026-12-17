# Two replies from a quartic point and a short scalar

For each [pinned list radius](pinned-list-floors.md), six uniform
BLS scalar-field draws and at most 94 independent uniform bits suffice
for two simultaneous replies per input row. Compare the eight draws
and 36 bits in the [higher-moment estimate](deep-flat-moments.md).
Using three reply elements permits [four draws](deep-quartic-projection.md).

The guarantee is an overall $2^{-128}$ bound in the modified sampled
fold experiment of the higher-moment estimate. Before the seed, fix
the words and the injective grid. Allow arbitrary simultaneous replies
after the seed. Then draw fresh independent folding coefficients. The
bound includes every fixed finite width, with or without a constant
input. Every successful explanation must preserve the codeword,
individual replies and chosen support. Without enforcing these
linear checks there is no such conclusion here for ordinary MCA.

## A linear map

Use $q$, $K=\mathbb F_q[\theta]$, $\theta^4=5$, $k=nR$, $h=k/4$,
$m=6h$, $w(X)=(X-1)^{5h}(X^h-\theta)$ from the
[quartic construction](deep-quartic-projection.md#the-map).
Choose independently

* $z\in K$ uniformly, using four base-field draws,
* $\beta$ by interpreting $a$ uniform bits as an integer in $[0,2^a)$,
* $u,v\in\mathbb F_q$ uniformly.

Put $W=w(z)$ except $W=1$ at $z=1$. For a message $f$ of degree
below $k$, compute the three nonconstant coordinates
$$
 (y_1,y_2,y_3)=\Psi f,\qquad
 f(z)/W+\beta f(\beta)\theta^2 \equiv
 y_1\theta+y_2\theta^2+y_3\theta^3 \pmod{\mathbb F_q}.
$$
Return $(y_1+u y_3,y_2+v y_3)$. The entire seed is common to the
batch. All three steps are linear in $f$ given the seed. The extra
evaluation in the quadratic subfield direction will control pairs
for which all three coordinates already vanish.

## The one-message estimate survives the translation

Write
$$
 \delta=\frac{6m^4}{\sqrt q}+\frac{8m^2+2}{q}.
$$
For each fixed $\beta$ and each fixed nonzero message $f$,
$\Pr_z[\Psi f=0]\le(1+\delta)/q^3$. Use the
[quartic point count](deep-quartic-projection.md#point-count)
on the rational function
$$
 f(X)/w(X)+\beta f(\beta)\theta^2.
$$
Each conjugate cover has merely undergone a target translation.
Its degree, primitivity, monodromy and number of branch values
are unchanged. Even with different target translations the four
covers remain inequivalent over the same target. The pole at
infinity of the target is fixed, so the source pole invariant
separates conjugates exactly as before. This gives the same
connectedness, descent and genus bounds, allowing one exceptional
input at $z=1$.

## Two zero triples

Fix independent $f,g$ and exchange them if necessary so that
$\operatorname{ord}_1 f\le\operatorname{ord}_1 g$. Both triples
being zero requires
$$
 f(z)/w(z),\ g(z)/w(z)\in\mathbb F_{q^2}
 \qquad (z\ne1),
$$
because $\theta^2$ has degree two. We claim at most $m^2$ such
points $z$ exist **before** considering $\beta$.

Use conjugates $i=0,2$, putting $w_i(X)=(X-1)^{5h}(X^h-\theta^{q^i})$.
Work over an algebraic closure and consider the fiber product
$$
 T_0(X_0)=T_2(X_2)=c,\qquad T_i=f/w_i,\quad V_i=g/w_i.
$$
The two maps have equal degree $D=6h-\operatorname{ord}_1 f$.
The [product monodromy](deep-quartic-projection.md#the-conjugates-have-a-connected-product)
for $f$ contains the product of the two alternating groups by
projection. Hence this product of covers is geometrically irreducible
over the nonbranch locus. Its closure includes every pair in every
fiber. Indeed each map of projective lines is finite flat, as the local
modules over the target's discrete valuation rings are torsion-free.
The product is therefore finite flat as well, so no component lies over
only a branch point. Use the smooth projective normalization $C$.
The map $c$ on $C$ has degree $D^2$.

First, $V_0(X_0)-V_2(X_2)$ is nonzero on $C$ as a rational function.
Otherwise, in the geometric generic fiber all $D^2$ pairs would
give equality. Varying the first coordinate with the second fixed
shows $V_0$ is constant on a generic $T_0$-fiber. The extension is
separable, so $V_0\in\overline{\mathbb F}_q(T_0)$ by equality of
all its conjugates. Consequently $g/f=V_0/T_0$ as a function of
one variable is a rational function of $T_0$. Its degree is positive
and at most $k-1<2D$, so this change of target is Möbius.
Conjugating by the $q^2$-power field automorphism fixes $g/f$
and sends $T_0$ to $T_2$. Hence on the **same** source variable,
$T_0$ and $T_2$ differ by a Möbius change of target. Both vanish
at infinity and have a pole at $1$, forcing this change to be a
scaling. Their remaining pole sets differ, a contradiction.

Second, on each source line the pole divisor of $V_i$ is bounded
by that of $T_i$. This uses the ordering at $1$ and the fact that
no root of $X^h-\theta^{q^i}$ can cancel against $f$, by
irreducibility of $X^k-5$. Pulling back to $C$, the pole divisor
of the difference is thus bounded by **one** copy of the pole
divisor of $c$. The nonzero difference has at most $D^2\le m^2$
zeros with multiplicity. Each eligible $z\ne1$ yields the pair
$(z,z^{q^2})$. Both functions are regular there and agree, so
each pair has a lift to a zero, including at branch points.
Distinct $z$ give distinct pairs. This proves the claim.

Allow $z=1$ separately. For every fixed $z$ the coefficient of
$\theta^2$ in $f(z)/W$ determines the required value of
$\beta f(\beta)$. This is a nonconstant polynomial of degree
at most $k$ in $\beta$, even for constant nonzero $f$. Hence
$$
 \Pr[\Psi f=\Psi g=0]\le\frac{k(m^2+1)}{2^a q^4}.
$$
The factor $\beta$ multiplying $f(\beta)$ is important for the
constant case.

## Last two coordinates and exact budget

If at least one triple is nonzero, a mask killing both is unique
when it exists. The last coordinate of that nonzero triple must be
nonzero and determines both mask entries through the two equations.
Also, both triples then lie on the one-dimensional kernel of the
mask. At least one of the $q+1$ projective combinations of $f,g$
has zero triple. The one-message estimate and independence of
the mask give, for every fixed message plane, a probability $p_2$
of annihilation bounded by
$$
 q^4p_2\le (1+1/q)(1+\delta)+\frac{k(m^2+1)}{2^a}.            \tag{1}
$$
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/DeepPairedProjection.lean)
checks uniqueness, the necessary projective relation, the finite
sum given counts for both triples and for a single relation, and
the four integer comparisons.

Use $A=n-e$, $D_2=n(n-k+1)/(A-k+1)$ and pinned list cap $L$.
The [four-witness estimate](deep-flat-moments.md#the-moment) gives
$H(D_2/q+L p_2^{1/4})$ with $H=(q/(q-1))^2$.
Thus the allowance for the excess of (1) above one is
$$
 \left(\frac{(q-1)^2/(2^{128}q)-D_2}{L}\right)^4-1 .
$$
The table rounds the excess up and the allowance down in parts
per million. Each $a$ is the first bit count passing the replay's
rational bound on (1). This is a sufficient seed size, with
no optimality claim for this or other maps.

| Rate | Errors | Extra bits $a$ | Excess at most | Allowance at least |
|---|---:|---:|---:|---:|
| $1/2$ | 347,262,783 | 94 | 28,599 | 31,689 |
| $1/4$ | 594,075,856 | 92 | 9,478 | 17,761 |
| $1/8$ | 756,446,318 | 91 | 2,241 | 2,321 |
| $1/16$ | 862,745,373 | 86 | 8,792 | 12,760 |

## How much randomness this estimate requires

These necessary support sizes concern the **fixed-subspace probability
bounds** used above and in the [three-output test](deep-linear-checks.md).
They are not lower bounds on the actual folding error. Entries count
the ceiling of the base-two logarithm of the support, even if the seed
law is nonuniform. The first two columns after the rate count the
**whole seed**. The last counts only the base-field evaluation point.

| Rate | Three-output linear map | Two-output linear map | $\beta$ in a two-evaluation map |
|---|---:|---:|---:|
| $1/2$ | 798 | 1,053 | 63 |
| $1/4$ | 798 | 1,053 | 62 |
| $1/8$ | 800 | 1,055 | 63 |
| $1/16$ | 796 | 1,051 | 59 |

Let $(b,j)$ be $(3,1)$ or $(2,2)$ for the number of outputs and
the dimension of the subspace being tested. Put
$
 p_*=\left(\frac{2^{-128}/H-D/q}{L}\right)^{j+2},
 \qquad D=e+1\ \text{or}\ D_2
$
respectively. Suppose the random linear map kills every fixed
$j$-space with probability at most $p_*$. Fix a four-dimensional
message subspace $U$. On any seed, at least $4-b$ kernel dimensions
remain on $U$. Thus a uniformly random independent ordered $j$-tuple
from $U$ has probability at least
$
 \rho=\prod_{i=0}^{j-1}\frac{q^{4-b}-q^i}{q^4-q^i}
$
of being killed, and probability one if all of $U$ is killed.
Averaging first over this tuple, then over the seed, bounds the mass
of seeds killing all of $U$ by
$
 \xi=(p_*-\rho)/(1-\rho).
$
Apply this to a four-space in the common kernel of the
$t=\lfloor(k-4)/b\rfloor$ most likely seeds. If the support has
size below $t$ the bound is already impossible. Otherwise these seeds
have mass at least $t$ divided by support size. Therefore the full
support has size at least $t/\xi$. Retaining the contribution from
other seeds sharpens the [earlier support count](deep-flat-moments.md#shorter-challenges-at-the-pinned-radii).

For the last column take $b=j=2$. Suppose the map uses only
$f(z),f(\beta)$, with $z$ uniform quartic, independent of the
base-field point $\beta$ having support size $B$. Any additional
seed-dependent linear processing is allowed. Choose $k-4$ base-field
points including the most probable $\min(B,k-4)$ choices for $\beta$.
The subspace vanishing on them has dimension four. Both evaluations
vanish on this entire subspace whenever both points are in the chosen
set. Hence
$
 \frac{k-4}{q^4}\min\left(1,\frac{k-4}{B}\right)\le\xi.
$
The replay checks $\xi<(k-4)/q^4$ and evaluates
$B\ge(k-4)^2/(q^4\xi)$. This also rules out using only $f(z)$
with an arbitrary seed-dependent linear projection for this estimate.

## Replay

The [replay](../../../scripts/probes/probe_deep_paired_projection.py)
implements the two-output check, tests short BLS messages and
exhausts the mask step on all pairs of triples over $\mathbb F_5$.
The curve proof is written. The replay does not run an end-to-end
prover or establish a scalar-opening implementation. The six uniform
field samples may require rejection and exclude subsequent folding
randomness.

~~~sh
python3 -B scripts/probes/probe_deep_paired_projection.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DeepPairedProjection.lean
~~~
