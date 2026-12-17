# Weights for pinned Taylor evaluation

A solution of a differential equation is determined locally by its initial
jet wherever the separant is nonzero. Giving higher derivatives larger
weights lets us use the index constraint in the interpolation support even
after we start solving the equation.

## Two simultaneous degree bounds

Let the order be $r$. Suppose each jet monomial of the equation has total
degree at most $\nu$ and index sum at most $W$, where a copy of the $i$-th
derivative contributes $i$. Give the independent variable weight zero
and initial jet $i$ weight $u+bi$. Put

$$
J=u\nu+bW,\quad \delta=\max(0,J-u-br),\quad c=\max(u,b+2\delta).
$$

The equation has weighted degree at most $J$. Taking the separant removes
one highest derivative, so the separant has weighted degree at most
$\delta$. The cleared numerator of Taylor coefficient $\ell>r$ costs at most

$$
(2(\ell-r)-1)\delta+u+b\ell.
$$

[WeightedPinnedTaylor](../../../ArkLib/Research/ProximityGap/Frontier/WeightedPinnedTaylor.lean)
proves this estimate by charging both weights to the same Taylor monomial.
If $u\le b+\delta$, then a prefix of length $k-a$, with all denominators
cleared, costs at most $(k-a)c$ after substituting polynomials of the
prescribed degrees for the initial jets.

## Why a finite fibre is harmless

A lift can represent a single solution by many points. A subset with at
least two distinct images has fewer than $k$ common agreement sites.
Pin those $a$ sites and apply the previous estimate to the remaining
ones. For $k\le A\le n$, the price per dimension is $R=knc/A$ since

$$
(n-a)(k-a)c\le R(A-a).
$$

[WeightedPinnedTests](../../../ArkLib/Research/ProximityGap/Frontier/WeightedPinnedTests.lean)
proves the local tests for such subsets.
[FiniteFibreIncidence](../../../ArkLib/Research/ProximityGap/Frontier/FiniteFibreIncidence.lean)
allows the incidence induction to stop on any subset of size at most $R$.
Thus a uniform fibre of size at most $R$ can be handled without separating
the points in that fibre. On a hypersurface of degree $D$ in $r+1$
coordinates the resulting bound upstairs is $D R^r$.

These lemmas isolate the regular part of the count. A list theorem also
needs a lift of known multiplicity, a bound for singular solutions, and
a verified interpolation certificate.

## How to lift and how to handle factors

Over an algebraic closure choose one shift $\gamma_i$ outside each finite
set of initial coordinates. Each equation $x_i^{w_i}+\gamma_i=y_i$
then has exactly $w_i$ distinct roots provided $w_i>0$ and the
characteristic does not divide $w_i$. The
[shifted power proof](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedPowerLift.lean)
counts every preimage, proves injectivity of polynomial pullback and shows
that its degree is at most the original weighted degree.
[Specializations](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedPowerLiftChecks.lean)
also check what happens at branch values and in characteristic three.

When an equation factors, the regular charge uses the sum of weighted
degrees. The singular charge uses the sum of ordinary jet degrees. The
[weighted factor step](../../../ArkLib/Research/ProximityGap/Frontier/WeightedRegularStep.lean)
bounds these separately. For a regular price $H$, a lower-order price $L$
and a last-variable cap $c_r$, it gives the conditional bound

$$
\deg_w(Q)H + 2c_r\deg_{\rm jet}(Q)L.
$$

The regular estimate only has to hold on divisors of the input equation.
Thus a derivative-index bound can be inherited from the input. The
resultant can use the existing lower-order estimate without inheriting
the affine weights.

## The regular price over arbitrary fields

[WeightedPinnedCount](../../../ArkLib/Research/ProximityGap/Frontier/WeightedPinnedCount.lean)
now combines these estimates. Set $M=\prod_{i=0}^r (u+bi)$. When $M\le R$
and the weight and binomial guards hold, a finite regular family satisfies

$$
 |T|\le \deg_w(Q)\frac{R^r}{M}.
$$

To see the division by $M$, take an algebraic closure, pick a common
regular centre off the evaluation grid and map every solution to its jet
there. This is injective on the family. Shifted powers lift the family to
exactly $M|T|$ points. Any subset of more than $R$ points has at least two
different images, so it admits the pinned local tests. The lifted initial
equation is nonzero and has ordinary degree at most $\deg_w(Q)$. Applying
the hypersurface count and then dividing by $M$ gives the inequality.
Injective base change preserves the polynomial support and the list size.

## From a differential equation to an interleaved list

Let $h$ cap the degree in the last jet. At order three define
$D_2=2h\nu$, $D_1=2D_2^2$, $D_0=2D_1^2$ and
$P(v)=kn\max(1,2(v-1))/A$. The
[full count](../../../ArkLib/Research/ProximityGap/Frontier/WeightedPinnedList.lean)
bounds the scalar list by

$$
 \frac{J R^3}{M}+D_2P(D_2)^2+D_1P(D_1)+D_0.
$$

Only the first term uses the affine weights. Each of the other three
terms counts solutions that reached a lower-order equation. The
characteristic must be zero or larger than $k-1,D_2,D_1,D_0$. Requiring
$u+3b\le k-1$ suffices for the weight guards. The remaining conditions
are $u>0$, $u\le b+\delta$ and $M\le R$.

[WeightedCappedList](../../../ArkLib/Research/ProximityGap/Frontier/WeightedCappedList.lean)
obtains the total degree and index bounds from the same interpolation
support. Whenever the source size exceeds the total local rank bound,
a nonzero equation exists. The scalar theorem also applies over a rational
function field. Projecting there gives the same bound for every
interleaving width on an injective prime-field grid of length $2^{30}$.
The numerical theorem for a specific profile must still verify the rank,
source, guards and final charge.

## Removing the product restriction

When $r<k$, each lift coordinate has degree at most the incidence price.
The [finite-fibre argument](fiber-cut-incidence.md) applies that bound
one coordinate at a time. It removes the restriction on the product of
the weights from the regular count. The distinct-root and Taylor
hypotheses still apply.
