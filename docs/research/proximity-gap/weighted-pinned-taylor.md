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
