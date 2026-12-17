# Agreement cuts chosen for the remaining solutions

The [pinned Taylor argument](pinned-incidence.md) uses fewer Taylor
coefficients once several evaluations are fixed. The formal version
here uses **only agreement on the current finite set**. There is no
need to extend the shortened tests to all points of a component.

## Finite incidence lemma

Fix a binary hit relation on points and $n$ sites. Each point of a
finite set $S$ has at least $A$ hits. For every subset $T\subseteq S$
of size at least two suppose we can set aside $a<A$ sites and represent
each remaining test on $T$ by a polynomial of degree at most $b$.
Require that each remaining site has a miss in $T$ and that
$$
                           (n-a)b\le R(A-a)
$$
for a common rational $R\ge1$. Then for a prime of affine degree $D$
and dimension $d$ containing the points of $S$ in its zero locus,
$$
                             |S|\le D R^d.
$$

[The proof](../../../ArkLib/Research/ProximityGap/Frontier/LocalIncidence.lean)
uses induction on dimension. A miss makes the corresponding cut proper.
For each retained component the induction hypothesis uses the points in
the intersection, with a fresh choice of sites and equations. The sum
of the degrees of the children is at most $bD$. Count the pairs of hits
in the remaining sites. Every point contributes at least $A-a$ pairs,
while each site contributes at most $bD R^{d-1}$. The singleton case
uses the sharp incidence inequality for the coordinate equations through
a point to prove $1\le D$.

## Application to the Taylor prefix

Take a nonzero differential equation of jet degree at most $\nu$,
put $c=\max(1,2(\nu-1))$, and take the Taylor centre off the grid.
For a finite set of regular solution jets represented by degree-below-$k$
polynomials, pin every site hit by all of them. With at least two
distinct jets, $a<k$ by polynomial interpolation. The affine decoder
in [PinnedTaylor](../../../ArkLib/Research/ProximityGap/Frontier/PinnedTaylor.lean)
uses just $l=k-a$ coefficients. Clearing with the separant exponent
$2l-1$ gives
$$
        b\le 1+(2l-1)\max(0,\nu-1)\le lc.
$$
For $k\le A\le n$, the inequality
$(k-a)(n-a)A\le kn(A-a)$ pays for every recursion step at
$R=ckn/A$.

[The cleared polynomial](../../../ArkLib/Research/ProximityGap/Frontier/PinnedJetCuts.lean)
has the asserted degree and agrees with the affine test wherever the
separant is nonzero and the required binomial coefficients are nonzero.
[The local test theorem](../../../ArkLib/Research/ProximityGap/Frontier/PinnedLocalTests.lean)
uses the actual polynomial represented by each point, with no assertion
about agreement away from that finite family. These two steps alone
do not give a numerical list or MCA threshold.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.PinnedLocalTests
```

## Regular solutions over any field

[The complete regular count](../../../ArkLib/Research/ProximityGap/Frontier/PinnedJetCount.lean)
uses an algebraic closure and a common centre outside the grid and the
zeros of all separants of the regular solutions. In the closure the
initial jets separate solutions. On the finite jet image choose an
actual solution represented by each jet. Apply the finite incidence
lemma to each component of the initial equation meeting the regular
locus. The components have dimension $d$ and their degrees sum to
at most the actual jet degree $\mu$. Descent uses injectivity of the
coefficient map and preservation of hits.

For an injective grid, $1\le k\le A\le n$, a degree bound
$\nu\ge\mu$ and $\binom{i}{d}\ne0$ in the field whenever $d<i<k$,
every finite set of regular solutions of degree below $k$ with at least
$A$ hits therefore has cardinality at most
$$
   \mu\left(\frac{kn\max\{1,2(\nu-1)\}}{A}\right)^d.
$$
The regularity condition here is nonvanishing of the polynomial
specialization of the last separant for each member.

## Counting singular solutions as well

The [flexible elimination step](../../../ArkLib/Research/ProximityGap/Frontier/AllOrderResultantList.lean)
now takes independent prices for regular solutions and the lower
equations. The original incidence-product result follows by supplying
its original regular bound. The [pinned recurrence](../../../ArkLib/Research/ProximityGap/Frontier/PinnedResultantList.lean)
uses the new regular bound throughout. For $R=2c\nu$ and $c$ a positive
upper bound on the last jet degree, define
$$
 U_0(c,\nu)=1,\qquad
 U_{d+1}(c,\nu)=
 \left(\frac{kn\max\{1,2(\nu-1)\}}{A}\right)^{d+1}
 +2c\,U_d(R,R).
$$
All solutions together cost at most $\mu U_d(c,\nu)$, under the
[recursive characteristic guard](recursive-resultants.md#statement)
with $K=k$ and positive $\nu$. The proof covers repeated factors and
inactive final derivatives. The [interleaved application](../../../ArkLib/Research/ProximityGap/Frontier/PinnedCappedList.lean)
combines this with the [unrestricted source evaluator](unrestricted-resultant-floors.md)
at order three. A concrete profile must still pass its rank, source and
cost inequalities.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.PinnedCappedList
```
