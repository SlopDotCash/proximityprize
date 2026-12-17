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
