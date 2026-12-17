# Mixed elimination and an improved quarter-rate floor

[`MixedJetElimination.lean`](../../../ArkLib/Research/ProximityGap/Frontier/MixedJetElimination.lean) eliminates the highest jet from any two
equations Q and R at any positive derivative order. It proves that every
common polynomial solution satisfies the resultant equation, with jet
degree at most $b_R \nu_Q+b_Q \nu_R-b_Q b_R$. Here b denotes highest-jet
degree and ν total jet degree. Q must have positive highest-jet degree
for the common-root implication. If Q is irreducible and does not divide
R, the resultant is nonzero in every characteristic. R can be a mixed
coefficient expression or a separant.

`common_card` consequently bounds any finite family of common solutions
of degree below k and with at least A agreements on n injected sites by
$B^2 P_r (1+2K(B-1))^r$, where the eliminated equation has order r,
B bounds the displayed mixed degree, and $P_r$ is the [incidence product](all-order-resultant-counting.md). Its counting hypotheses are r<K, k≤K, k≤A≤n, and characteristic
zero or greater than max(K−1,B). Thus the elimination theorem itself
works in all characteristics. The counting application needs the guard.
The independent auxiliary equation is an explicit input. This theorem
does not construct one for every interpolation factor.

[`SaturatedBlsQuarter.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SaturatedBlsQuarter.lean) separately proves the unconditional operational
floor **593,377,011** at length 2^30 and rate 1/4 for every prime
P_BLS≤p<2^256, every smooth domain and every positive interleaving width.
It improves the preceding resultant floor 593,120,906 by **256,105**.
Closed-radius safety through 593,377,010 errors holds on every injected
domain, even at width zero, for every prime p≥P_BLS. The `bracket`
theorem includes existence of the actual `RankReview.listAnswer` and
retains the prior ceiling.

The source profile is (m,W,ν,c)=(202,162,360,54), at A=480,364,814.
Its rank bound is 1,313,168,454 and source dimension 1,410,003,893,493,556,991.
Required integer budget is 150927865424543030515865119686180957374,
below floor(P_BLS/2^128)=154095187621958656428822154526901524485.
The source surplus is 2,476,336,895. One fewer agreement fails this
fixed source test by 4,813,732,409. The actual list could still fit the budget.
The gain comes from the proved source-count stabilization allowing ν>320,
combined with the existing third-order resultant count.

## Validation

```
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/MixedJetElimination.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SaturatedBlsQuarter.lean
python3 scripts/probes/replay_resultant_list_floors.py
```

Both Lean modules pass. All printed axioms are among `propext`, `Classical.choice`,
and `Quot.sound`. The Python replay independently recomputes the source,
rank, charge and one-agreement boundary for all five profiles.

The full fourth-order counting theorem is in [`AllOrderResultantList.lean`](../../../ArkLib/Research/ProximityGap/Frontier/AllOrderResultantList.lean).
At this quarter-rate agreement its regular term fits the BLS budget at
jet degree two but exceeds it at degree three, even before adding the
singular term. A smaller charge could still allow fourth-order interpolation or
mixed-coefficient methods.
The written quarter-rate safe bound 594,841,563 in [the pinned argument](pinned-incidence.md)
already remains above this formal floor. Neither the written frontier nor
the actual prize cutoff is resolved. Named smaller primes and MCA are
unchanged.
