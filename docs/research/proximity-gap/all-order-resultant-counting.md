# Resultant counting at every derivative order

[`AllOrderResultantList.lean`](../../../ArkLib/Research/ProximityGap/Frontier/AllOrderResultantList.lean) generalizes the factorization argument of
[`ResultantListCounting.lean`](../../../ArkLib/Research/ProximityGap/Frontier/ResultantListCounting.lean) from order three to every order `d=r+1`.
For a nonzero differential polynomial of jet total degree at most ν and
highest-jet degree at most c, with c>0, its finite family of polynomial
solutions of degree below k agreeing with a received word on at least A
of $n$ injected sites has size at most
$$
\nu P_d (1+2K(\nu-1))^d + (2c\nu)^2 P_r (1+2K(2c\nu-1))^r,
$$
where $P_j=\prod_{i=1}^j (n-k+i)/(A-k+i)$, $d<K$, $k\le K$, and $k\le A\le n$.
Characteristic must be zero or exceed max(K−1,2cν). These are actual
polynomial solutions with the agreement condition. The proof factors
the input equation internally, including repeated factors. `close_list_le` applies the bound
to an actual supported received-curve interpolation certificate.

An irreducible factor pays a single regular charge at its full order.
Its singular solutions satisfy the nonzero highest-jet derivative resultant,
whose jet degree is at most twice the product of the highest-jet cap and
original degree. If the highest jet is inactive, the proof instead takes
the constant coefficient in that jet. It proves nonvanishing, the degree
bound and specialization compatibility before counting at the lower order.
This covers order one and inactive highest jets, as well as the full fourth
derivative. There is no assumption that the resultant remains irreducible.

The fourth-order regular charge can already exceed the
sponsor budget, independently of the singular charge. A useful fourth-order
interpolant still needs a rank/source certificate and a sufficiently small
regular charge. No written geometric frontier or exact prize cutoff is
claimed here.

[`SaturatedCappedSource.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SaturatedCappedSource.lean) independently proves that the capped triple
count at total degree t equals the count at min(t,W), since every triple
of derivative weight at most W has ordinary degree at most W. It removes
the source evaluator's restriction ν≤320. The remaining weight restriction
is W+1<216. [`SaturatedResultantList.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SaturatedResultantList.lean) combines that source with the
existing triangular local rank and third-order resultant count, yielding
all-width list bounds without a degree-320 restriction.

## Validation

```
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AllOrderResultantList.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SaturatedCappedSource.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SaturatedResultantList.lean
```

All three pass, with only `propext`, `Classical.choice`, and `Quot.sound`.
