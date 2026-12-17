# Multiplicity 104 gives a half-rate first-failure floor of 345,008,792

`FlagBlsHalf104.bracket` proves that `RankReview.listAnswer` exists and
is at least **345,008,792** at length `2^30`, dimension `2^29`, and
tolerance `2^-128`, for every prime `P_BLS ≤ p < 2^256`, every supplied
smooth injected domain, and every positive interleaving width. It keeps
the maximum with `StaircaseHalfAdaptive.adaptiveFloor p` and inherits
the earlier upper endpoint. The gain at the BLS prime is **137,505**
over the original Lean floor and **2,301** over `FlagBlsHalf`.

Closed safety through **345,008,791 errors** holds on every injected
domain over every prime `p ≥ P_BLS`. This is a bound on actual lists,
with the rank and source certificates discharged unconditionally.

## Parameters and exact checks

The certificate uses `A=728733033`, `m=104`, `V=140`, `W=61`, `c=20`,
with natural-number operations in

```
X(t) = min 61 (176-2*(t/2))
H = [140]*17 ++ [139,137,136,136].
```

The top-exponent cap in degree `t` is the largest index whose preceding
heights are all at least `t`. The proof uses the field-uniform local
rank and source APIs described in [the first flag certificate](flag-bls-half.md).

| Quantity | Exact value |
|---|---:|
| Local rank bound | 24198622 |
| Source dimension | 25983072539511525 |
| Strict source surplus | 14944997 |
| Source slope per agreement | 86387392 |
| Cubic charge moment | 7032960566396313508138036837211965994 |
| Quadratic charge moment | 110193689455761384328406670 |
| Sufficient integer budget | 154091993169326039520852719833888982997 |

The required budget fits `floor(P_BLS/2^128)`. At one fewer agreement,
this fixed source loses strict surplus. That does not imply failure of
the true list budget there.

A recovered multiplicity-104 shape at degree 141 gave floor 345,008,723.
Its degree-141 slice has zero local rank. Removing it reduces the charge
and permits different class heights; the final shape gains another 69
errors. This is an exact comparison of two feasible shapes, with no
global optimality assertion.

## Independent rank calculation

`FlagTriangularThree.layer_eq_shifted` in `FlagRankShift.lean` proves the identity

```
q = min(t,X)
Flag.layer(m,W,X,t) = Layered.layer(m-(t-q),W,q).
```

The cap forces `t-q` value-slot factors. The identity holds with natural
subtraction even when the remaining multiplicity is zero. Thus the
replay checks the new rank by a second formula: subtract consecutive
rectangular sums at reduced multiplicity. This proves an identity of
rank upper bounds, not equality with the actual matrix rank.

## Reproduction and scope

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FlagRankShift.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FlagBlsHalf104.lean
python3 -B scripts/probes/replay_flag_bls_half104.py
```

The Lean modules print their theorem axioms. Only `propext`,
`Classical.choice`, and `Quot.sound` are permitted. The replay checks
independent source sums, shifted and direct ranks, the exact rational
charge, and the fixed-profile predecessor. Its small integer tests
check the evaluator identity; the universal statement is proved in Lean.
No optimizer or floating-point output is used as proof.

Both modules passed on the checkout at `3475a218`. The final operational
module passed in 29 seconds with peak resident memory 11,358,844 KiB;
every printed axiom set was a subset of the three permitted axioms.
The independent replay and forbidden-token check passed as well.

The true first failure remains open. The stronger written floor of
351,392,825 still requires the geometric steps in its proof to be
formalized. The MCA, lower-rate and two smaller named-prime bounds remain
unchanged.
