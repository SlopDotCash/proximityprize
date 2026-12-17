# Positive-factor caps raise the BLS half-rate Lean floor to 345,006,491

The [multiplicity-104 refinement](flag-bls-half104.md) builds on the following result.

At length `2^30`, dimension `2^29`, and tolerance `2^-128`,
`FlagBlsHalf.bracket` proves that the actual `RankReview.listAnswer`
exists and is at least **345,006,491**, for every prime
`P_BLS ≤ p < 2^256`, every supplied smooth injected domain, and every
positive interleaving width. It retains the stronger applicable
`StaircaseHalfAdaptive` floor and the inherited upper endpoint.

The gain is **135,204** over the original BLS Lean floor 344,871,287,
and **126,743** over the earlier `LayeredBlsHalf` floor 344,879,748.
The recovered 345,006,379 candidate was improved by another 112 before
this certificate was finalized. Closed-radius safety holds through
345,006,490 errors, or at least 728,735,334 agreements. This safety
theorem applies on every injected domain, without smoothness.

## The new local inequality

For each total degree `t`, impose derivative-weight ceiling `W(t)`
and positive-factor ceiling `X(t)`. Both functions are nonincreasing.
Sum over nonnegative triples `(i,j,a)` satisfying

```
i+2j+3a ≤ W(t),     x = i+j+a ≤ min(t,X(t)).
b = t-x,           z = W(t)-i-2j-3a.
d = min(3b, 3(X(t)-x), 3z, z+i+j, floor((6z+3i)/4)).
```

`FlagTriangularRank.local_rank` bounds the local contact matrix rank
by the sum of `max(0,m-b-d)` over these triples and `0 ≤ t ≤ V`.
It holds over **every field and at every received point**, for any
finite family of eligible source columns. The extra term
`3(X(t)-x)` limits the positive factors introduced by the triangular
product identities. Translation decreases total degree and cannot
increase either weight, which explains the two antitone hypotheses.
The product identities and the general triangular reduction are
inherited from `TriangularContact` and `LayeredTriangularContact`.

`FlagStaircaseLists.certificate` supplies a nonzero interpolant by
comparing the actual source dimension with the sum of local ranks.
`OutputSound.all_width` then applies the existing separant-chain
count and rational-function scalarization. Its production use has
no unproved geometric or rank premise.

## Exact certificate

Take `m=105`, `V=142`, `W(t)=61`, and top exponent cap `c=20`.
In natural-number arithmetic set

```
X(t) = min (if t < 141 then 61 else 36) (179-2*((t+1)/2)).
H = [142] ++ [141]*12 ++ [140]*2 ++ [139,138,135,132,126,126].
```

The source uses the largest top exponent `a` for which all preceding
heights are at least `t`. Its parameter-power count per retained
triple is `105*728735334-(536870912-1)*t`.

| Quantity | Value |
|---|---:|
| Local rank bound | 24776983 |
| Source dimension | 26604083002366272 |
| Source minus `2^30 × rank` | 82729280 |
| Source slope per agreement | 88100985 |
| Cubic charge moment | 7033344355042752607330717199845296674 |
| Quadratic charge moment | 116634718331476853787731881 |
| Sufficient integer list budget | 154094857729692129924773222237253539776 |

The budget is at most `floor(P_BLS/2^128)`. At one fewer agreement
the same fixed source has no strict surplus. This is a boundary for
this certificate, not a failure example for Reed–Solomon lists.

`FlagRankEvaluation.fast_block` evaluates degrees through 118 with
the symbolic rectangular formula and only expands the last 24 slices.
This avoids a large kernel reduction of the full nested sum.

## Validation and limits

Run the following commands from the repository root.
```sh
for name in FlagTriangularThree FlagTriangularRank FlagStaircaseSource FlagStaircaseList FlagRankEvaluation FlagBlsHalf; do
  scripts/pg-iterate.sh "ArkLib/Research/ProximityGap/Frontier/$name.lean" || exit
done
python3 -B scripts/probes/replay_flag_bls_half.py
```

All six Lean modules passed after reconnection on the checkout at
`3475a218`. Every printed theorem uses only `propext`, `Classical.choice`,
and `Quot.sound` (or a subset). The exact Python replay independently
checks the source and rank in two loop orders, the rectangular-prefix
identity, the rational charge, and the fixed-profile predecessor.
No numerical optimizer is used by the proof or replay.

The stronger **written** floor 351,392,825 in `combined-722349.md`
still needs its geometric steps formalized. Neither the true first
failure nor global optimality of this interpolation profile is
determined here. This does not change MCA, the three lower rates,
or the much smaller two named benchmark primes. It does not resolve
either grand challenge.
