# Truncating the interpolant degree before the MCA separant chain

At length `2^30` and tolerance `2^-128`, the new
[Lean module](../../../ArkLib/Research/ProximityGap/Frontier/TruncatedColumnMca.lean)
raises the end-to-end MCA first-failure floors at all three lower rates.
The field is any prime field with `P_BLS ≤ p < 2^256`. The domain in the
answer theorem is any supplied smooth injective domain of that length.

| Rate | Previous Lean floor | New Lean floor | Increase | Existing failing endpoint |
|---|---:|---:|---:|---:|
| 1/4 | 574,553,031 | **574,559,976** | 6,945 | 792,723,457 |
| 1/8 | 737,616,471 | **737,647,589** | 31,118 | 926,941,185 |
| 1/16 | 846,304,255 | **846,334,973** | 30,718 | 1,000,341,505 |

These are inclusive bounds on `RankReview.mcaAnswer`, the first failing
integer error count. Safety holds through one less than each new floor.
The safety theorem needs only injectivity and `p ≥ P_BLS`, without an
upper field bound or smoothness. The failure construction uses smoothness
and `p < 2^256`. Exact first failures remain open.

## The change

The starting point is [ColumnBudgetMca](column-budget-mca.md), including
its column-dependent scalar degrees and the `SharpMixedChain` charge.
Let `D = k-1`, let `m` be the contact multiplicity, and let `W` bound
`a+2b` for derivative exponents `(a,b)`. That construction used the whole
support with location exponent `x` and total jet degree `t` satisfying
`x+Dt < mA`. It consequently charged the separant chain using the natural
degree bound `floor(mA/D)` (equal to the maximum in the three rows here).

Keep only the columns with `t ≤ v`, with `v` chosen independently of that
natural maximum. For the three rows below, this removes one, one, and two
top degrees. These columns add few scalar slots, yet keeping them raises
every expensive second-order stage charge.

`TruncatedColumnMca.certificate` proves that restriction is sound for
arbitrary received lines. Every local matrix on the selected columns is
a column submatrix of the original partition matrix. Its rank is therefore
at most the existing full origin rank. This uses no claim about the exact
rank of the restricted matrix and does not subtract deleted columns from
that rank. `ColumnBudgetMca.supported_of_slots` then constructs the actual
nonzero primitive interpolant on the selected support.

The exact scalar dimension, proved by `source_slots`, is

\[
 S=\sum_{t=0}^{v}(mA-Dt)_+
 \left(c_t(H+1)-\sum_{i<t}c_i\right),\qquad
 c_t=\#\{(a,b):a+b\le t,\ a+2b\le W\}.
\]

A monomial has coefficient height at most `H-(t-a-b)`. Thus `S > nr(H+1)`
is a genuine surplus of unknown scalar coefficients over the rank bound.
The second-order separant stages now pay for degrees
`v,v-1,…,v-floor(W/2)+1`, instead of the larger natural maximum. The
existing lower-order charge and exact-correlated-pair descent are retained.

## Integer certificates

| Rate | Agreements A | m | W | Natural degree | Retained v | H | Origin rank r | Scalar-slot surplus |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1/4 | 499,181,849 | 35 | 21 | 65 | 64 | 2,723 | 50,089 | 171,186,061 |
| 1/8 | 336,094,236 | 37 | 27 | 92 | 91 | 2,357 | 82,776 | 816,024,693 |
| 1/16 | 227,406,852 | 36 | 31 | 121 | 119 | 2,865 | 96,425 | 1,531,331,956 |

The intermediate agreement parameters are respectively 279,157,308,
145,622,773, and 76,762,027. The exceptional-set bounds, including scalar
height and all separant stages, are respectively

```
154055310520894201737630108457403095273
154068094689080786451630002023614869179
154090851110332206473284298254961901570
```

Each is at most the exact BLS integer budget
`154095187621958656428822154526901524485`.
The kernel evaluates the source/rank counts, coefficient inequalities,
and payments. `recover` constructs the exceptional set for every received
pair; `safety` gives the operational MCA inequality; `production` assembles
the two-sided `RankReview.mcaAnswer` result. `all_width` states safety for
every positive interleaving width directly.

The [independent verifier](../../../scripts/probes/probe_truncated_column_mca.py)
checks the prefix sums against direct monomial and origin-block enumeration.
It also checks two limits of each fixed profile: charging at the natural
degree exceeds the budget, and reducing A by one with the same parameters
forces a height whose charge exceeds the budget. Neither failure proves
MCA unsafe at that next radius, or optimality among other profiles.

## Scope and comparison

These results concern the BLS-to-256-bit sponsor interval. The two named
benchmark primes are smaller than BLS and do not satisfy its lower field
hypothesis. Their small-budget threshold results are separate.

The higher written first-failure floors remain separate comparisons:
588,098,623 at quarter rate ([combined index](mca-quarter-mixed.md)),
751,476,825 at eighth rate ([split scalar height](mca-eighth-minor.md)), and
859,410,625 at sixteenth rate ([signed minor](mca-signed-minor.md)). Their
geometric arguments are not imported as assumptions or supplied as proofs
here. This module improves the end-to-end Lean frontier, not those written
bounds. It does not change the list-decoding bounds or the half-rate safety
floor.

## Reproduction

With the prepared dependency cache, run the following from the repository root.
The first command is needed only if the import is missing.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ColumnBudgetMca
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TruncatedColumnMca.lean
python3 -B scripts/probes/probe_truncated_column_mca.py
```

The verifier checks two independent counts and the fixed-profile boundaries
at all three rates. The Lean file audits the axioms of the construction,
the numerical bounds, `all_width` and `production`.

One possible improvement is to vary the retained total degree with the exponent
of the second derivative. That would require tracking those degree caps through
successive separants. The theorem uses one retained degree per rate.
