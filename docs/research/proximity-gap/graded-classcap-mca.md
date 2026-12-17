# Graded row heights and class-dependent MCA interpolation

At length `n = 2^30` and tolerance `2^-128`, the following are end-to-end
Lean bounds for every smooth domain over every prime field
`P_BLS ≤ p < 2^256`. The lower endpoints are bounds on the value returned
by `RankReview.mcaAnswer`.

| Rate | Safe errors | First failure at least | Existing upper bound | Gain over TruncatedColumnMca |
|---|---:|---:|---:|---:|
| 1/4 | 575,795,696 | **575,795,697** | 792,723,457 | **1,235,721** |
| 1/8 | 738,374,265 | **738,374,266** | 926,941,185 | **726,677** |
| 1/16 | 846,719,714 | **846,719,715** | 1,000,341,505 | **384,742** |

`ClassCapColumnMca.production` proves existence of the answer and both
bounds on its value. `safety` works on every injective grid, without
smoothness or the upper field-size bound. `all_width` gives the safety
inequality for every positive interleaving width. The half-rate entry is
inherited from `TruncatedColumnMca`. Use [the separate half-rate proof](half-mca-degree-slots.md) for the stronger half-rate endpoint.

## Graded ranks

The main improvement preserves row heights when selecting a matrix basis.
For a local jet row of total grade `t`, and a source column of total jet
degree `s`, each entry has scalar degree at most `s-t`. It vanishes when
`s<t`. A coefficient vector with column degree at most `H-s` therefore
imposes only `H+1-t` scalar equations on that row. A total-rank bound alone
loses this discount. We select a row basis over `RatFunc F` separately in
each site and grade. Translation to the origin commutes with the selected
row restriction, so the existing origin block encodings bound its rank.

Let `c(t,l)` count pairs `(a,b)` with `a+b≤t` and `a+2b<l`, with natural
subtraction understood in its arguments. The rank bound for grade `t` is

```
r_t = sum z=0..W+m-1
        min (c(t,W+m-z-t)-c(t,W-z-t))
            (c(t,W+1)-c(t,W-z)).
```

Thus the scalar row budget is `n * sum_t r_t*(H+1-t)`. This result does
not assume independence of the grades, generic received words, or generic
matrix entries. The primitive polynomial-kernel theorem retains the
span-of-coefficients condition needed for every scalar specialization.

The source monomials are `X^x Y₀^(t-a-b) Y₁^a Y₂^b`, where
`0≤b≤W/2`, `b≤t≤C(b)`, and `0≤a≤min(t-b,W-2b)`. Put `D=k-1`.
Their exact specialization weight is `x+D*t-a-2*b`, so the location range
is `0≤x<m*A+a+2*b-D*t`. For
`q=min(t-b,W-2*b)+1` (or zero when `t<b`), summing the location ranges
over `a` gives

```
q*(m*A-D*t+2*b) + q*(q-1)/2.
```

Each such column has `H+1-t` scalar slots. The source theorem proves this
formula under the explicit condition `D*C(b)≤m*A`; it is not silently
extended to caps for which natural subtraction changes the formula.
The weight proof includes the boundary `D=2`. The containing translation-
invariant partition support has location budget `m*A+W`; the actual root
specialization bound is still the required strict `m*A`.

For the exception charge, after `z` top-jet separants, every surviving
monomial satisfies `totalJetDegree+z≤C(i)` for every `i≤topExponent+z`.
This invariant, adapted from `StaircaseCharge` to commutative rings,
gives the stage degree `C(z)-z`. It feeds the existing mixed-degree
exception bound and exact correlated-pair descent. The proof uses the existing geometric estimates.

## Profiles

| Rate | A | m | W | H | Incidence cut L | Caps C(b), in increasing b |
|---|---:|---:|---:|---:|---:|---|
| 1/4 | 497,946,128 | 41 | 25 | 1,388 | 281,656,683 | 75 nine times; 74 four times |
| 1/8 | 335,367,559 | 39 | 29 | 1,869 | 146,427,284 | 96 nine times; 95 three times; 94 three times |
| 1/16 | 227,022,110 | 38 | 33 | 2,257 | 77,471,782 | 127 three times; 126 seven times; 125 three times; 124 once; 123 three times |

The strict scalar surpluses are respectively `30,761,890`, `491,079,616`,
and `2,701,809,663`. Lean verifies the following row and source counts.

| Rate | Scalar row upper bound | Scalar source count |
|---|---:|---:|
| 1/4 | 136,919,601,731,600,384 | 136,919,601,762,362,274 |
| 1/8 | 206,244,614,095,503,360 | 206,244,614,586,582,976 |
| 1/16 | 287,848,726,431,531,008 | 287,848,729,133,340,671 |

The common exceptional-scalar budget is
`floor(P_BLS/2^128) = 154095187621958656428822154526901524485`.
The three charges below include the initial coefficient-height exception.

```
154074796264723148343290636055710932114
154071801306734754343836319668170934869
154085886772740544174368373423725515569
```

All rank, source, rational-coefficient, exception, and operational-answer
steps are Lean proofs. The seven modules divide the proof as follows.

- [GradedColumnRank.lean](../../../ArkLib/Research/ProximityGap/Frontier/GradedColumnRank.lean) proves row-restricted origin comparison and grade ranks.
- [GradedPolynomialKernel.lean](../../../ArkLib/Research/ProximityGap/Frontier/GradedPolynomialKernel.lean) proves primitive kernels with separately selected row classes.
- [GradedColumnCertificate.lean](../../../ArkLib/Research/ProximityGap/Frontier/GradedColumnCertificate.lean) proves arbitrary selected partition columns with graded budgets.
- [GradedColumnMca.lean](../../../ArkLib/Research/ProximityGap/Frontier/GradedColumnMca.lean) proves rectangular-in-degree profiles using graded rows, giving safe counts 575,793,249; 738,369,217; 846,712,410.
- [ClassCapMixedChain.lean](../../../ArkLib/Research/ProximityGap/Frontier/ClassCapMixedChain.lean) proves class-dependent top-stage degree charges.
- [ClassCapColumnSlots.lean](../../../ArkLib/Research/ProximityGap/Frontier/ClassCapColumnSlots.lean) proves exact location ranges and nonconstant cap shapes.
- [ClassCapColumnMca.lean](../../../ArkLib/Research/ProximityGap/Frontier/ClassCapColumnMca.lean) proves the stronger production table above.

## Verification

Build missing imports with the locked build command. The top-level
module imports the other six proofs. The arithmetic verifier needs
only the Python standard library.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ClassCapColumnMca
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ClassCapColumnMca.lean
python3 -B scripts/probes/probe_graded_classcap_mca.py
```

It uses integer and rational arithmetic, checks the closed source count
against literal enumeration of jet exponents, checks empty and saturated
small slices, and checks each exact specialization-weight boundary. For
each selected profile, `H-1` fails the strict slot inequality. Reducing
`A` by one and recomputing its minimum height exceeds the exception budget
at the fixed shape and incidence cut. These diagnostics concern only the selected shapes.
A local search through multiplicities and bands within four of the chosen
ones, five initial total-degree truncations, and monotone cap adjustments
found no better profile at the selected incidence cuts. No global
optimization claim is made.

The [review's written comparison](full-prize-review.md) currently gives
first-failure lower bounds 588,098,623, 751,541,937 and 859,981,825 at these
rates. Those higher bounds use additional geometric arguments which this
proof does not assemble. They remain a separate comparison. The two smaller named primes lie outside the stated field range. The exact sponsor
thresholds, the gap to the written bounds, and the much larger gaps to the
failure witnesses remain open.
