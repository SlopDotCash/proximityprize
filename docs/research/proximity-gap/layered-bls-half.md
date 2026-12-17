# A layered support raises the BLS half-rate Lean floor by 8,461

At `n = 2^30`, rate `1/2`, and sponsor tolerance `2^-128`, the new
`LayeredBlsHalf.bracket` returns the actual `RankReview.listAnswer` on every
supplied smooth injected domain and every positive interleaving width, for
prime `P_BLS ≤ p < 2^256`. Its first-failure error count is at least
**344,879,748**. The bracket takes the maximum with all previously certified adaptive
field-size floors, and inherits the previous upper endpoint.

The previous BLS Lean floor was **344,871,287**. Thus the gain at the BLS
endpoint itself is **8,461**.
Closed-radius safety holds through **344,879,747** errors, equivalently at
least **728,862,077** agreements. Safety needs only an injected domain;
smoothness and positive width enter the inherited existence theorem.

The written **351,392,825** floor in `combined-722349.md` remains a different,
stronger written result whose geometric inputs have not been discharged in
the end-to-end Lean theorem. This contribution does not certify that number,
solve the full prize, improve correlated agreement, or assert a result for
the much smaller named-prime benchmarks. The new weighted-flag charge and
the exclusions of dimension splits `(60,73)` and `(73,60)` in `PrizeSandwich`
do not supply the missing local-rank geometry; this operational theorem does
not duplicate those conditional geometric comparisons.

## New inequality

`LayeredTriangularContact.rank_le_budget` allows the derivative-weight ceiling
`W(t)` to depend on total jet degree. Every existing triangular product
identity preserves that degree, so its tails use the same `W(t)` as its
leading column. The origin argument does not require monotonicity of `W`.
The private product-identity proofs from `TriangularContact` are reproduced
with attribution because their witness API is not exported; the new result
is the support-dependent rank inequality, not new product identities.

`LayeredTriangularRank.local_rank` then handles **every field, every point
`(x,y)`, and any finite family of columns** satisfying total degree at most
`V` and derivative weight at most `W(t)`, provided `W` is nonincreasing.
Translation can lower total degree and cannot increase derivative weight,
which preserves this support condition. No generic-position or received-word
hypothesis is supplied.

Here is its explicit bound. For each `0 ≤ t ≤ V`, sum over nonnegative
`(i,j,a)` with `i+2j+3a ≤ W(t)` and `i+j+a ≤ t`. Put

```
b = t-i-j-a
z = W(t)-i-2j-3a
d = min(3b, 3z, z+i+j, floor((6z+3i)/4)).
```

The local rank is at most the sum of `max(0,m-b-d)` over these indices.
`LayeredTriangularThree.constant_fast` proves that a constant ceiling recovers
the existing arithmetic-progression evaluator. It also makes blocked
profiles inexpensive to certify in the kernel.

`LayeredStaircaseLists.certificate` combines this rank with the existing
staircase height bounds and the actual source dimension. Its
`OutputSound.all_width` carries the result through scalarization and the
separant-chain list bound.

## Exact production certificate

Use multiplicity `m=105`, maximum total degree `V=142`, and top exponent cap
`c=19`. The weight profile is

| Total degree | Weight ceiling |
|---|---:|
| 0–139 | 59 |
| 140 | 58 |
| 141 | 53 |
| 142 | 46 |

The top-exponent height ceilings, indexed from zero through nineteen, are

```
[142,142,142,142,142,142,142,142,
 141,141,141,141,141,
 140,140,140,140,138,136,136].
```

At `k=536870912`, `A=728862077`, the certificates are:

| Quantity | Exact value |
|---|---:|
| Local rank bound | 22923146 |
| Source dimension | 24613540598990450 |
| Source minus `2^30 × rank` | 1132146 |
| Source slope per agreement | 81766020 |
| Cubic charge moment | 7046970645780039197942664491020847560 |
| Quadratic charge moment | 116634718331476853787731881 |
| Sufficient integer list budget | 154087832010777052429757950435850238240 |

The last number is at most `floor(P_BLS/2^128)`. All numerical inputs to the
operational theorem are checked by kernel reduction or rational arithmetic
proofs. The replay independently checks the rank with arithmetic-progression
sums over four blocks, as well as direct enumeration by degree.

`LayeredBlsHalf.boundary` also checks that the source surplus fails at
`A-1=728862076` **for this fixed shape**. This is not an impossibility theorem
for other shapes or arguments.

## Search and validation

Simultaneous height optimization of the old constant-weight shape did not
produce a BLS improvement. Allowing a smaller weight ceiling in the final
homogeneous slices did. A first two-block certificate gained 3,825; joint
height and weight refinement produced the 8,461 gain above. Additional
searches over nearby multiplicities and several simultaneous height changes
did not improve it. No global optimality claim rests on the optimizer.

The optional exact dynamic program replays selection of the weight profile
among all nonincreasing profiles with values from 40 through 64, with the
other displayed parameters fixed. It is discovery evidence, not a Lean
optimality theorem.

```
python3 scripts/probes/replay_layered_bls_half.py --search
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/LayeredTriangularContact.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/LayeredTriangularThree.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/LayeredTriangularRank.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/LayeredStaircaseSource.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/LayeredStaircaseList.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/LayeredBlsHalf.lean
```

Build missing imports only with `scripts/lake-locked.sh build <module>`.
The existing cache and warm scripts were not rerun. Direct kernel evaluation
of the full layered rank was stopped because it was slow; the proved
constant-layer summation identity replaces it with one rectangle and three
boundary slices. Concrete successor indices originally caused long kernel conversions. The
final symbolic `fast_step` avoids those conversions; the complete operational
module passed in 11 seconds. All six new Lean modules passed `pg-iterate`,
with printed axioms contained in `propext`, `Classical.choice`, `Quot.sound`.
There are no additional axioms, admissions, or native proof evaluation.

A [cap on positive derivative factors](flag-bls-half.md) improves this
calculation, and [multiplicity 104](flag-bls-half104.md) gives the largest
of these three certified gains.
