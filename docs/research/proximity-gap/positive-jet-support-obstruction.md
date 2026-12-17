# Exact limits of support-only rank refinements on the four graded profiles

For every local displacement block of the four
[shaped positive-jet profiles](positive-jet-mca.md), an exact matching and a
vertex cover have the same size. This determines the best upper rank bound
obtainable from that block's allowed nonzero positions alone. The finite
certificates have an independent integer checker; they are not kernel-
checked production rank computations.

The abstract obstruction is formalized in
[`SupportMatchingObstruction`](../../../ArkLib/Research/ProximityGap/Frontier/SupportMatchingObstruction.lean).
For any field, finite row and column types, and injections of `Fin r` into
both, if the matched positions are allowed, `exists_rank_matching` constructs
a matrix supported on the allowed positions with rank exactly `r`.
`universal_ceiling_ge_matching` consequently forces every rank ceiling
valid for all matrices with that allowed support to be at least `r`.
This is the usual partial-permutation argument, applied here to rule out a
larger improvement from the full support pattern of the production profiles.
It says nothing about the rank of a particular coefficient matrix.

## The exact graph

At total degree `t` and displacement `z`, a source column is a positive pair
`(a,b)` in the selected shape, with `a+b ≤ t` and `W-z ≤ a+2b ≤ W`.
After removing the prescribed displacement power, its Taylor polynomial is

```
V^a B^b (V-B+E)^(t-a-b).
```

A row is `(Bexp,Eexp)` with `Bexp+Eexp ≤ t` and

```
W-z-t ≤ Bexp+2 Eexp < W+m-z-t.
```

The coefficient is zero unless `Bexp ≥ b` and
`t-Bexp-Eexp ≥ a`. In the remaining cases it is

```
(-1)^(Bexp-b) choose(t-a-b,Eexp) choose(t-a-b-Eexp,Bexp-b).
```

It is nonzero in characteristic zero and in characteristic greater than
`t`. This follows from the factorial formula, whose factors are at most
`t`; no small-prime extrapolation is used. In the prime-field production
range, `p ≥ P_BLS > t` for every block. This algebraic identification of
the Taylor graph is written here; the new Lean theorem concerns an arbitrary
supplied allowed support.

The source location exponent is `x=z-W+a+2b`. Its nonnegativity is exactly
the column's lower weight inequality. The induced contact order is
`z-W+t+Bexp+2 Eexp`, which gives the row interval. Thus the graph retains
both positive-exponent restrictions; it is stronger than counting rows and
columns or imposing a cut only on the top exponent.

## Primal and dual certificates

[`probe_positive_jet_matching.py`](../../../scripts/probes/probe_positive_jet_matching.py)
uses an augmenting-path search to obtain a matching, then alternating
reachability to obtain a vertex cover. A separate verifier checks unique
matched endpoints, every matched edge, every covered edge, and equality
of the two sizes. These checks prove maximality and minimality without
trusting the search algorithm. For each matching, the checker also evaluates
the corresponding nonzero integer multinomial entries.

The graph construction is checked independently by multiplying the linear
polynomial repeatedly for every source monomial through degree eight.
The matching code is checked against exhaustive enumeration on every
bipartite graph with at most three vertices per side in the tested sizes.
The production certificates themselves cover every block at its full
integer parameters; the small checks are only implementation tests.

| Rate | Blocks checked | Blocks improved | Previous sum of rank bounds | Exact structural sum | Rank saving |
|---|---:|---:|---:|---:|---:|
| 1/2 | 3,968 | 12 | 73,469 | 73,452 | 17 |
| 1/4 | 5,092 | 25 | 92,484 | 92,439 | 45 |
| 1/8 | 7,227 | 10 | 111,569 | 111,557 | 12 |
| 1/16 | 10,140 | 42 | 137,144 | 137,077 | 67 |

At fixed source shapes, total caps, multiplicities, derivative bands and
incidence cuts, inserting these optimal structural ranks into the existing
scalar-height and chain-charge formulas gives the following arithmetic
limits. These are **not new Lean MCA bounds**.

| Rate | Least agreement passing that fixed arithmetic | Scalar height | Extra errors beyond the formal bundle |
|---|---:|---:|---:|
| 1/2 | 739,317,123 | 1,081 | 71,481 |
| 1/4 | 497,336,298 | 1,475 | 100,049 |
| 1/8 | 334,447,970 | 1,937 | 14,813 |
| 1/16 | 225,785,725 | 2,294 | 48,153 |

The checker derives each minimal height from the strict scalar-slot
inequality, verifies the full rounded charge, and verifies failure at one
fewer agreement. On the permitted agreement interval, increasing agreement
increases every source-slot count, decreases the required height, and
weakly decreases each incidence factor and rounded charge. Bisection is
therefore valid for these fixed profiles. It does not optimize any other
parameter or prove a universal barrier for interpolation.

## Scope and reproduction

Support-only means a ceiling valid for every matrix which is zero outside
the permitted positions; further zeros inside are allowed. The sharpness
witness in Lean is a partial permutation matrix. Actual Taylor coefficients
have additional identities, so their rank can be lower. The result does not
exclude stronger line/conic geometry, different support shapes, different
interpolation orders, cross-grade dependence, or a sharper separant count.
Nor does it imply any MCA failure or determine a prize threshold.

```bash
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SupportMatchingObstruction.lean
python3 scripts/probes/probe_positive_jet_matching.py
```

Both passed. The Lean module prints both theorem axiom sets, each contained
in `{propext, Classical.choice, Quot.sound}`. The Python checker uses only
the standard library, integer arithmetic, and the exact rational charge
function from the accompanying production replay. There is no floating-point
rank test, field sampling, or dependence on a numerical optimization solver.
