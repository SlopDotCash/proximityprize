# Retain the actual grade in the half-rate boundary comparison

At length `n=2^30` and dimension `k=2^29`, **351,458,824 errors are safe**.
Every received word has at most `floor(p/2^128)` messages with at least
**722,283,000 joint agreements**. First LIST failure therefore requires
at least **351,458,825 errors**. This adds **9,558** safe errors over
[the published joint-cap result](joint-caps-half.md), or 10,000 over
[combined-722293](combined-722293.md).

The theorem holds for every prime `p>=P_BLS`, every injective prime-field
length-n evaluation grid, every positive finite interleaving width, and
every received word. It includes the
sponsor's BLS-to-256-bit prime regime. The two smaller named benchmark
primes do not satisfy the field-size hypothesis. There is no MCA claim.

## The boundary split uses the same actual grade twice

Keep the primitive irreducible equation, regular trajectories, joint
markings and characteristic guards of [residual synthesis](residual-synthesis.md).
Write `D=k-1`, `t` for total jet degree, and `x` for positive-slot degree.
The weight-eight, degree-22, thirteen-root coefficient case has actual
grade `mu=max_H(2t+x)` in `{50,51,52}`. The selected coefficient supplies
a monomial with `t=21,x=8`; every monomial has `t<=22,x<=8`.

Previously this grade restricted only the direct low-excess comparison.
It also restricts the affine-order support used to bound height excess.
For a source with `t<=V`, derivative weight at most `W`, last exponent
at most `c`, and `2t+x<=Hcap`, use the multiplier support with caps
`V-22,W-8,c-1,Hcap-mu`. Weighted degrees add under multiplication in
the polynomial ring, so this quotient uses the factor's actual grade.
No factor is removed or assigned a second population charge.

The existing triangular chart argument applies: at fixed total degree,
the allowed positive length is bounded by
`min(t,floor((Hcap-2t)))`. This is the same downward support condition
as in [the affine grade comparison](affine-degree-schedule.md).
The exact counts below use its cone formula at both specializations
101 and 100003. These are counting checks, not test characteristics.

Let `(Z,T,U)` and `(Y,T',U')` be the source and multiplier dimensions
and sums of total degrees and derivative weights. Put `z=Z-Y` and
`delta=22D-8`. At agreement marking A, define

```
c_g = rank_source(b-rho*g)-rank_multiplier(b-(rho+1)*g),
L   = (Ab-rho*(delta+A-D+4))*z-D*(T-T')+U-U'+delta*Y,
sigma = Y-rho*z,
C_mu = floor((n*max_g(c_g)-L)/sigma)+1.
```

All orders are positive, all `0<=g<=30` are checked, and `sigma>0`.
The signed quotient comparison excludes every integer excess `e>=C_mu`.
The existing ungraded cutoff `C=525439390` remains available. Hence the
direct comparison need only cover `0<=e<=min(C,max(0,C_mu))`.
The possible overlap at the integer cutoff is harmless. If a cutoff were
negative, the affine comparison would already cover every `e>=0`.

At `A=722283000` the sources and resulting cutoffs are:

| Actual grade | b | W | V | c | Hcap | rho | C_mu |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 50 | 320975 | 215150 | 338525 | 45155 | 794000 | 4175 | 407993913 |
| 51 | 320975 | 215150 | 338525 | 45155 | 794000 | 4175 | 458395468 |
| 52 | 185266 | 125067 | 193309 | 27377 | 423800 | 2375 | 458471356 |

Each source has `W<=237675` and `V<=430090`, the caps already charged
for the weight-eight Newton section. The two excess alternatives give
alternative ways to exclude the same factor, not two sections to sum.

## Direct comparison and the sharp Newton price

Use the support

```
(m,W,V,c,Hcap)=(265500,232685,359907,48856,796875).
```

Subtract the actual grade from the multiplier cap. Let R be the source
rank, and let R' denote the multiplier rank as a function of order. Set

```
s=R'(m-17)-R'(m-18),
o=R-R'(m-17)-17s.
```

Convexity of the triangular rank gives `R-R'(m-g)<=o+s*g` at every
contact. The [sharp Newton cap](marked-contact-half.md), independently
reconstructed from all 1,656 rational-slope partitions and 1,992 compressed
states by the replay, is

```
16g <= 162+38h+c_pair.
```

Here h is the content order and `c_pair` the ordered pair valuation.
The global budgets are `sum h<=e+D` and `sum c_pair<=156D`.
This retains the full discarded singleton degree D. Put

```
L_direct=m*A*(Z-Y)-D*(T-T')+U-U'+(21D-8)*Y.
```

Summing the local supporting plane and using `s>=0`, `38s>=16Y`, and
`e<=C_mu`, the failed comparison would force

```
16L_direct <= n*(16o+162s)+156D*s+(38s-16Y)*(C_mu+D).
```

The exact right-to-left margins, divided down by `16Y`, are respectively
**60000527**, **32372306**, and **32326140**. Thus all three grades pass.
These units measure height-comparison slack, not additional agreements.
The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/JointBoundaryList.lean)
proves the finite-sum inequality and its contradiction under these budgets.

## Degree 23 and the moment schedule

The weight-eight degree-23 grade-54 comparison uses
`(b,W,V,c,Hcap,rho)=(185266,125067,193309,27377,423800,2375)`.
All 32 contacts are checked. The replay selects an admissible joint debit
price by keeping the local order loss and rank debit on the same marked
set. Choose an A-hit set E maximizing the
contact sum G among the retained trajectories. The affine local orders
then sum to at least `Ab-rho*G` on every trajectory. The failed signed
comparison has the form

```
Ab*z-D*(T-T')+U-U'+(delta+e)*Y <= sum_a c_g + rho*z*G.
```

Put `M=max_g c_g` and `Mt=max_g(c_g-lambda*g)`. Use the first bound
outside E and the second inside E, keeping the term `rho*z*G` on that
same set. If `P=rho*z+lambda>=0`, the right side is at most
`(n-A)M+A*Mt+P*(delta+A-D+4+e)` by the separant contact budget.
Its remaining excess coefficient is `Y-P`. Thus the admissible interval
is exactly `-rho*z<=lambda<=Y-rho*z`. The nonnegative total price
`P=rho*z+lambda` multiplies the marked contact budget. A negative lambda
alone must never multiply that budget. This row works at 722114597 hits;
this local cutoff is not the whole-list cutoff. Its charge is the maximum
of its inherited charge and the charge at its actual new source caps.

The inherited single-quadratic full-fibre recurrence needs 126 sections at the target marking,
which exceeds its verifier's 100-section allowance. Reducing rounding
slack or refining the curvature subdivision does not repair that count.
Use instead

```
(m,W,V,c,Hcap)=(384000,284211,515244,52684,1803939),
```

with the existing `3t+2x` cap and 64 occupied-order intervals. The difficult
`r=6,pi=1^11 2^3` pattern now has a 97-section schedule. No coefficient
price is weakened: the full-fibre quadratic inequalities are rechecked
on every local state. Each step's positive interpolation margin, curve
overlap, strict descent and endpoint zero are also checked directly from
its rational inputs, independently of the schedule constructor.
Every population charge must use the new source caps and the actual
maximum number of sections. The subsequently published
[switching moment comparison](joint-caps-half.md#five-sections-instead-of-thirty-two)
finishes this pattern in five sections at the same marking. The enlarged
source here is a sufficient certificate, not an improvement over that
recurrence; the new endpoint gain comes from the actual-grade boundary split.

## Assembly and proof boundary

The driver verifies all 46 rows of the [weighted degree-25
comparison](degree25-weighted.md) at 722,283,000 hits. Checking the
lowest grade alone would leave the highest one unverified.

The driver assigns all 268 triples using two independently constructed
inventories. It takes the six primary cuts and boundary cases from
[combined-722293](combined-722293.md), replays all remaining low-weight and
early weight-eleven cases at the new marking, and retains the original
lower markings where applicable. The three standalone degree cuts of the
low-weight component are not used: the initial component independently
covers their complement. Exactly its 55 finite terminal triples are
replayed, with 48 entering the disjoint residual partition.

The complete replay exits zero and gives the following disjoint partition.

| Contribution | Triples | Agreements used |
|---|---:|---:|
| Initial primary cuts | 172 | 722283000 |
| Affine boundary, weights 8–11 | 14 | 722283000 |
| Upper weights, degree 22 | 8 | 722000000 |
| Weight-12 boundary, degrees 25–27 | 6 | 722283000 |
| Low-weight terminal cases | 48 | 722283000 |
| Weight 11, degrees 22–24 | 6 | 722283000 |
| Weighted degree 25 | 2 | 722283000 |
| Weight 11, degrees 26–28 | 6 | 722283000 |
| Weight 12, degrees 22–24 | 6 | 722000000 |

The maximum charge in the remaining 68 cases is
`42811397440944656309656790259924165170`. The maximum over all 268 is
`135716351763242027709850028243660800000`. Both are strictly less than
`R=146759943553630590310599705471681762236`, contradicting the regular
population forced by an overflowing list. Every section within a case
is charged; these maxima run only over alternative cases of one factor.

All 1,208 moment patterns, 567,386 inherited moment states, 11,473 full-fibre
states and 482 signed comparisons pass at the target marking. The three
refined moment schedules use 6, 97 and 11 sections. A separate complete
low-weight run produces exactly the same report as the corresponding
component of the full replay. Independent controls include 48 direct
support counts, 144 chart matrices and 112,320 marked-set inequalities.

The Lean file passes all 14 theorem axiom checks, with dependencies only
among `propext`, `Classical.choice`, and `Quot.sound`. A separate checker
matches all 152 table entries, including 125 contact costs, all five scalar
constants, and the source, margin and population formulas to the fresh
replay report. This checks transcription. The first command below must generate
the report from the parameters to validate the calculations.

The complete geometry remains written. Finite arithmetic certificates in
Lean do not identify the chart ranks, formalize the Newton classification,
or supply an operational LIST theorem. No gain in formal four-rate LIST
or MCA endpoints, no exact first failure, and no prize closure follows
from those certificates alone. Mixed nonlinear and pure-value factors
of the leading coefficient remain unclassified.

Run these checks at the repository root with assertions enabled.

```sh
python3 -B -m scripts.probes.probe_joint_boundary_list --jobs 3 --report /tmp/joint-boundary-list.json
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/JointBoundaryList.lean
python3 -B scripts/probes/verify_joint_boundary_tables.py /tmp/joint-boundary-list.json
```

Every process has a 4 GiB address-space limit. The driver allows at most
four workers, at most 20 GiB including its parent. It rejects `-O`.
