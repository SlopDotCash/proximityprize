# Complete weight 8–10 contribution at 722,298,000 agreements

The [exact replay](../../../scripts/probes/fourth_order_lists/fibre_low_weight.py)
verifies every weight 8–10 case from the residual census at
**722,298,000 hits**, 51,000 fewer than [combined-722349.md](combined-722349.md).
This part of [the combined proof](combined-722298.md)
uses `n=2^30`, `D=2^29-1`, a
prime at least the BLS scalar prime, an arbitrary injective grid and
positive finite interleaving width with packed **joint** hits. It has
no nonjoint MCA conclusion.

The three degree cuts are `(8,39)`, `(9,37)`, `(10,34)` with positive
margins 1,114,467, 2,299,340 and 1,289,438. They leave exactly 55
low-weight terminal triples: `(1,8,21..38)`, `(1,9,24..36)`, and
`(q,10,22..33)` for `q=1,2`. All seven additional triples relative
to the old 48 low-weight cases are verified. Each primary cofactor
charge is recomputed over its complete actual scope and is below
`R=146759943553630590310599705471681762236`.

The maximum terminal charge is now
`10684093268314954195870023813227146006 < R`.
The verifier uses actual support caps and section lengths. The inherited
19-section allowance is not reused for the new moment branch.

## The new comparison

[Marked full-fibre moments](fibre-moments.md) remove the obstruction
in three retained patterns. The mean polynomial gives a weighted
marked-incidence budget `sum x_a I_i(a)<=D+E_i`, after removing at
most one group mean. Applying this budget to the linear term of the
quadratic local inequality is stronger than charging all full fibres
with the unweighted budget `n-A+D+E_i`. The three new certificates
check 11,473 states and use 6, 29 and 9 sections.

All 1,208 inherited moment patterns and their 567,386 compressed
states are also checked. The three patterns that fail the inherited
schedule receive the new full-fibre certificates; the extra states
are separately recorded. The final maximum moment schedule is 29.
Weight ten is charged for 29 sections at the enlarged source caps;
weight nine retains 59 sections. The existing `2d` exception allowance
covers coefficient roots and the newly excluded means.

All 482 signed comparisons pass, with minimum 1,110,683. For each
old row that fails, the verifier selects and explicitly checks one
of four displayed source supports, preserving its local price vector
and both alternatives when present. For comparison, at 722,300,000 hits one useful change is doubling
the ungraded support from `(50000,42013,67994,8482)` to
`(100000,84026,135988,16964)`. In the weight-ten degree-24
`r=8, pi=1^8 2^4` comparison, this changes the margin from
-267,832 to +1,504,999 while remaining inside the inherited cofactor
caps. Every selected support and its margin is in the JSON report.

The affine sources at weights nine and ten retain the actual grade
`2t+x` of the equation. The verifier checks each possible grade and the
rank debit under both integer specializations. The two weight-eight
Newton schedules have seven and sixteen sections.

## Source curvature

The weight-eight Newton source is
`(m,W,v,c,C)=(321000,237675,430090,43950,1513450)`.
For exceptional moment patterns use
`(320000,237343,429370,44154,1502283)`.
All source quantities and quotient masses are recomputed from these
actual supports. The same triangular-rank and proper-section inputs
are used; only their support parameters and occupied-order estimates
change.

We refine the [eight-interval argument](nine-ranges.md#occupied-orders-in-eight-intervals).
Let `h=floor((C-3v)/2)`, choose `ell=floor(9m/10)`, and divide the
positive displacement range into `s=64` intervals. Put

```
X_i = min(h, floor((v+3h-m-floor(ell*i*(n-A)/(n*s))-1)/4)),
S_i = #{positive tuples: weight<=W, last<=c, length<=X_i},
J   = 9P/7 - (2/7) sum_i (2s-2i+1) S_i/s^2,
K   = 3P - 2S_s.
```

Here P counts all positive tuples under the weight and last caps.
The exact checks give `v+3h-4X_i > m+ell*i*(1-A/n)/s`.
The decreasing triangular branch is therefore absent on the indicated
initial fraction of the positive displacement interval, and absent
on the negative side for these tuples. The same increasing-branch
and parity estimates as the cited proof give
`R(m+z)<=R(m)+z R'_-(m)+J z^2/2+K|z|`.
The identity of the successive square differences is
`(1-(i-1)/s)^2-(1-i/s)^2=(2s-2i+1)/s^2`.
Using ell rather than m to delimit the range is justified by the
actual perturbation `z_a=ell sqrt(V0/V)(p_a-A/n)`.
No unproved improvement of the triangular rank is assumed.

The [source and schedule checker](../../../scripts/probes/fourth_order_lists/curvature_descent.py)
verifies each threshold, the two exact rank/mass specializations,
positive gain, every local-curve overlap and strict interpolation
inequality, and termination at zero. All arithmetic is integral or
rational. The moment fallback prices are explicit in the replay;
they are checked on every compressed local state.

## Repairing the weight-eight direct comparison

The degree-22 excess cutoff is 512,194,901. Direct reuse of the old
thirteen-root coefficient comparison fails here. For that pattern,
`r=8` and `pi=1^13`, the actual `2t+x` grade is one of 50, 51, 52:
the coefficient supplies a monomial of total degree 21 and positive
length 8, while total degree is 22 and derivative weight is 8.

Use source `(m,W,v,c,H)=(266125,228935,357407,46981,805000)`
with the `2t+x` cap, subtracting the actual grade on the multiplier
support. Use content price 155,208,600, pair price 4,084,437,
denominator `10^8` and the multiplier-rank supporting line at `m-17`.
Reserve the complete `(content_price-M)(cutoff+D)` excess term,
including the discarded singleton degree. The three exact normalized
margins are 2,838,121, 1,811,151 and 784,038. All local Newton states
are checked. The source caps fit within the already charged weight-eight
Newton source. The other direct comparisons are recomputed unchanged.

## Reproduction and proof boundary

```
python3 -B -m scripts.probes.fourth_order_lists.fibre_moments --agreements 722298000 --report /tmp/fibre-moments-final.json
python3 -B -m scripts.probes.fourth_order_lists.fibre_low_weight --report /tmp/fibre-low-weight-final.json
```

An additional command checks the counts at two specializations.

```
python3 -B -m scripts.probes.fourth_order_lists.graded_contact --include-nine --dual-count --agreements 722298000 --report /tmp/graded-contact-final.json
```

These use the standard library and the in-tree exact engines. New
checks raise explicit errors, and disabled assertions are rejected.
The final JSON charges supersede historical charge lines printed by
inherited functions. The residual construction, triangular-rank
theorem, Newton budget identities and proper-section geometry are
written inputs. Each section is charged at the caps used to produce it.
