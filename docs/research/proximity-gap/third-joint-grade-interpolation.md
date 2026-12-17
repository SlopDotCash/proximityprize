# Joint-product interpolation on nonrectangular grades

The [joint cap](third-joint-tapered-comparison.md) also improves the
charged calculation for every tapered schedule.

The seven supported high-jet products now give an unconditional count for the
**canonical local interpolation matrix**, and hence an actual received-curve
certificate. The two ceilings may depend on total jet degree. The proof retains
the joint high-jet ceiling during every replacement and during translation.
It applies over every field, including characteristics two and three.

This result proves the interpolation step needed to charge the full list.
The numerical example below improves its triangular comparison by 15,357
agreements and exceeds the newly formalized quarter-rate list number. It is
weaker than the current written quarter-rate first-failure floor 599,662,225
in [the current list ledger](grand-list-experiments.md). No claim of prize
closure or improvement over that stronger applicable result is made.

## The count

Write a jet monomial as `U0^s U1^i U2^j U3^l`. Put

$$
 t=s+i+j+l,\qquad I=i+2j+3l.
$$

Let `W,K : ℕ → ℕ`. At grade `t` allow precisely

$$
 I\le W(t),\qquad j+l\le K(t).
$$

For each allowed monomial set `z=W(t)-I`, `q=K(t)-j-l`, and

$$
 g=\min\left(3s,3z,z+i+j,
 \left\lfloor\frac{6z+3i}{4}\right\rfloor,
 s+2q,z+2q,z+q+\lfloor i/2\rfloor\right).
$$

The product count and the source count are

$$
 R=\sum_{t=0}^{V}\ \sum_{\substack{s+i+j+l=t\\I\le W(t),\ j+l\le K(t)}}
       (m-s-g)_+,
$$
$$
 S=\sum_{t=0}^{V}C_t(L-Dt)_+,
 \qquad C_t=\#\{(s,i,j,l):s+i+j+l=t,\ I\le W(t),\ j+l\le K(t)\}.
$$

All subtraction in the Lean definitions is natural subtraction. Empty strips,
zero multiplicity, zero caps and cutoffs below `Dt` are included. This is an
upper bound on rank, not a formula for the exact rank in every characteristic.
There is no separate cap on `l` in this theorem.

The earlier [product theorem](third-joint-product-rank.md) constructs all
seven-parent products with a unit initial coefficient and the prescribed
support. The new [block summation](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointGradeCount.lean)
proves, for every grade, that summing its complementary-weight block bounds
is exactly the inner sum above. In a block indexed by `z0`, the lower index
is `W-z0` and output cutoff is `W+m-z0-t`. A fixed source monomial is counted
for exactly `m-s-g` positive scalar positions. The proof counts the half-open
integer interval and retains saturated subtraction at both ends.

## Physical columns and translation

The [physical-chart proof](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointLocalContact.lean)
works in any commutative ring with

$$
 U_0=T(V-TB+T^2C-T^3E),\quad U_1=V,\quad U_2=B,\quad U_3=C.
$$

Each of the same seven integral identities has a tail of later columns,
preserving total degree and consuming its derivative and joint resources.
Their leading-column contact is `s+g`. Products preserve all these properties.
The seven physical identities are checked by `ring`; the arbitrary-product
realization uses the previously proved `Attains` theorem.

After a readout killing multiples of `T^m`, every column `T^a U^e` with
`a ≥ m-s-g` reduces to later columns. Induction on the number of larger
allowed initial keys terminates. The remaining columns are indexed by
`0 ≤ a < m-s-g`, so their number is `R`. No generic-rank assumption or
chosen-kernel premise enters this proof. In the canonical normalization,
`E` is the negative of the error coordinate; the normalized error map and
its coefficient readout are injectively related to the canonical constraints.

For translated sites require **both `W` and `K` to be nonincreasing**.
Translation in `X` and `U0` can lower the total grade; derivative weight and
joint high-jet degree cannot increase. Thus a source monomial and all its
translated terms stay within the ceilings for their new grades. The
[canonical matrix theorem](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointInterpolationRank.lean)
proves that every finite selected column family has rank at most `R` at every
site and received value. Scalar exponents are unrestricted in this statement.

The same module explicitly indexes the `S` source columns with scalar exponent
`a < L-Dt` and proves their cardinality. If `L ≤ mA`, `k ≤ D+1`, and `nR < S`,
then on every injective `n`-site grid and every received curve of degree at
most `ℓ` it constructs a canonical certificate with scalar height

$$
 H=\left\lfloor\frac{nR\,\ell V}{S-nR}\right\rfloor.
$$

The equation preserves both profile ceilings. Nonzeroness after every
extension-field specialization and the degree-bounded message identities are
part of the returned canonical certificate. This removes the previously open
local-matrix and source-supply bridges for this single joint-cap product count.

## Using the existing list count

[ThirdJointProfileList](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointProfileList.lean)
feeds this certificate directly to the coordinator's
[GradedPinnedLists](../../../ArkLib/Research/ProximityGap/Frontier/GradedPinnedList.lean).
It does not reprove or alter weighted regular counting. Its `Sound` structure
requires the explicit surplus, antitone ceilings, top-jet cap and actual affine
grade, plus the existing admissibility guards. `Sound.close_list` bounds every
center, including singular solutions, with no rank premise.

For affine grade `J`, weights `u+bi`, top cap `c`, and total cap `V`, the charge is

$$
 \frac{J\,[kn\max(u,b+2(J-u-3b)_+)/A]^3}{\prod_{i=0}^3(u+bi)}
 +D_2 P(D_2)^2+D_1P(D_1)+D_0,
$$

where `D2=2cV`, `D1=2D2²`, `D0=2D1²` and
`P(d)=kn max(1,2(d-1))/A`. These are the existing regular and singular charges.
The characteristic must be zero or exceed the recursive guard and `k-1`.
The ordinary rational-function projection argument then gives the same budget
at every positive interleaving width over the prime fields in question.

## Exact production comparison

At `n=2^30`, `k=2^28`, use

```
m=540  V=963  D=k-1  L=m*A
W(t)=min(435, floor((2684-t)/4))  for 0<=t<=963
K(t)=194
A=479065605  u=1  b=4  J=2684  c=145
```

Extend `W` to all natural grades using natural subtraction in the numerator.
Both ceilings are nonincreasing. There are six actual derivative ceilings:
435 through grade 944, then 434,433,432,431 on successive groups of four
grades, and 430 on grades 961–963. The monomial affine grade is at most 2684.
This is an actual nonrectangular support with a binding joint ceiling; it is
not the old triangular count applied to a trimmed source.

The [exact replay](../../../scripts/probes/probe_third_joint_grade_count.py)
obtains:

| Quantity | Joint products | Unrestricted triangular comparison |
|---|---:|---:|
| Local rank bound | 172043853293 | 172689202565 |
| Jet monomials | 1782996148 | 1789679889 |
| Sum of total grades | 1030125725397 | 1034040844067 |
| Least agreement from strict surplus | 479065605 | 479080962 |

The triangular comparison allows all high jets under the **same `W(t)`** and
uses its own larger source. Both supports have the same total, last-jet and
affine-grade caps, so they use the same charge. If instead the old triangular
rank is used with the smaller joint-capped source, the least agreement is
479785303. Summing unrestricted product gains only over capped columns would
be invalid, as the boundary example below demonstrates.

The new source dimension is `184730681507167600965`, and its strict surplus
is `664353374533`. Decreasing `A` by one makes this fixed-profile surplus
negative. The ceiling of the full list charge is
`152699483191971581383687598702473327712`, below the BLS budget
`154095187621958656428822154526901524485`. The weight, fibre, characteristic,
scalar-degree and affine-grade guards are checked exactly.

Consequently this written numerical specialization gives safety through
**594,676,219** errors, or first failure at least **594,676,220**, on injective
grids and at every positive width for primes at least the BLS scalar prime.
For comparison the tapered Lean floor of 594,662,866 is 13,354 lower.
The stronger written floor of 599,662,225 is 4,986,005 higher. The
production integer sums here have an independent executable replay.
The numerical specialization still needs a Lean evaluation of those sums.

## Two necessary boundaries

1. **Joint slack cannot be omitted.** Take `m=3,V=1,W=3,K=0`.
   Modulo `T³`, the allowed columns span
   `1,T,T²,V,TV,T²V,T²B`, so the rank is exactly seven over every field.
   The unrestricted gain incorrectly assigns three extra orders to `U0`
   and gives six when summed only over this capped support. The joint-product
   count gives seven. Lean checks the count; the explicit basis proves the
   lower bound, and the replay verifies it over four fields.
2. **Translation needs downward closure.** Take `m=2,V=2`, ceilings
   `W=(0,0,2)` and `K=(0,0,0)`. The origin count is five. Translate the
   received value to one. Modulo `T²`, the columns span
   `1,T,V,TV,V²,TV²`, of dimension six over every field. In particular
   `U0=1+TV` and `U0*U1=V+TV²` supply the additional grade-one direction.
   The increasing derivative ceiling violates the theorem's hypothesis.

## Verification and remaining work

The replay compares direct grade enumeration in C++ with independent Python
sums over positive-jet exponents and intervals of constant ceiling. The latter
uses three arithmetic progressions for `min(3s,s+2q,a)`; 4704 exact small tests
check that formula against direct summation. It also checks 162 independent
finite enumerations and 648 ranks of physical local matrices over
`Q,F2,F3,F65537`, both at the origin and after translation. These field checks
are tests, not an extrapolation; universality comes from Lean.

All four Lean modules print their public result axioms. Only `propext`,
`Classical.choice` and `Quot.sound` occur. There are no admissions,
`native_decide`, new field hypotheses or unproved kernel premises.

Replay from the repository root:

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ThirdJointProfileList
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointGradeCount.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointLocalContact.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointInterpolationRank.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointProfileList.lean
python3 -B scripts/probes/probe_third_joint_grade_count.py
```

The seven-term product formula and the identities are inherited from the
previous work; the new result is their full nonrectangular canonical
interpolation and list interface. The independent last-jet cap is still absent.
For a better written prize endpoint, the new count must replace a binding
comparison in the stronger component argument, with its auxiliary and terminal
charges retained. The present standalone list charge does not do that.
No new MCA or named-prime safety number is asserted.
