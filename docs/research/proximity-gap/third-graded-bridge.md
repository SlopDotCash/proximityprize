# Graded third-order interpolation at production length

The [third-order line theorem](../../../ArkLib/Research/ProximityGap/Frontier/ThirdOrderLineProjection.lean)
proves a **77-bit** half-rate affine-line bound through **344,548,885 errors**
on any injection of $2^{30}$ sites over a finite field of order at least
the BLS scalar prime and characteristic at least $2^{29}$. The same
calculation extends equality of the full scalar and interleaved maximum
list sizes to **440,709,899 errors**. The [128-bit result](positive-jet-covers.md)
uses different interpolation and counting estimates.

## What is connected

[ThirdGradedRank.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdGradedRank.lean)
retains the existing three-derivative displacement-block bound after restricting
to one total jet grade, arbitrary selected rows and arbitrary source columns.

[TriangularGrade.lean](../../../ArkLib/Research/ProximityGap/Frontier/TriangularGrade.lean)
refines the existing `TriangularContact.rank_le_budget` proof to one homogeneous
jet grade. Every triangular tail has the same total jet degree as its pivot.
Thus the finite spanning family can be counted separately in each grade.
The constructive cancellations and their allocation are from the existing
`TriangularContact`, `TriangularAllocation` and `TriangularThree` modules;
this work adds their graded restriction and scalar-height application.

For total degree `t`, write the positive-jet exponents as `a,b,c`, put
`s=t-a-b-c`, `I=a+2b+3c` and `h=W-I`. The proved layer bound is

```
R_t = sum max(0, m-s-min(3s,3h,h+a+b,floor((6h+3a)/4))),
```

where the sum ranges over `a+b+c ≤ t` and `I ≤ W`.
[ThirdTriangularRank.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdTriangularRank.lean)
proves this bound for the actual translated local matrices over **every field**.
It does not assume that the bound is the exact rank.

[ThirdGradedCertificate.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdGradedCertificate.lean)
selects a row basis separately for each site and grade over the fraction field.
A grade-`t` row costs `H+1-t` scalar coefficients. The shifted polynomial-kernel
construction gives primitive coefficients, so the interpolant remains nonzero
after every extension-field specialization. Its conclusion retains

```
coeff(Q,u) in degreeLT F (H+1-totalJetDegree(u)),
```

in addition to the actual `SymbolicReceivedCurve.Certificate` and chosen-column
support. There is no supplied rank or geometric hypothesis in the constructor;
its explicit integer surplus is the sufficient hypothesis.

[ThirdGradedSlots.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdGradedSlots.lean)
instantiates the columns with `X^x Y0^s Y1^a Y2^b Y3^c`, using
`x+(k-1)t < mA`, `I ≤ W`, `t ≤ v`. The source dimension is exactly

```
sum_t C3(t,W+1) * (mA-(k-1)t) * (H+1-t).
```

This deliberately uses the coarse location cutoff. The written derivative-product
profile has further caps and sharper ranks; its height 4201 is not asserted here.

## Kernel-checked production constants

[ThirdGradedProduction.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdGradedProduction.lean)
uses `(m,W,v,H)=(108,62,146,6315)`.

| Quantity | Exact value |
|---|---:|
| Scalar source slots | 185714479457171051277 |
| Scalar rows per site | 172960078584 |
| Scalar rows over all sites | 185714470257967497216 |
| Strict surplus | 9199203554061 |

The certificate's nonzero specializations and all degree-bounded message
identities are proved, not assumed. There is no characteristic, smoothness,
field-size or rank assumption beyond having the injective grid and the stated
received line.

The independent integer replay also gives total local rank 27635402, against
27696089 from the older block minimum. Weighting by the scalar heights saves
376876658 scalar equations per site. The old bound has negative surplus at this
profile. At height 6314 the new profile has deficit 33479433284576. That last
boundary check is exact executable evidence for this fixed profile, not a
kernel theorem or a global optimality claim.

## Passing from interpolation to recovery

The same certificate is valid for affine received lines, simultaneously
for all decoded polynomials at the requested number of agreements.
Use the [stage theorem](../../../ArkLib/Research/ProximityGap/Frontier/SecondOrderSharpProduction.lean)
with $L=550136790$, $K=k$, $A=729192939$, $v=146$ and $H=6315$.
For $r=0,1,2,3$ write

$$
P_r(a)=\prod_{i=1}^r \frac{n-k+i}{a-k+i},\quad
J=1+2k(v-1),\quad Z=1+2kH.
$$

Every stage costs at most the ceiling of

$$
\bigl(HJ+(r+1)vZ\bigr)J^r
\frac{n-L+1}{A-L+1}P_r(A)
+ (n-L)vJ^r P_r(L).
$$

Lean bounds all four ceilings by
$S=1205824699645272682448878564178740209957830426713116$.
There are at most $v$ stages. The total exceptional count is at most

$$
C=H+vS=176050406148209811637536270370096070653843242300121251.
$$

Since $C2^{77}\le P_{\rm BLS}<C2^{78}$, this certificate gives
77 bits at BLS. For every field satisfying the characteristic condition
and $|F|>C$, the line error is strictly below one. Consequently the
[projection and generator comparisons](field-size-projection.md) apply.
The generator comparison reaches $n-A=344548885$ errors. The full-list
comparison reaches $\lfloor(n-k+1+n-A)/2\rfloor=440709899$. Neither
comparison assumes that the list fits the sponsor budget. The new
bounds are checked in Lean independently of the Python replay.

## The remaining MCA obstacle

[ThirdMcaStageBarrier.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdMcaStageBarrier.lean)
proves, for `A ≤ n` and `L ≤ A`, with the API's standard Taylor exponent `2k`,

```
h*(1+2k*(v-1))^4 ≤ regularPowerBatchedAgreementSharpBound 3 n 1 k k L A v h.
```

Consequently the generic order-three stage charge exceeds `floor(p/2^128)`
whenever the left side is at least `2^128` and `p < 2^256`. At production length,
height at least one suffices once the stage degree reaches the following values:

| Rate | Stage degree sufficient for the obstruction |
|---|---:|
| 1/2 | 5 |
| 1/4 | 9 |
| 1/8 | 17 |
| 1/16 | 33 |

This is a limitation of the quoted upper-bound certificate at that exponent. It is **not** a
lower bound on the actual bad-scalar population, an impossibility theorem for
third-order methods, or a change to either prize threshold. A stage with smaller
actual degree is outside these particular sufficient tests.

[DifferentialRowSpan.lean](../../../ArkLib/Research/ProximityGap/Frontier/DifferentialRowSpan.lean)
finishes the recovered stabilization lemma. In a `d`-dimensional vector space,
for any family of rows evolving under an additive connection satisfying
`c(a v)=a c(v)+delta(a) v`, derivative levels `0,...,d-1` span every later level.
The finite and infinite systems have exactly the same linear annihilators.
The proof includes the scalar Leibniz term; it does not treat the connection as
a linear map over the coefficient field.

The remaining terminal work must connect the actual chart rows to this
connection and establish the appropriate rank or persistence alternative at
selected witnesses. Stabilization does not assert that those rows span the
whole ambient space. Proper terminal cuts, the companion-section construction,
and boundary/exceptional-set counts for the sharper written derivative-product
argument are still missing from the end-to-end formal proof. The regular-chart
example `M=x+u3`, whose positive terminal normals vanish identically, remains a
warning against inferring properness from a nonzero separant alone.

The two benchmark prime orders are below $C$. Their threshold intervals
are unchanged.

## Reproduction

From the repository root, with imports built, run these checks sequentially.
The production module took 128 seconds and peaked at 23145892 KiB
(about 22.1 GiB) in the final replay:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdGradedRank.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/TriangularGrade.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdTriangularRank.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdGradedCertificate.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdGradedSlots.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdGradedProduction.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdMcaStageBarrier.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DifferentialRowSpan.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ThirdGradedProduction
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdOrderLineProjection.lean
python3 -B scripts/probes/probe_third_graded_bridge.py
```

Missing imports can be built using the locked wrapper, targeting
`ArkLib.Research.ProximityGap.Frontier.ThirdGradedSlots`. Each new Lean module
prints its main theorem axioms; only `propext`, `Classical.choice`, and
`Quot.sound` occur. The probe independently expands 270 homogeneous local
matrices and computes their ranks over the rationals, then checks production
counts, source enumeration, the failed height, the four budget obstructions
and the 77-bit recovery estimate.
No floating-point arithmetic or small-field extrapolation is used.
