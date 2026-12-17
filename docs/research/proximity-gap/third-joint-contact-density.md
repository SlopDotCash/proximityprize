# Joint third-contact products and tight-support density

The new Lean results certify the exact optimum among seven direct Taylor
replacement products and a multiplicative initial-term rank interface.
They also prove a sharp obstruction to optimizing two caps independently.
The production-scale computation optimizes two caps at four fixed profiles.
**There is no new MCA, list, or named-prime P2 floor.**

The numerical rank formula is already contained in
[taylor-intervals.md](taylor-intervals.md). It is not a new written rank theorem.
The new work formalizes the direct-product optimization, supplies a reusable
rank proof without inverse coefficient tables, and measures what these
products can and cannot contribute to production interpolation.

## Exact product optimum

Use the seven integral parents and the substitution
`(u,v,w,z)=(V-B+C-E,V,B,C)` from
[the joint kernel basis](third-joint-kernel-basis.md).
For an initial monomial `u^s v^i w^j z^l`, let `b` be the spare derivative
weight and `q` the spare joint degree in `w,z`. The greatest additional
output order attainable by those products is exactly

$$
 G=\min\left(3s,3b,b+i+j,
 \left\lfloor\frac{6b+3i}{4}\right\rfloor,
 s+2q,b+2q,b+q+\left\lfloor\frac i2\right\rfloor\right).
$$

[ThirdJointContactGain.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointContactGain.lean)
proves both inequalities for every nonnegative integer parameter tuple:
all products obey the bound, and a recursive product attains it. There is
no search-range premise. Its inductive `Attains` relation records the
seven resource moves, including unused resources. The polynomial
interpretation and all-block counting are written arguments; this module
alone does not assert a Taylor rank equality.

The parity term matters. At `(s,i,j,b,q)=(3,1,1,3,1)`, omitting it predicts
five while the exact product optimum is four.

[ThirdJointInitialRank.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointInitialRank.lean)
proves that strict initial coefficients equal to one multiply to a strict
initial coefficient equal to one under any additive, linearly ordered,
cancellative weight. Families with distinct initial weights are linearly
independent. If they belong to the source and have contact at least the
cutoff, `rank_of_initials` subtracts their full cardinality from the source
dimension, over every field. This removes the need to invert and expand
coefficient-selector matrices for each large product family. Source
containment, contact, and the initial-term hypotheses must still be proved
for an application; no production matrix is silently substituted here.

## The second cap really interacts

Also cap the last exponent by `L`; put `r=L-l` and `B=min(2q,q+r)`.
The simultaneous formula, specializing the existing interval theorem, is

$$
 G_2=\min\left(3s,2s+r,3b,2b+r,b+i+j,b+i+r,
 \left\lfloor\frac{6b+3i}{4}\right\rfloor,
 \left\lfloor\frac{4b+2i+r}{3}\right\rfloor,
 s+B,b+B,\left\lfloor\frac{2b+i+B}{2}\right\rfloor\right).
$$

Taking the minimum of the separately optimized joint-cap and last-cap
gains is invalid. At `(s,i,j,b,q,r)=(2,0,0,4,1,0)` each separate answer is
four, but the simultaneous optimum is three. This is also an actual
Taylor obstruction, not only a limitation of the seven-product search.

[ThirdJointCapBoundary.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointCapBoundary.lean)
classifies the full source

$$
 a u^2+buv+cv^2+duw+evw.
$$

In the genuine third-contact chart
`u=V-TB+T²C-T³E, v=V, w=TB`, fourth-order divisibility for every
specialization forces all five coefficients to vanish. Three explicit
specializations suffice. This holds over every commutative ring, with no
division by two or characteristic assumption. The allowed product
`(u-v)(u-v+w)` has exactly order three over every nontrivial ring.
The corresponding five-column truncated matrix has full rank five;
the separate-cap shortcut would incorrectly delete a column.

## Full local counts and maximal density in the stated search

For source exponents `(c,s,i,j,l)`, put

$$
 t=s+i+j+l,\quad I=i+2j+3l,\quad
 c+t\le H,\quad t\le V,\quad I\le W,\quad j+l\le K,\quad l\le L.
$$

Let `n=2³⁰`, `D=k-1`, and set `V=floor((mA-1)/D)` below.
The global coefficient power `a` satisfies the strict cutoff `a+Dt<mA`.
The source dimension and enlarged local rank are

$$
 S=\sum(H+1-t)(mA-Dt),\qquad
 R=\sum(H+1-t)(m-s-G_2)_+,
$$

where `b=W-I`, `q=K-j-l`, `r=L-l`, and sums range over allowed
quadruples. The local-rank equality is the written interval theorem;
for the finite global source it supplies an upper bound. Recentring the
zeroth jet by the received line preserves both caps. In the ordinary
MCA derivative coordinates one uses characteristic greater than three,
which includes every prime at least the BLS scalar prime.

The density is `S/(nR)`. The following maxima exhaust **all** cap pairs
`0≤K≤floor(W/2)`, `0≤L≤min(K,floor(W/3))` at the listed fixed
`m=48,W,H,A`. They do not optimize over all supports, multiplicities,
heights, or agreement thresholds. Ratios are compared by integer cross
multiplication. The agreement targets are the formal `ShiftedCubicMca`
profiles, not new claimed thresholds.

| Rate | A | W | H | V | Maximizing (K,L) | S | R |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 739064229 | 28 | 2000 | 66 | (12,8) | 1315162430411168444 | 1203033583 |
| 1/4 | 497041839 | 36 | 2000 | 88 | (16,9) | 2354734658225331330 | 2095865533 |
| 1/8 | 334308381 | 48 | 2500 | 119 | (21,12) | 5889147547392295006 | 5094579929 |
| 1/16 | 225561402 | 62 | 3000 | 161 | (26,14) | 13098655433937392688 | 11058382943 |

These exhaust 105, 169, 289, and 462 cap pairs respectively. Compared
with the best last-cap-only choice at the same profile, the relative
density gains in parts per million lie in `[80,81)`, `[69,70)`,
`[209,210)`, and `[747,748)`. Thus the extra cap is useful but its
increment is small at these profiles.

## Binding budgets and height

The probe removes each of the eleven displayed gain inequalities in turn
and records the resulting decrease in the computed rank. This is only a
sensitivity diagnostic: deleting a necessary inequality is not an allowed
rank improvement. Tied minima contribute zero. Every joint-coupling term
is individually active in all four density-maximizing profiles.

| Rate | Rank units controlled uniquely by `3s` | By `3b` | Sum for the three `B` terms |
|---|---:|---:|---:|
| 1/2 | 26502931 | 65668888 | 4206707 |
| 1/4 | 64824814 | 125724986 | 5062693 |
| 1/8 | 302904007 | 405315147 | 18726334 |
| 1/16 | 944770323 | 906953447 | 74072455 |

The complete eleven-entry vectors are emitted by the probe in formula
order. Input weight and available zeroth jets still dominate; neither
the last cap nor the joint cap can be dropped wholesale.

For `H≥V`, the surplus is affine in `H`. Holding `m,W,A` fixed, the next
table gives the **smallest height over the same complete cap search**
with `H≥V` and `S-nR>0`, together with one minimizing pair. The checker reruns that
height and its predecessor directly, rather than relying only on the
affine prediction.

| Rate | Minimum H | (K,L) | S−nR at H |
|---|---:|---:|---:|
| 1/2 | 229 | (12,8) | 164370202658 |
| 1/4 | 244 | (16,9) | 4848301386990 |
| 1/8 | 280 | (20,11) | 55497556367570 |
| 1/16 | 343 | (25,13) | 168882686474914 |

These are interpolation results. They leave the solution count unpaid.
For a concrete diagnostic, apply the old full-product regular charge
from [the third-order quotient proof, equation (5)](mca-third-quotient.md#6-exhaustive-degree-tests-and-reproducibility)
to the uncut envelope `(h,d,w)=(H,V,W)`. Its value is

$$
 \frac{HV}{24}\left(2T^4+8k(2W+1)T^3+12k^2W(W+1)T^2\right),
 \qquad T=k(W-2)+4.
$$

Even before exceptions, its ratio to `floor(P_BLS/2¹²⁸)` has integer
part 5267758, 1329556, 421636, and 124371 at the four minimum-height
profiles. This proves that particular certificate does not fit; it is
not a lower bound on actual labels or an impossibility theorem for
stronger geometry. Proper auxiliary cuts and a valid terminal component
charge remain essential. No such all-case charge was established here.

## Validation and current comparison

Run from the repository root:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointContactGain.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointInitialRank.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointCapBoundary.lean
python3 -B scripts/probes/probe_third_joint_density.py
```

Every Lean module prints its theorem axioms. The probe independently
checks 100000 single-joint and 117649 simultaneous-cap optimizations,
4228 homogeneous block bounds over the rationals and fields of orders
2, 3, and 65537, and 459 C++/Python count comparisons using the recursive
product optimization rather than the C++ formula. It verifies the actual
parent supports and contact costs. The full cap searches and predecessor
height checks use exact integers. The C++ helper uses bounded 128-bit
integers; the Python driver uses arbitrary-precision integers and exact
fractions, compiles only into `/tmp`, and requires assertions.

[Supported products](third-joint-product-rank.md) construct the polynomial
witnesses for a single joint cap. [The graded interpolation proof](third-joint-grade-interpolation.md)
transports them to the actual local matrix. The independent last-jet constraint
in the two-cap calculation still needs a support-preservation proof. A full
MCA result also needs the proper-cut and component charges above.
