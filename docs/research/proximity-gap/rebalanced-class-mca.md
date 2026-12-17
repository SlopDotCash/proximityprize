# Rebalanced top-jet classes at quarter and sixteenth rate

The new end-to-end Lean bounds are **576,700,576 safe errors at rate 1/4**
and **848,180,800 at rate 1/16**, at length `2^30` and tolerance `2^-128`.
They improve `ShiftedCubicMca.safe` by **591** and **378**, respectively.
They hold on every injective prime-field grid with `p >= P_BLS` and at every
positive interleaving width. The interpolation widths are 25 and 39.

[RebalancedClassMca.lean](../../../ArkLib/Research/ProximityGap/Frontier/RebalancedClassMca.lean)
proves interpolation, exceptional-scalar payment, recovery, safety, arbitrary
positive width, and the operational `RankReview.mcaAnswer` brackets. On supplied
smooth grids with `P_BLS <= p < 2^256`, the first failure lies in
`[576700577,792723457]` and `[848180801,1000341505]`, respectively.
No rank, interpolation, or recovery assumption remains.

The [operational comparison](full-prize-review.md) includes the stronger
written estimates. For the half-rate analogue see the [degree-dependent
support argument](grade-dependent-half-mca.md).

## What changes

Keep the positive-pair shapes and all Taylor rank witnesses from
[ShapedCubicMca](../../../ArkLib/Research/ProximityGap/Frontier/ShapedCubicMca.lean).
For a source monomial `X^x Y0^(t-a-b) Y1^a Y2^b`, the total-degree cap `C(b)`
is redistributed across second-jet classes. The location-degree constraint is

```
x < m*A + a + 2*b - (k-1)*t,
```

and the scalar coefficient degree is at most `H-t`. The new caps are
nonincreasing in `b`, as required by `ClassCapMixedChain.Stays`.
The recovery chain pays total degree `C(z)-z` and scalar height `H-z`
after `z` second-jet differentiations.

| Quantity | Rate 1/4 | Rate 1/16 |
|---|---:|---:|
| Agreement A | 497041248 | 225561024 |
| Multiplicity m | 41 | 39 |
| Derivative width W | 25 | 39 |
| Highest second-jet exponent | 11 | 14 |
| Maximum total degree | 75 | 129 |
| Scalar height H | 1474 | 2305 |
| Incidence cut L | 281346203 | 77288845 |
| Summed local rank | 92004 | 132034 |
| Ungraded source dimension | 99425915208454 | 143452514467041 |
| Scalar source variables | 143404970654752499 | 322949792113188783 |
| Scalar surplus | 518446835 | 1999724463 |

The quarter caps are `[75,75,75,75,75,75,75,75,74,74,74,74]`.
Only class 8 changes from the preceding profile. The sixteenth caps are
`[129,129,129,129,129,129,129,129,128,128,127,127,126,125,125]`.
Relative to the preceding profile, classes 7, 11, and 12 gain a degree,
and class 10 loses one. The scalar height decreases by seven there;
at quarter rate it increases by six.

The two exact exceptional-scalar charges are

```
154093908547680011212009227116124079780
154094820492063733251533002523608141195
```

Both are at most
`floor(P_BLS / 2^128) = 154095187621958656428822154526901524485`.
The kernel evaluates 32 small row sums per profile and combines their
equalities symbolically. This avoids eagerly normalizing one large closed
inequality. The chain argument uses the existing uniform rank and primitive
interpolation theorems; modular ranks are not proof premises.

## Independent replay and boundaries

The [replay](../../../scripts/probes/probe_rebalanced_class_mca.py) imports no
optimizer. It sums the source count over individual first-jet exponents,
compares the closed formula, checks the actual Lean parameters and all 64
arithmetic chunks, and recomputes the rational incidence prices. It replays
all 15,156 displacement blocks and 158 integer parent witnesses inherited
from the checked supports. With `--all-ranks`, it also eliminates every
nonempty production block over `F_(2^61-1)`.

Direct polynomial expansion supplies 432 translated class-cap matrices at
zero and nonzero centers over characteristics 2, 3, 5, and 101. A deliberately
nonmonotone cap `[1,2]` admits `Y2^2` but fails the recovery support invariant
already at class zero. Monotonicity cannot be omitted from this adapter.

At one additional error, with each final profile fixed, the scalar-variable
deficits at the displayed heights are 150,785,505 and 1,214,073,228.
Increasing the respective height by one exceeds the scalar budget by

```
101407067438461803766237301097534048
64765395329009175921468956154060994
```

Restoring the former class caps at the new agreement also fails the payment
test at its minimum feasible height. These checks delimit the displayed
profiles; they are not impossibility results for other profiles or methods.

The following commands reproduce the checks.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/RebalancedClassMca.lean
python3 scripts/probes/probe_rebalanced_class_mca.py --all-ranks
python3 scripts/forbidden_tokens.py ArkLib/Research/ProximityGap/Frontier/RebalancedClassMca.lean
```

All seven printed theorem axiom sets are contained in
`{propext, Classical.choice, Quot.sound}`. The completed single-worker Lean
check took 75 seconds under a 26 GB virtual-memory cap. Only the current
`ShiftedCubicMca` import is required; a missing import should be built with
`./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ShiftedCubicMca`.

## Search scope and remaining directions

An exact integer Lagrangian dynamic program selected monotone class caps.
Other profiles could still improve the result. Extending the
scalar-height window by 180 in both directions retained these candidates.
The earlier single-cut search was extended to every total grade, including
below the multiplicity, with no improvement in the three lower-rate rows.
Nearby multiplicities and widths, reoptimized class caps, and substantially
rescaled profiles also gave no better candidate in the tested families.

A proposed refinement lets the active positive-pair support shrink with the
scalar coefficient layer. This would need a coefficient-map rank theorem,
beyond the existing fraction-field row selection. Exact tests of single
suffix height reductions, even charging the smaller prefix-support ranks,
did not improve the four preceding profiles. No such rank theorem or
operational improvement is claimed here.
