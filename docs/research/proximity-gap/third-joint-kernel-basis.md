# Independent third-contact kernels with a joint high-jet cap

[The product construction](third-joint-product-rank.md) extends the kernel
calculation to an arbitrary homogeneous band with a joint cap. The
[graded interpolation theorem](third-joint-grade-interpolation.md)
then counts the constraints of the actual received-curve matrix.

Lean proves that the third-order block `(t,L,W,H;c)=(16,10,18,5;16)`
has rank at most **156 over every field**, improving the previous
common-parent bound of 158. It also proves a twelve-dimensional kernel
for an infinite family of shifted bands. This is a local rank improvement. The production MCA and LIST
cutoffs remain unchanged.

The seven replacement polynomials below come from
[mca-third-flags.md](mca-third-flags.md). The new contribution is retaining
the joint-cap budget in the replacement recursion and combining independent
kernels from different parents. The [common-parent theorem](third-taylor-common-parent.md)
retains this cap but charges one residual map. Its best cubic/difference
choice on the principal block gives 158. Recursively applying those same
single-parent bounds also stops at 158.

## The capped basis bound

Use the actual substitution

$$
 (u,v,w,z)=(V-B+C-E,V,B,C),
$$

with output weights `(0,1,2,3)`. Let `S(t,L,W,H)` be the homogeneous
source monomials `u^s v^i w^j z^l` satisfying

$$
 s+i+j+l=t,\quad L\le I=i+2j+3l\le W,\quad j+l\le H.
$$

The rank is that of substitution followed by retaining output weight
strictly less than `c`. All parameters are nonnegative integers.
Empty bands and zero contact cutoffs are allowed.

Order source monomials by the lexicographic tuple `(I,j,l)`.
Each replacement has its indicated least monomial with coefficient `±1`.
The extra joint-cap cost is the largest `w,z` degree in the replacement
minus that of the initial monomial. Gain is the increase above the
initial monomial's output order `j+2l`.

| Initial | Replacement | Weight cost | Extra joint-cap cost | Gain |
|---|---|---:|---:|---:|
| `u` | `d=u-v` | 1 | 0 | 1 |
| `u` | `e=u-v+w` | 2 | 1 | 2 |
| `u` | `f=-u+v-w+z` | 3 | 1 | 3 |
| `uv` | `P=uv+uw-v²` | 1 | 1 | 2 |
| `uv` | `Q=uz-uv-vw+v²` | 2 | 1 | 3 |
| `uw` | `R=(v-u)(w+z)-w²` | 2 | 1 | 3 |
| `uv²` | `T=u²z+u²w-2uvw-uv²+v³` | 1 | 1 | 3 |

In particular `R` has **output order four**, since its initial `uw`
already has output order one. Its output is `BE-C²+CE`.
The replacement gain three must not be mistaken for its total order.
The image of `f` is exactly `E`.

Define `G(a,b,q)` recursively, where `a=(s,i,j,l)`, `b` is unused
weight and `q` is unused joint cap. Include zero among the candidates.
For each table row whose initial exponent `v` fits componentwise in `a`,
whose weight cost `b₀≤b` and extra cap cost `q₀≤q`, include

$$
 g_0+G(a-v,b-b_0,q-q_0).
$$

Take the maximum. Every step decreases total degree, so this is a finite,
explicit integer recurrence. Then the following **written, field-uniform
upper bound** holds:

$$
 \operatorname{rank}(t,L,W,H;c)
 \le \#\{(s,i,j,l)\in S(t,L,W,H):
 j+2l+G((s,i,j,l),W-I,H-j-l)<c\}.
$$

To prove it, choose a maximizing replacement path for each source monomial
and multiply its replacements by the unused monomial. Costs add, so every
term stays in the same homogeneous degree, above the original lower weight,
below `W`, and within the joint cap `H`. The product has the original least
monomial with coefficient `±1`. Distinct source monomials therefore give a
unit triangular basis over every field. Contact orders add under products;
thus every basis vector whose displayed order is at least `c` lies in the
kernel. Counting these independent vectors proves the bound. No assertion
that the recurrence always gives the exact rank is needed or made.

The spare-cap test is essential. At `(1,0,3,0;2)` the source consists only
of `u,v`. The truncated images `V-B,V` are independent over every field.
Using `f` without charging its extra cap would falsely lower the rank to one.

## Kernel-checked principal block and infinite family

[ThirdJointKernelRank.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointKernelRank.lean)
proves the rank lemma for independent kernel polynomials with coefficient
selectors, and an integral-table interface that transports the checked
selectors to every characteristic. Duplicate keys and zero entries are allowed.

[ThirdJointKernelBlock.lean](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointKernelBlock.lean)
constructs twelve products of the listed factors. Integer column operations
make the coefficients at twelve selected source monomials the identity.
Lean checks the expanded polynomial identities by ring normalization,
the finite coefficient and support tables by kernel reduction, and the
contact orders using polynomial identities and weighted-order ideals.
The integer certificate is not assumed as an external computation.

The source dimension is 168, giving `rank_le_156`. For every `h,k≥0`, put
`D=3k+h`. The theorem `shifted_rank_defect` proves

$$
 \operatorname{rank}(16+D,10+2k,18+D,5+k;16+D)+12
 \le |S(16+D,10+2k,18+D,5+k)|.
$$

Multiply the twelve kernel vectors by `T^k d^h`. Multiplication is
injective over a field, the output order rises by `D`, and the source
support obeys the displayed shifted caps. The formal proof uses the
existing common-parent rank inequality with the newly proved residual
rank 156, rather than an unrestricted residual-output count.

## Exact replay and scope

The [probe](../../../scripts/probes/probe_third_joint_kernels.py) independently
expands the integer products and builds the Taylor matrix by a multinomial
formula. It verifies every Lean table entry and coefficient selector,
2,245 small exact rank/support cases, the cap-boundary failure above, and
20 shifted support cases. Larger exact comparisons are:

| `(t,L,W,H;c)` | Columns | Best cubic/difference parent | New basis bound | Rational rank |
|---|---:|---:|---:|---:|
| `(16,10,18,5;16)` | 168 | 158 | 156 | 156 |
| `(10,6,12,3;10)` | 61 | 51 | 50 | 50 |
| `(9,6,11,3;9)` | 51 | 41 | 40 | 40 |
| `(18,12,20,6;18)` | 222 | 212 | 210 | 210 |
| `(20,12,22,6;20)` | 278 | 268 | 266 | 266 |
| `(22,14,24,7;22)` | 354 | 344 | 342 | 342 |

The principal matrix has rational rank 156 under forward and reversed
row/column orders, rank 156 over six checked primes including two and
three, and integer Smith form with 156 unit invariant factors. Those
lower-rank/equality computations are replayable evidence; the Lean
conclusion is an upper bound, not a formal exact-rank theorem. The other
finite rows are supported by the written basis proof and exact replay;
the two that match the shifted-family parameters also inherit the Lean bound.

Run these commands at the repository root.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointKernelRank.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ThirdJointKernelRank
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointKernelBlock.lean
python3 -B scripts/probes/probe_third_joint_kernels.py
```

If the existing import is missing, build only
`ArkLib.Research.ProximityGap.Frontier.ThirdTaylorParentBand` with the locked
wrapper. Every printed theorem axiom is among `propext`, `Classical.choice`,
`Quot.sound`.

The remaining production work is to transport the joint-cap source through
the translated local-constraint matrix, build a feasible full interpolation
profile, and pay its exceptional-scalar count. None of those steps follows
from a local rank deficit alone.
