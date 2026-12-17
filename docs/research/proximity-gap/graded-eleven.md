# Degree- and grade-specific variance cuts at weight eleven

The [degree-by-degree verifier](../../../scripts/probes/fourth_order_lists/graded_eleven.py)
checks both last degrees for weight eleven at actual degrees 22, 23 and
24 in the [combined half-rate list proof](combined-722298.md).

We use the [earlier geometric hypotheses](early-eleven.md) on arbitrary
injective grids of length `2^30`, degree bound `D=2^29-1`, prime at least
the BLS scalar prime, a single received centre and any positive finite
interleaving width via transcendental packing. The primitive fourth-order
equation is irreducible over the function field, and only trajectories with
nonzero evaluated last partial are counted. No joint/nonjoint MCA transfer
is asserted.

## Refinement

Let `d` be the equation's actual degree, `r` the shortest weight-eleven
positive monomial length, and `t=r+sum(pi)` the retained coefficient degree.
Instead of the three shared early-eleven variance cuts, use the actual shift
`(d,11,1,mu0)` with `mu0=max(3d,3t+2r)`. Any restored singleton groups increase
the available grade. Thus this shifted multiplier count is a valid upper
bound throughout the stratum. At a particular higher grade one may decrease
the multiplier count again; the source and its triangular contact rank do
not change.

Use the existing source `(320000,235968,429120,43904,1510720)` with exact
jet count `Z`, surplus `S`, curvature constants `J,K`, and scale `ell`.
For shifted mass `L`, set `U=max(1,gamma-floor(S/L)+1000)`. Choose `V0` by
rounding upward to a multiple of `10^-10` the rational value

```
(gamma*L-S+(A+1)*Z+n*K*ell/12+100*m*Z)
  / (n*(ell*Z-J*ell^2/2)).
```

The verifier checks `0<U<gamma`, `0<V0<1/144`, and strict positivity of both
interpolation margins, including the floor in `floor(n*ell*V0)`. It then
checks `B-2-Q*n*V0>U` for each moment certificate. This is the same
minimum-norm marking and two-interval proof as [early eleven](early-eleven.md), using finer
parameters. For an individual equation its coefficient pattern and grade
are fixed, so only one population charge applies.

If a moment row fails at its minimum grade, retry it at each actual grade.
For any remaining grade, restore every possible singleton group and replay
the signed comparison for both last degrees. The verifier checks every
local Newton state, the group-height budgets, the content-price bounds,
and the integer intercept explicitly. It independently compares the retained
partition set with stripping every ordinary partition.

When the direct two-interval inequality fails, the same variance argument
is iterated. Given an upper deficit endpoint `U`, choose `V` strictly below
`(B-2-U)/(nQ)`. The shifted source excludes all deficits at least
`max(0,gamma-floor(T(V)/L)+1000)`. Each iteration strictly lowers the endpoint;
the program stops after at most 64 sections and rejects noncontraction.
It checks every forcing and interpolation inequality explicitly. The
The charge uses at least four sections and increases if the
schedule requires more. This is the [variance argument](nine-ranges.md)
with actual-degree and grade shifts and smaller rational rounding steps.

## Finite rank increments

One new ingredient keeps the finite rank increment before the tangent
relaxation in [the signed quotient test](signed-7225.md). For the shifted multiplier support write
`R'(a)` for its exact enlarged triangular contact rank at order `a`, and

```
c(g)=R'(m)-R'(m-g),  0<=g<=d+11.
```

The signed quotient first gives a proper section when
`F0+eY > sum_a c(g_a)`. The previous test replaced `c(g)` by `z*g`, where
`z=R'(m)-R'(m-1)`. Keeping `c(g)` is valid on the same source and needs no
additional geometric assumption. Each triangular basis term contributes
`max(0,a-lambda)` to `R'(a)`. Hence `c` is nondecreasing and concave, and
`c(g+1)-c(g)<=z`. The content-run compression remains valid with `HY>=Mz`:
on a run where the Newton loss is constant, increasing content order by
one increases the debit by at most `Mz/Y` and pays at least `H`.
Use the original first content order of each loss run and compute instead

```
b=max(0, max_states(ceil(M*c(g)/Y)-H*h-sum_j price_j*charge_j)).
```

All height charges and global constant budgets are unchanged. The verifier
recomputes every integer rank, checks the concavity bound, reconstructs the
Newton states independently, and checks local domination for every state.

The [stored prices](../../../scripts/probes/fourth_order_lists/graded_eleven.json)
are candidates. Each accepted row passes a new exact domination check.
The selected records and the grade-by-grade costs can be exported by the
combined verifier. For a separate run at 722,298,000 the counts are

| Degree | Retained patterns | Moment at minimum grade | Moment states | Signed comparisons | Signed states | Sections used |
|---:|---:|---:|---:|---:|---:|---:|
|22|1148|1148|269466|0|0|2|
|23|1442|1440|390975|28|147994|2|
|24|1786|1774|559643|128|964040|3|

    python3 -B -m scripts.probes.fourth_order_lists.graded_eleven --hits 722298000
