# Weight twelve at 722 million hits from weight-specific contact bands

This note proves standalone population bounds for **all six triples**
`(q,w,d)` with `q=1,2`, `w=12`, and `d=22,23,24` at **722,000,000 hits**.
The ambient setting is that of [combined-722349](combined-722349.md):
length `2^30`, degree at most `2^29-1`, an injective grid in a prime field
of characteristic at least the BLS scalar prime, and joint hits after
transcendental packing at any positive finite width.

## A stronger local lemma

Let `H` have derivative weight twelve. Choose a shortest positive-slot
monomial of weight twelve with nonzero coefficient `B(X,Y0)`, and let
its length be `r`. For last degree one or two, `r>=4` because
`12<=3r+q`. In the forward translated chart, every nonzero term `T^u Z^j`
of `B` bounds the contact by

    g <= j+u+r-L_r(u).

The following loss bands replace the weight-independent bands in
[higher-weights](higher-weights.md). Extend each row by zero after its
last entry.

| r | L_r(0), L_r(1), ... |
|---:|---|
|4|4,3,2,1|
|5|5,3,2,1,1|
|6|6,4,2,2,1,1|
|7|7,4,3,2,1,1,1|
|8|8,5,3,2,2,1,1,1|
|9|9,5,3,2,2,1,1,1,1|
|10|10,6,4,3,2,2,1,1,1,1|
|11|11,7,4,3,2,2,2,1,1,1,1|
|12|12,8,4,3,2,2,2,2,1,1,1,1|

Eleven entries improve. In particular the length-six row changes from
`(6,3,2,1,1,1)` to `(6,4,2,2,1,1)`. This affects the previously difficult
retained pattern `r=6, pi=1^12 2^3` at degree 24.

The proof is the translated-coordinate row-span argument already used
in [higher-weights](higher-weights.md), specialized to weight twelve.
For completeness, write `wt(e)=e1+2e2+3e3+4e4`. Expand
`V^e=product_i(h0+...+hi)^ei`, setting `h0=1` within a fixed homogeneous
jet degree. The columns run through all 155 exponent tuples of weight
at most twelve, without any last-degree restriction. For given `u,L`
retain columns with `wt(e)>12-L`. A violation of the claimed contact
bound has zero rows at `h`-weight below `12-u`; shortestness also sets
the rows of weight twelve and length less than `r` to zero. It suffices
that these zero rows span every target row of weight twelve and length
`r`. The verifier proves exactly these inclusions over the integers.

There are 72 band checks and 225 target checks. Every elimination pivot,
row multiplier used as a unit, and removed gcd is nonzero of absolute
value less than `2^200`, which is below every claimed characteristic.
Thus the identities hold in the actual prime fields, rather than being
inferred by extrapolation from small fields. The same proof works for
any last degree; the condition `q<=2` is only used to start at `r=4`.

## Moment ranges at the actual degree

Write `Delta=dD-12+e`, `e>=0`, `gamma=A-D+4`, with
`A=722000000`, `D=2^29-1`. Factor the chosen coefficient into content
and primitive groups by multiplicity, as in [nine-ranges](nine-ranges.md).
Discard ordinate-degree-one groups for the moment calculation and write
`pi` for the retained partition. Its degree is `d0=r+sum(pi)<=d`.
Use the actual total degree, not the retained degree, for the multiplier:

    (degree, weight, last, grade) shift
      = (d,12,1,max(3d,3d0+2r)).

Each component is at most the actual shift of the equation. Use the source
`(m,W,v,c,h)=(320000,235968,429120,43904,1510720)` and the eight-interval
curvature argument of [nine-ranges](nine-ranges.md). The verifier
recomputes the source, all shifted masses, and all eight curvature counts
at both specializations 101 and 100003. It recovers

    J=48212266267941704879/8,
    K=12202524895087203112, ell=289547.

For each partition it verifies the complete local quadratic on `[0,1]`
and every individual height allowance. The deficit intercept is the old
weight-nine intercept minus three. Prices transferred from shorter
lengths are tested again on the actual new states; they are not accepted
merely because their source length worked.

If `S` is the uniform surplus and `L` the summed shifted mass, begin at
`U=max(0,gamma-floor(S/L)+10000)`. For each following range choose
`v=j/10^7` and verify both

    B-3-Q*n*v > U,
    S+(floor(n*ell*v)-A)*Z
      -n*(J*ell^2*v/2+K*ell/12) > (gamma-U_next)*L.

Here `B,Q` are the exact, rescaled moment prices. All ranges reach zero.
This uses the same marking per trajectory throughout the ranges.

| Actual degree | Moment patterns | Compressed states | Maximum sections |
|---:|---:|---:|---:|
|22|918|229,619|5|
|23|1,148|334,828|5|
|24|1,438|484,697|6|
|Total|3,504|1,049,144|6|

The least moment floor is 10,002. These counts include all lower retained
degrees, so no separate low-degree run is omitted. Only four retained
partitions fail this chosen moment calculation, all at actual and retained
degree 24:

    (r,pi)=(8,1^16), (9,1^15), (12,1^8 2^2), (12,2^3 3^2).

Their retained degree already equals the actual degree. No discarded
singleton group can be restored, which closes the full-pattern census.

## Four signed exceptions and a change of grade

Use the [signed quotient and groupwise budgets](signed-7225.md).
For each source let `Z,T,U,R` denote its monomial count, degree sum,
weight sum and triangular rank. Primes subtract the actual
`(d,w,q,grade)`. Put

    Y=Z', z=R'(m)-R'(m-1),
    F0=mA(Z-Y)-D(T-T')+U-U'+(dD-w)Y-n(R-R').

The strict condition is `MF0 > Y*(n*b+bill)` with `M=10^9`.
Every local contact inequality is checked explicitly with
`Mz/Y <= H_* <= M`; all rows here have `H_*=M`. The least nonnegative
integer intercept is reconstructed from the local Newton states.
Because every exception has full retained degree, there is no omitted
`(d-d0)D` term. Contacts satisfy `g<=d+w=36<m`.

The ordinary grade is `mu=max_H(3t+2x)`. The shortest coefficient gives
`mu>=72+2r` and weight twelve gives `mu<=96`.

| Pattern | Grade | Source `(m,W,v,c,h)` | Least signed floor |
|---|---|---|---:|
|`r=8, pi=1^16`|`mu=88..96`|`(100000,77826,139988,15514,487000)`|74,716,173|
|`r=9, pi=1^15`|`mu=90..94`|`(100000,78696,137768,15834,485330)`|576,748|
|same, extreme grade|`nu=36`, `nu=max(t+x)`|`(100000,78856,136588,14794,167671)`|3,683,144|
|`r=12, pi=1^8 2^2`|`mu=96`|`(100000,77826,139988,15514,487000)`|392,545,888|
|`r=12, pi=2^3 3^2`|`mu=96`|same|606,508,329|

The grade change is essential. Since `t<=24` and `x<=12`, a monomial
of grade `3t+2x=95` does not exist: `t=24` gives even grade, and
`t<=23` gives grade at most 93. Grade 96 forces `t=24,x=12`, so
`max_H(t+x)=36` exactly. Thus the exceptional length-nine pattern is
covered by the first grade on `90..94`, and by the new grade at 96.
There is no missing integer-grade case. In the latter source both the
source and multiplier use `t+x`; the multiplier subtracts exactly 36.
At fixed total degree this still imposes an upper bound on positive
length, preserving the triangular-rank formula and its convexity in order.

The first two patterns use only the individual discriminant, with prices
`33333333` and `35714285`. For `1^8 2^2`, pair prices in lexicographic
order are `(63569831,0,635698310)` and both full-fibre prices vanish.
For `2^3 3^2`, use the centred invariant of the multiplicity-two group.
The two price vectors, in the convention of [signed-7225](signed-7225.md),
are

    (0,224944085,728603379,0,0,364301689,1000000000),
    (180931080,0,953547465,1276275678,0,0,1000000000).

The verifier checks both nonzero and identically-zero alternatives of
that invariant. Across both last degrees there are 36 strict signed
comparisons. Every source/multiplier count and rank increment is checked
at both exact specializations. The verifier also independently enumerates
96 finite monomial supports and their triangular ranks for both grades.
These are implementation controls, not extrapolation to production.

## Population, degree, field and list scope

For any fixed equation its coefficient partition is fixed. Thus one
pays either its moment ranges or its signed section, not the sum over
partitions, grades, or price alternatives. Each signed source fits the
moment degree and weight caps. Using the conservative regular-graph
factor `Q3=8*(2^29+80)^3/3`, the inherited proper-section geometry gives

    population <= ceil(Q3*phi(d,12;s*429120,s*235968))+2d.

The `2d` term covers coefficient roots and group means. With the maximum
section counts above, the exact bounds are

| d | Population bound, for both q=1,2 |
|---:|---:|
|22|3554084410791628762787230046411817004|
|23|3722070456832301235702408231922783620|
|24|4668067803447568450341103700920500272|

Each is below the residual requirement
`146759943553630590310599705471681762236`, the BLS list budget, and every
claimed characteristic. Every summed section degree is below `k-2600`;
every required witness count `mn+5` is below the BLS budget. The checks
also include `6A>=n` and `10(A-k)>=n`. No subgroup property is used.

This is a written population proof for regular trajectories of one
primitive irreducible equation over the function field. It retains the
nonzero evaluated separant hypothesis, the proper-section geometry,
quotient construction and triangular-rank theorem from the cited proofs.
Packing preserves joint agreement and distinctness at every positive
finite width. This does **not** infer an MCA or nonjoint line-event bound.
The other residual weights and six initial exclusions at 722 million
hits are not certified by this file.

## Reproduction and status

Run this standard-library check from the repository root.

    python3 -O -B scripts/probes/fourth_order_lists/twelve_weight_specific.py --full --report /tmp/twelve-weight-specific-full.json

Omitting `--full` checks only the contact lemma. The verifier reuses
the explicit-error integer elimination and Newton arithmetic in
`graded_moments.py` and the cone engine `flag_count_722349.py`.
Price JSON files are numerical input, and every price used is verified
again on the actual local states. No floating solver is part of the
certificate. Every check remains active with Python assertions disabled.
