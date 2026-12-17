# All six initial exclusions at 722,283,000 hits

This note restores exactly the original 68-case residual census at
**722,283,000 joint hits**. Together with
[the weight-twelve calculation](twelve-weight-specific.md), this
handles the initial exclusions and all six surviving weight-twelve
triples used in [the combined proof](combined-722298.md).

Use length `n=2^30`, degree bound `D=2^29-1`, any injective grid in a
prime field at least the BLS scalar prime, and any positive finite width
after packing. The [722-million residual theorem](residual-synthesis.md)
applies on a subset of the hits. An overflowing list would give one
primitive irreducible fourth-order equation with at least

    R=146759943553630590310599705471681762236

regular trajectories, all retaining their available hits. The nonzero
evaluated separant, proper-section geometry, quotient lemma and triangular
rank theorem remain hypotheses of the cited written arguments. No MCA or
nonjoint line-event conclusion is asserted.

## Relax the degree cuts, then repair the exact boundary

The [counting module](../../../scripts/probes/fourth_order_lists/graded_moments.py)
specifies the source supports as tuples `(m,W,v,c,h)`.

    P=(20000000,14860000,26910000,2760000,94120000),
    Q=(20000000,14818000,26910000,2760000,94160000),
    R0=(26000000,19214000,34983000,3595800,122605600),
    T=(20000000,14734000,26910000,2760000,94278000).

Every comparison uses slope `1/3`, grade shift `3d`, and the full scoped
cofactor maximum over residual triples with `w_actual>=w,d_actual>=d`.
With `gamma=722283000-D+4`, the strict margin is `ceil(S/M)-gamma`.

| w | First excluded d | Support | Margin |
|---:|---:|---|---:|
|8|40|P|2,820,455|
|9|37|P|768,523|
|10|35|Q|2,706,142|
|11|31|R0|117,388|
|12|28|T|1,959,973|
|13|23|T|1,189,665|

The largest scoped cofactor charge remains
`135716351763242027709850028243660800000<R`. Each comparison chooses
its own witness outside its own cofactor section; the six costs are
alternatives and are not summed. The polynomial quotient generators
retain the height cut before taking their function-field span, exactly
as in [combined-722349](combined-722349.md). No finite-height claim is
made about an arbitrary rational row basis.

These relaxed cuts leave 96 of the original 268 triples. The verifier
checks set equality: the 28 additional triples beyond the former 68 are

| w | d | q | Number |
|---:|---|---|---:|
|8|38,39|1|2|
|9|35,36|1|2|
|10|32,33,34|1,2|6|
|11|29,30|1,2|4|
|12|25,26,27|1,2|6|
|13|22|1,2|2|
|14|22|1,2,3|3|
|15|22|1,2,3|3|

The last eight use the weight-specific argument below at 722 million
of the hits. Their largest regular charge is
`2666647639240612557473779654173305559<R`.

## The low-degree upper weights

Repeat the weight-specific row-span lemma of
[twelve-weight-specific](twelve-weight-specific.md) at weights 13, 14,
and 15. The complete loss tables are stored in `BANDS` in the verifier;
they are rederived by integer elimination using all columns through the
actual weight and every shortest-length target. No last-degree restriction
is imposed in the elimination.

| Weight | Columns | Band tests | Target rows |
|---:|---:|---:|---:|
|13|194|85|286|
|14|241|99|367|
|15|295|114|452|

For example, at weight fifteen and positive length fifteen the band is
`(15,11,7,4,3,3,3,2,2,2,2,1,1,1,1)`, stronger than the old
weight-independent band. Every scalar used as a unit is checked nonzero
and smaller in absolute value than `2^200`, so the identities apply in
all claimed characteristics.

Use the same source, eight-range curvature constants, and successive
variance/deficit ranges as in the weight-twelve proof. Replace its shifts
by `(d,w,1,max(3d,3d0+2r))`, with the actual degree `d`, and its moment
constant `B-3` by `B-(w-9)`. Every local quadratic and individual height
allowance is checked on the actual weight-specific states. The complete
census includes lower retained degrees. The section counts are

| Weight | Degree | Last degrees | Maximum sections |
|---:|---:|:---|---:|
|13|22|1,2|3|
|14|22|1,2,3|2|
|15|22|1,2,3|2|

The [weight-specific module](../../../scripts/probes/fourth_order_lists/initial_weight_specific.py)
checks these rows without any signed exceptions.
The smaller marking is valid because the regular trajectories keep
their available hits.

## Fourteen affine-order boundary comparisons

For the first fourteen triples use the ungraded source
`(m,W,v,c)=(140000,120492,188109,24727)`. Let `Z` and `Y` be the
unshifted and `(d,w,q)`-shifted monomial counts, and choose

    rho=floor(98*Y/(100*(Z-Y))),
    j=nearest_integer((dD-w+(722000000-D+4))/722000000),
    b=m+j*rho.

The reference marking in `j` only specifies an integer source parameter.
All comparisons use the actual marking 722,283,000. With `delta=dD-w`,
the exact signed-affine surplus is

    (Ab-rho*(delta+gamma))*(Z-Y)-D*(P-P')+U-U'+delta*Y
      -n*max_{g=0,...,d+w}[R(b-rho*g)-R'(b-(rho+1)*g)].

The verifier checks every integer contact, `0<rho*(Z-Y)<Y`, and
`b>(rho+1)*(d+w)`, so all orders are positive and the coefficient of
discounted excess is positive. It checks the source/multiplier counts,
all ranks and the final records at both exact specializations 101 and
100003. Each regular charge uses the conservative universal `Q3` bound,
not an assumed sharper last-degree formula. No monotonicity in degree,
weight, last degree or contact is used.

## Weight twelve at degrees 25 through 27

Use the weight-specific bands from
[twelve-weight-specific](twelve-weight-specific.md). First use the
cofactor source

    (20000000,14769060,26902140,2766780,94102130)

to exclude the following large grades `mu=max_H(3t+2x)`:

| d | Excluded mu | Margin | Cofactor charge |
|---:|---:|---:|---:|
|25|mu>=95|211,012|50817840362484241325509877507015966720|
|26|mu>=93|53,200|52920664468411701144496046421871028907|
|27|mu>=88|314,152|55023488574339160963482215336726091094|

Consequently use only retained pairs with
`max(3d,3d0+2r)<=94` at degree 25, `<=92` at degree 26, and `<=87`
at degree 27.
Use the usual `(320000,235968,429120,43904,1510720)` source,
recomputing its surplus and all eight curvature counts at the current
marking. The shifts pay the actual degree `d`, weight twelve, last
exponent one, and grade `max(3d,3d0+2r)`.

| d | Moment patterns | Compressed states | Maximum sections | Least moment floor |
|---:|---:|---:|---:|---:|
|25|1,716|664,627|2|10,009|
|26|1,945|840,365|2|10,009|
|27|1,569|602,232|2|10,012|

All local quadratic inequalities, height prices and successive deficit
ranges are verified. There is exactly one signed exception: at degree
25, `r=9, pi=1^16`. Its coefficient already has full degree, so there
are no omitted singleton groups. Its grade is at least `3*25+2*9=93`,
and the primary cut leaves only grades 93 and 94.

Use source `(100000,78696,137768,15834,485330)`, individual discriminant
price `32207204`, zero full-fibre price and height price `10^9`. The
signed quotient comparison is the one in the weight-twelve proof with
actual degree 25 at each of grades 93 and 94. It checks all Newton states
and both last degrees. The floors at grade 93 are 1,876,294 and 1,833,370;
at grade 94 they are 348,651 and 305,719.

For each fixed equation, either the primary cofactor comparison or its
retained-pattern argument applies. Their charges are not added. Two
moment sections, or one signed section, cost at most

    d=25: 1623217019565458472613105841177886770,
    d=26: 1690411437981727461779177115382273418,
    d=27: 1757605856397996450945248389586660065,

including coefficient roots and group means. These are below the
respective cofactor charges in the table, which are below `R`.

## Scope, guards and replay

The six relaxed cuts plus the exact 28 boundary repairs exclude precisely
the original 200 initial-region triples, leaving the same 68 triples.
The inherited residual construction at 722 million hits applies here
with the same population requirement.
All relevant auxiliary degrees fit below `k-2600`, every witness count
fits below the BLS list budget, and all regular charges fit below both
`R` and the characteristic. The regular-graph inequalities `6A>=n` and
`10(A-k)>=n` hold. No subgroup property is used.

Run these standard-library checks from the repository root.

    python3 -O -B scripts/probes/fourth_order_lists/initial_degree_bridge.py --report /tmp/initial-degree-bridge.json
    python3 -O -B scripts/probes/fourth_order_lists/twelve_weight_specific.py --full --report /tmp/twelve-weight-specific.json

The bridge's `--part initial` and `--part boundary` are independent replay
parts. It also invokes the already verified 722-million upper-weight
boundary argument on the eight needed triples. All checks use explicit
exceptions and remain active under `-O`. Relevant source, multiplier and
rank counts use both exact specializations. These are integer cone
specializations, not finite-field test primes.
