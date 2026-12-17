# Contact-adapted exclusions for the high-degree weight-eleven residual

This part of [the half-rate list proof](combined-722298.md)
excludes the eight high-degree weight-eleven cases by a single
comparison per grade and last degree.

## Scope and statement

Use `n=2^30`, `D=2^29-1`, a prime field `p >= P_BLS`, an arbitrary
injective grid, and any positive finite width after transcendental packing.
The equation `H` is the primitive irreducible factor supplied by
[residual synthesis](residual-synthesis.md), with the inherited regular
trajectories, independent Taylor tail differentials and characteristic
hypotheses. These qualifications are needed for the proper-section
population estimate; the statement is not about an arbitrary differential
equation merely having a nonzero last partial.

The factor has derivative weight 11, last degree `q=1` or `2`, and
actual total jet degree `d`. Residual synthesis supplies at least R
distinct regular trajectories, where

    R = 146759943553630590310599705471681762236.

Both last-degree cases are excluded for each actual degree **25 through
28 at A=722,298,000**. These are eight triples of the original 68-case
sieve. Their fixed-support endpoints and conservative section charges are:

| d | Least certified marking | Largest proper-section charge |
|---:|---:|---:|
| 25 | 722,297,983 | 1556767092019282089647514667045355520 |
| 26 | 722,282,662 | 1630667688816609175110538803047301120 |
| 27 | 722,217,895 | 341901533715752104504462945629241344 |
| 28 | 722,196,638 | 355326108126224397077297544994750464 |

The limiting case has degree 25 and `(q,nu)=(2,32)`. Its normalized
marking margin is 17 at 722,298,000. Here
`nu=max_H(t+x)`, with total jet degree t and positive-slot degree x.

These comparisons remove actual total degrees. They need no partition of
a selected coefficient, no restriction on the `3t+2x` grade, and no case
split on the discounted height excess. Each fixed factor requires only
one proper section.

## Exact comparison

The [signed quotient argument](tilted-sixteenth.md#signed-quotient) applies
to the support

    M: t<=V, weight<=W, last exponent<=c, t+x<=h.

The actual additive degrees of `H` give the multiplier support

    M': t<=V-d, weight<=W-11, last exponent<=c-q, t+x<=h-nu.

The range `d<=nu<=d+11` follows from an actual degree-d monomial and
`x<=weight<=11`. Let `(Z,T,U)` and `(Y,T',U')` count monomials and sum total
degrees and weights in the two supports. Set `z=Z-Y`, `delta=dD-11`,
`gamma=A-D+4`, and `Delta(H)=delta+e`, where `e>=0`.

Primitivity gives `0<=g_a<=d+11` for the free-chart order at each site.
On every chosen A-hit set the evaluated separant gives

    sum g_a <= delta+gamma+e.

Choose nonnegative integer `rho`, positive integer `b`, and site orders
`m_a=b-rho*g_a`. The verifier requires `b>(rho+1)(d+11)`, so the source
and multiplier orders are positive. Their total on every hit set is at
least `Ab-rho*(delta+gamma+e)`. The signed quotient condition follows from

    F_A + e*(Y-rho*z) > 0,

where

    F_A = (Ab-rho*(delta+gamma))*z-D*(T-T')+U-U'+delta*Y
          -n*max_{0<=g<=d+11}
             [R_M(b-rho*g)-R_M'(b-(rho+1)*g)].

The [triangular formula](triangular-contact.md) gives these ranks exactly,
not just upper bounds; equality matters for the subtracted rank.
At fixed total degree the extra support cut is `x<=h-t`, so it is one of
the theorem's permitted positive-slot caps. The calculation checks every
integer contact, `0<rho*z<Y`, and `F_A>0`. This covers all nonnegative
excesses at once. It uses polynomial supports and enlarged free-chart
images, with no assumption about heights of a rational row basis.

## Fixed schedules

Support entries in the following display are `(W,V,c,h,b,rho)`.
Let `Z,Y,z` always refer to the support for the actual `(d,q,nu)`.

For degree 25 use b=907500 and the following table. The last column is
f in the rule `rho=floor(fY/(10000z))`.

| nu | W | V | c | h | f |
|---|---:|---:|---:|---:|---:|
| 25,26 | 587460 | 980545 | 123635 | 1325000 | 9800 |
| 27–29 | 587460 | 980545 | 123635 | 1275000 | 9800 |
| 30,31 | 577460 | 980545 | 118635 | 1267500 | 9900 |
| 32, q=1 | 577460 | 980545 | 118635 | 1250000 | 9950 |
| 33–36 | 587460 | 980545 | 123635 | 1225000 | 9999 |

The remaining case `(q,nu)=(2,32)` uses `(W,V,c)=(577460,980545,118635)`,
`h=1257000`, `b=907750`, and `rho=floor(99375Y/(100000z))`.


* Degree 26: start with `(W,V,c)=(118992,191109,24477)`, `b=180000`;
  use `h=255000` for `nu<=33`, and `h=245000` otherwise. Only for
  `(q,nu)=(2,34)` multiply `W,V,c,h,b` by five. Set
  `rho=floor(9775Y/(10000z))` after any scaling.
* Degree 27: `(W,V,c)=(120492,188109,24727)`; `h=255000` for
  `nu<=31` and `245000` otherwise; `b=178000` for `32<=nu<=34`
  and `180000` otherwise. Set `rho=floor(99Y/(100z))`.
* Degree 28: `(W,V,c)=(120492,188109,24727)`, `b=176750`,
  `rho=1750`; use `h=255000` for `nu<=32`, and `245000` otherwise.

Rounding is part of the certificate and is replayed with integer division.
No monotonicity in `q`, `nu`, or contact order is assumed.

For a fixed support, `F_A` has positive slope `(b-rho)z` in A.
Thus its least admissible integer marking is exactly

    A-floor(F_A/((b-rho)z)) + [F_A is divisible by (b-rho)z].

The program checks positivity at the maximum of all row endpoints and
failure of at least one row at its predecessor. This predecessor failure
is a limitation of the displayed supports, not a counterexample to list
safety.

## Population and scope of the arithmetic

The [regular proper-section bound](primary-w-half.md#regular-proper-sections)
charges one section with caps `(V,W)` at most

    ceil((8/3)*(D+81)^3 * phi(d,11;V,W)),
    phi(d,w;V,W)=(w+1)^2/288 *
      (12*(w+1)*(d*W+V*w)+(36*d-25*(w+1))*w*W).

The enlarged degree-26 support costs
`1630667688816609175110538803047301120 < R`.
The degree-27 and degree-28 costs are respectively
`341901533715752104504462945629241344` and
`355326108126224397077297544994750464`. These are alternative cases for
one factor, so their costs are not summed. No coefficient-root or mean
exceptions are introduced.

The verifier also checks the source and multiplier caps,
`V<k-2600`, `bn+5<B_min`, `6A>=n`, `10(A-k)>=n`, and
`charge<R<B_min<p`. The remaining geometric and characteristic
hypotheses are inherited from residual synthesis. The proper-section
geometry and signed determinant lemma remain written inputs: this is
not an end-to-end Lean proof.

## Reproduction and independent controls

The verifier imports only the tracked `flag_count_722349.py` integer
cone engine. It reads no certificate data, uses no floating point, and
all checks remain active under `python -O`.

    python3 -O -B scripts/probes/fourth_order_lists/affine_degree_schedule.py --report /tmp/affine-degree-schedule.json

A single row can be checked with `--degree 26 --last-degree 2 --grade 34`.
The default is degrees 25 through 28, both last degrees and every actual
grade. Each row uses both generating-function specializations 101 and
100003. These integers are not finite-field production test primes.

There are two separate controls. Direct enumeration checks the triangular
formula's ranks and monomial moments on 72 small supports at both cone
specializations. Independently, the verifier expands the actual chart
substitution `Y0=T*Z0`, `Yi=Z(i-1)+T*Zi`, constructs its truncated matrix,
and performs exact modular elimination for 144 small cases over primes
2, 3, and 101. The latter does not call the triangular formula to compute
the matrix rank. These finite cases detect implementation mistakes; no
claim about the production field is extrapolated from them.
