# Integer head occupancy and adaptive site corrections

At length **2^30**, dimension **2^28** and tolerance **2^-128**, every
injective grid over the named second prime has first MCA failure at least
**536,030,001**, at every positive interleaving width. This raises the
previous written floor by **10,000 errors**. The largest bad-label bill is
**2,143,679,119**, below the literal budget by **3,804,529**.
On a smooth domain the written P2 bracket is now **[536,030,001, 553,648,128]**.

The proof uses a weighted integer-occupancy inequality and adaptive site
corrections in the unrestricted surface count. The new local inequalities
are kernel checked in [IntegerHeadOccupancy.lean](../../../ArkLib/Research/ProximityGap/Frontier/IntegerHeadOccupancy.lean).
The surface geometry and the full numerical assembly remain written mathematics,
using the [previous variance proof](mca-quarter-variance.md).

## Weighted integer occupancy

Let a finite universe have size $n$. Take $r$ cropped head cores, each
of size $C$, whose pairwise intersections have size at most $d$. If
$w_x$ is the number of these cores containing $x$, then

$$
 \sum_xw_x=rC,\qquad \sum_xw_x(w_x-1)\le r(r-1)d.                 \tag{1}
$$

Allow arbitrary real weights $0\le y_x\le1$. For integers $u<v$, the
following identity is a convex combination of two nonnegative adjacent-root
quadratics:

$$
\begin{aligned}
 &(w-v)(w-v-1)+(v-u)(2w-u-v-1)y\\
 &\quad=(1-y)(w-v)(w-v-1)+y(w-u)(w-u-1)\ge0.                  \tag{2}
\end{aligned}
$$

Integrality of $w$ is essential. With $w=1/2,u=0,v=2,y=1$, the
expression is $-1/4$. Write $s=\sum_xy_x$ and
$A=r(r-1)d-2vrC+v(v+1)n$. Summing (2) gives

$$
 (v-u)(u+v+1)s\le2(v-u)\sum_xw_xy_x+A.                         \tag{3}
$$

Consequently, if $f>0$, $u+v+1-2rf>0$, and

$$
 (v-u)(u+v+1-2rf)d\ge fA,                                    \tag{4}
$$

then $s>d/f$ implies $\sum_xw_xy_x\ge rfs$. This is
`occupancy_exclusion`; it is a universal theorem about actual finite weighted
sums, not a numerical hypothesis asserted as a theorem.

For a negative curve in the earlier surface argument, put
$y_x=E_xE/(FE)$. Unless two rich heads contain the curve, choose
$r=j-1$ heads not containing it. Their restriction bounds give
$\sum_xw_xy_x<rfs$, contradicting (4). Thus the same geometric conclusion
follows from this integer test without continuous Cauchy--Schwarz.

At $n=1073741824,d=268435455,C=537711823$, take $r=4,u=1,v=3$
and $f=179/500$. Condition (4) holds, whereas the continuous variance
condition in the preceding proof fails. Both comparisons are Lean checked as
`five_head_strict_gain`.

## A sharp moment boundary

For those same parameters, the exact boundary of (4) is

$$
 f_* = \frac{447392425}{1249335146}.
$$

Use occupancy values $1,2,3,4$ with respective masses

$$
 \frac15(2127301776,1620703662,1097287368,523416314),             \tag{5}
$$

and put $y=1$ on the first two masses and zero on the others. All masses
are positive. Their sum is $n$, their first moment is $4C$, their
second factorial moment is $12d$, their selected mass is $d/f_*$,
and their weighted sum is $4d$. Lean verifies all these equalities.
The unscaled masses form a fractional relaxation; they are not prescribed
integer site counts on the original production domain.
For any $f>f_*$, this distribution therefore satisfies
$s>d/f$ and $\sum wy<4fs$.

This can also be made into finite sets: multiply all four masses by 60 and
distribute each occupancy mass equally among the $\binom4w$ subsets
of four cores. The four per-subset multiplicities are
$6381905328,3241407324,3291862104,6280995768$. Every core then has size
$60C$, and every pair has intersection $60d$. Thus (5) is a sharp
obstruction to strengthening this moment-only implication at these ratios.
It is not an RS head configuration, an MCA counterexample, or a statement
about the production threshold's optimality.

## Corrections below the largest available value

Use the notation of the [negative-curve calculation](mca-nef-alternative.md#clipping-the-correction-at-high-degree)
and the covered-site convention of the variance proof. For an active factor
with plane degree $m$, value degree $b$, weight $W\ge bd$ and
received-site orders $i_x$, set

$$
 \lambda_x=\min\{f(b-1),(i_x-1)_+\}.
$$

If $f\le33/100$, the previous elementary inequality
$f(n-C+d)<d$ forces every rich head to contain a proposed negative curve.
For larger $f$, choose a certified upper value $f_{\rm top}$ from (4).
Every smaller positive value inherits its two-head containment conclusion:
negativity at the smaller correction gives both $s>d/f_{\rm top}$
and the strict weighted-head inequality needed at $f_{\rm top}$.

Suppose the actual primitive direction height is at least $h_-$, and
at least $L$ sites are uncovered. Once two heads contain the curve, it
has site mass at most $n-L$. The sufficient nef condition is exactly

$$
 (m-1)h_-\ge(b-1)(f(n-L)-d).                                  \tag{6}
$$

The earlier checker tried only $33/100$ and its largest available
correction. Here every positive correction below the certified upper value
is available. In particular **height lower bound zero does not require
omitting the correction**: any $f\le d/(n-L)$ satisfies (6).
The elementary forcing, covered-site comparison and zero-height case are
Lean checked. The normal-model geometry identifying the height and covered
sites is inherited from the written proof.

The new checker uses corrections in steps of $5/1000$, starting at
$240/1000$, plus $f_{\rm top}$. It partitions the integer plane
interval at

$$
 1+\left\lceil\frac{(b-1)(f(n-L)-d)}{h_-}\right\rceil
$$

when $h_->0$. At $h_-=0$, it uses
$\min(f_{\rm top},\lfloor1000d/(n-L)\rfloor/1000)$. Every interval
is checked against (6), including both endpoints and complete coverage.
We continue to use these corrections only for $b>96$.

## Pricing each factor

The clipped graph estimate and its moment input are unchanged. In particular
$\kappa=198/100$, $l=f(b-1)$, and $h'=b/2>l+1$ give

$$
 R(W)=\frac{(2W-bd)(b-1)+n(h')^2-(2h'-1)\kappa W}
                  {4(h'-l-1)},
$$

$$
 \sum\lambda_x\ge nl-R(W),\qquad
 \sum i_x\lambda_x\ge\kappa Wl-(l+1)R(W).
$$

Round $R$ upwards to a multiple of $1/1000$, and the two lower
bounds down to integers. The inherited graph coefficients are affine in
$W$; their upper bounds are checked at both ends of each weight interval.
An independent `Fraction` implementation re-derives the resulting coefficients.

For each possible actual slope degree separately, retain both the ordinary
graph price and the newly valid clipped price. Also retain the proper-resultant
price when it applies. After subtracting the common $2050m$ charge and
clearing the positive transverse denominator, these are affine functions
of the integer plane degree $m$. Their minimum bounds the fee. Its maximum
on a bounded integer interval is attained at an endpoint or at an integer
immediately beside a pairwise line intersection. This supplies an exact
finite comparison, independently checked by exhaustive integer evaluation
on 2,000 small envelopes. No slope-degree alternatives are combined by a
minimum: the checker still takes the worst of the two possible actual degrees.

## Production parameters and scope

Use the literal second named prime

$$
 p=2^{30}(2^{129}+13)+1
  =730750818665451459101842416358141509841924915201,
$$

length $n=2^{30}$, dimension $k=2^{28}$, and tolerance $2^{-128}$.
The tested safe error count is $e=536030000$, so $t=537711824$ and
$d=k-1$. Primary and companion orders remain 204 and 318, with drops
one and two. Set $K=68358$; the unconditioned companion has plane cap
68358 and value cap 636. The two slope boards have parameters
$(7,2,14,205)$ and $(9,3,18,75)$, with positive surpluses
762357279 and 219925675. The quotient orders, weight subdivision, miss
thresholds, rank determinants and allocation recurrence are unchanged.
The two core sizes are $C=t-1$ and $C=t-1-\lfloor e/K\rfloor$.

The direction-height bands are refined at
$0,100000,200000,300000,400000,500000,650000,800000,825000,1000000,d$
for at most 27 heads, and at $0,650000,d$ otherwise. All possible heights
are covered; inclusive endpoints may be charged in both adjacent intervals.
The final interval runs to the actual available upper bound, including $d$.

The complete replay gives these totals. Each branch checks 83,931 quotient
intervals, of which 7,993 survive.

| Branch | Feasible head counts | Site bands | Height cases | Rank comparisons | Transverse comparisons | Largest bill |
|---|---:|---:|---:|---:|---:|---:|
| Full cores | 317 | 1,215 | 6,070 | 544,200 | 56,329,869 | 2,143,679,119 |
| Ordinary cores | 323 | 1,221 | 6,079 | 691,556 | 56,425,569 | 2,134,179,933 |

The overall maximum occurs at eleven full heads,
$82361809\le o\le82728474$ and
$1000000\le h_0\le1099999$. Its primary caps are $(91754,397)$
and companion caps $(56819,614)$. The total remaining factor value degree
used by the allocation is 397. Thus every receiver has at most 2,143,679,119
bad scalars. Since $\lfloor p/2^{128}\rfloor=2n$, the inherited width
reduction and monotonicity prove the stated unrestricted written floor.

The gain uses a new price, not just unused room at the previous parameters.
On the full-core nine-head row with
$102546900\le o\le104346899$ and
$400000\le h_0\le499999$, restoring the old correction strategy gives
2,148,469,434, exceeding budget. The new strategy gives 2,131,386,571 with
all other parameters fixed. At the overall worst row, replacing the integer
occupancy level by the continuous thousandth-grid level gives 2,144,324,500;
the integer estimate saves a further 645,381 labels there. Using only the
old percent-grid upper level gives 2,145,951,554 on that row.

A failure of a numerical parameter choice is not an MCA failure witness. In particular a test at 536040000 errors with adjusted
$K=70020$ and second slope plane 76 fails its full-core nine-head row,
with bill 2151226467. This only limits those choices.

This work makes no low-degree exterior-kernel or low-zero multiplier
assumption. The earlier [exterior correspondence](exterior-direction-correspondence.md)
still needs a theorem extracting a controlled direction from arbitrary
witnesses. That predecessor problem is not closed here. The new integer
inequality improves a different unrestricted surface calculation.
The named-P2 statement is separate from the BLS-to-256-bit regime, from
other rates and from LIST thresholds. The [end-to-end Lean P2 quarter proof](received-line-shared-quarter.md)
gives the interval **[531,840,293, 553,648,129]** on a smooth domain.

## Reproduction and formal boundary

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/IntegerHeadOccupancy.lean
python3 -B scripts/probes/probe_integer_head_occupancy.py --local-only
python3 -B scripts/probes/probe_integer_head_occupancy.py
python3 -B scripts/probes/probe_integer_head_occupancy.py --boundary-only
```

The local verifier checks 4,212 weighted identities, 1,272 production head
certificates, the sharp symmetric finite-set realization, 2,000 exhaustive
envelopes, 500 independent rational graph charges, 1,000 complete plane
partitions, and the old/new nine-head price control. The boundary mode
replays the failed parameter row. The calculations use exact integers and
rationals throughout.

The full verifier extends the existing variance verifier by changing its
numerical hooks in memory. All imported files remain unchanged. It preserves the
inherited strict interpolation, characteristic, quotient, allocation and
population checks. Its graph cache is cleared between head counts and its
address space is limited to 4 GiB. Optimized Python is deliberately rejected
because the inherited verifier uses assertions.

The Lean module has ten axiom reports, all contained in `propext`,
`Classical.choice`, `Quot.sound`. It proves the weighted inequalities,
exclusion theorem, elementary forcing, nef arithmetic, noninteger failure,
and the exact strict-gain and sharpness comparisons. It does not formalize
the surface construction, its intersections, the full finite allocation,
or an operational MCA threshold. Those dependencies must remain explicit
when using the written production conclusion.
