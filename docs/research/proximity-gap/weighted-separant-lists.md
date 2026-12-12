# A lower cost for singular solutions and weighted regular jets

At $n=2^{30}$, the following error counts are safe for the list budget
$\lfloor p/2^{128}\rfloor$ over every prime field in the indicated range.
They apply to **every injective evaluation domain and every positive width**.

| Rate | $p\ge P_{\rm BLS}$ | $p\ge2^{255}$ |
|---|---:|---:|
| 1/2 | 346,738,575 | 346,761,992 |
| 1/4 | 593,375,117 | 593,403,100 |
| 1/8 | 755,857,679 | 755,879,726 |
| 1/16 | 861,923,520 | 861,939,584 |

These are written bounds with [exact arithmetic checks](../../../scripts/probes/fourth_order_lists/weighted_separant.py).
The lower endpoint for the first failing count is one larger in each case.

## Two ways to reduce the price of the equation

In the [separant chain](fourth-order-list-bounds.md), the equation at
a later order-three stage is a derivative of the first equation. A solution
there still satisfies the first equation. On an irreducible factor these
two equations have no common hypersurface. Charging the intersection costs
only **two** high-degree cuts instead of three. The leading cost is then
that of a single regular stage.

For that stage, substituting a generic power map into the four initial
coordinates increases the degree of each cut, but also gives many copies
of every solution. It pays to use a larger power on variables with higher
derivative order. An affine progression of weights makes the total cost
of taking a Taylor coefficient depend on its index, independently of
how the index is split among factors. These arguments use the
[existing Taylor chart](../../../ArkLib/Data/Polynomial/Differential/TaylorChart.lean)
and the [incidence count](../../../ArkLib/Data/Polynomial/Differential/TaylorChartIncidence.lean).

## Statement

Take $4\le k\le A\le n$, in characteristic zero or characteristic
greater than $k,v$ and the four positive integers $w_i=u+ib$,
$i=0,1,2,3$, with $b\ge0$. Suppose a nonzero polynomial
$Q(X,Y_0,Y_1,Y_2,Y_3)$ vanishes identically after substituting each
listed polynomial and its first three Hasse derivatives. The listed
polynomials have degree below $k$ and at least $A$ agreements with one
received word on $n$ distinct sites. Assume the jet monomials in $Q$
have total degree at most $v\ge1$ and derivative weight at most $W$,
where the derivative weight of $Y_i$ is $i$. Put
$$
 J=uv+bW,\quad M=\prod_{i=0}^3 w_i,\quad
 D=w_3+kb+2k(J-w_3),\quad D_0=1+2k(v-1),\quad
 P_s=\prod_{i=1}^s\frac{n-k+i}{A-k+i}.
$$
Assume $J\ge w_3$. The number of distinct listed polynomials is at most
$$
 P_3\left(\frac{J D^3+vJ^2D^2}{M}
                   +v(v+1)D_0^2\right).                         \tag{1}
$$

## The incidence estimate

Work over an algebraically closed extension. Suppose a variety of
dimension at most $s$ and sum of component degrees at most $\Delta$
has an open subset mapping with finite fibres to the space of polynomials
of degree below $k$. Assume each agreement with a specified symbol is cut
out there by an equation of degree at most $D\ge1$. The number of points
of any finite family with $A$ agreements on that open subset is at most
$\Delta D^s P_s$.

Indeed, on any irreducible component of dimension $j>0$ meeting the open
set, let $b_0$ cuts vanish identically. Then $b_0\le k-j$. The image
has dimension $j$ by finiteness of the fibres, while the specified
evaluations are independent up to $k$ by interpolation. For each of the
other $n-b_0$ equations, the sum of degrees of the sections is at most
the degree of the component times $D$, by affine Bézout. The sections
have dimension at most $j-1$. Induction from the zero-dimensional degree
bound counts every requested point at least $A-b_0$ times. The factor
lost satisfies
$$
        \frac{n-b_0}{A-b_0}\le \frac{n-k+j}{A-k+j}.
$$
Summing over the components proves the assertion. The same argument
applies at every section since restrictions still have finite fibres.

## The weighted Taylor recurrence

For a differential equation $H$ of order three with weighted jet degree
at most $J$, take a transcendental centre $\xi$ over the original field.
Write $c_i$ for Taylor coefficients at $\xi$ and $S$ for
$H_{Y_3}(\xi,c_0,c_1,c_2,c_3)$. Restrict to $S\ne0$ and put
$\delta=J-w_3$. The Hasse jets in the series variable $T$ have
coefficients $\binom{i+l}i c_{i+l}$ at $T^l$, for $0\le i\le3$.
At step $h\ge1$ the unknown $c_{3+h}$ occurs linearly with coefficient
$\binom{3+h}3 S$, nonzero for $3+h<k$.

For $1\le h<k-3$ we claim
$$
 c_{3+h}=\frac{N_h}{S^{2h-1}},\qquad
 \deg_w N_h\le w_3+hb+(2h-1)\delta.
$$
Consider any other term in the coefficient at $T^h$. A factor taken
at offset $l$ from jet $i$ has numerator weight at most
$w_i+lb$ plus $\delta$ times the exponent of its denominator, by
induction and $w_{i+l}=w_i+lb$ at initial indices. The coefficient
depending on $X$ can consume offset without using any jet weight.
The positive excesses $a=i+l-3$ sum to at most $h$ and each is less
than $h$. Thus the denominator exponent $\sum(2a-1)$ over these
positive excesses is at most $2h-2$. This includes the empty sum,
and a singleton costs at most $2(h-1)-1$. After clearing every such
term to this exponent its weight is at most
$J+hb+(2h-2)\delta=w_3+hb+(2h-1)\delta$. Dividing by the linear
coefficient proves the claim.

Clear the entire length-$k$ series to denominator $S^{2k}$. The
equation for agreement at any given site has weighted degree at most
$D$. The resulting rational map from initial jets to polynomials retains
the initial four coefficients and recovers every regular polynomial
solution by induction. Arbitrary jets on the chart need only map to
polynomials of degree below $k$. It is harmless that some do not solve
the original equation.

## Keeping the original equation on singular branches

Factor $Q$ over the original rational function field in $X$ and clear
denominators of each distinct irreducible factor separately. A polynomial
solution satisfies at least one factor identically. Write $G$ for a
factor involving $Y_3$, $v_G$ for its jet degree and $J_G$ for its
weighted jet degree. The sums of the $v_G$ and $J_G$ are at most
$v$ and $J$ by multiplicativity of leading forms. Factors of smaller
order will be handled together below.

Take the centre $\xi$ as above and then an algebraic closure. For a finite
list choose constants $\lambda_i$ outside its finite sets of initial
coordinate values. Pull initial equations and agreement cuts back by
$$
                       c_i=\lambda_i+z_i^{w_i}.
$$
This is a finite surjective map. Each listed initial jet has exactly
$M$ preimages because no chosen coordinate difference is zero and
the powers are separable. A polynomial of weighted degree $j$ pulls
back to one of ordinary degree at most $j$. The chart composed with
this substitution has finite fibres.

* If the separant of $G$ is nonzero on the solution, the initial jet
  lies on the hypersurface $G(\xi,c)=0$, with preimage of degree at most
  $J_G$. The incidence estimate gives $J_G D^3P_3/M$ solutions.
* Otherwise suppose the first nonzero derivative of $G$ in $Y_3$ on
  that solution has order $h+1\ge2$. The solution is regular for
  $H=\partial_{Y_3}^hG$ and lies on both initial equations $G=H=0$.
  Since $G$ is irreducible over the rational function field and $H$
  is nonzero of strictly smaller jet degree, this intersection has
  dimension at most two there. Evaluation at the transcendental
  $\xi$ is a field isomorphism onto its image. Extending that field
  to its algebraic closure preserves dimension, and the finite power
  map preserves the dimension of the inverse image. Thus the two
  pulled-back equations share no hypersurface. Their intersection
  has sum of degrees at most $J_G^2$ by Bézout. The weighted chart for
  $H$ gives at most $J_G^2D^2P_2/M$ solutions for this $h$. There are
  at most $v_G$ possible indices. Sum using
  $\sum_G v_G J_G^2\le vJ^2$.
* If every derivative vanishes identically, so does the leading
  coefficient of $G$ in $Y_3$, since the factorial of its last
  exponent is nonzero. A nonzero specialization at $\xi$ is equivalent
  to a nonzero polynomial in $X$ for these solutions. This justifies
  using the same case split before and after evaluation.

Multiply the leading coefficients in the last case and the factors of
order at most two into one nonzero lower-order equation. The total jet
degree is at most $v$. A constant in the jets has no solutions.
Otherwise apply the [ordinary separant chain bound](../../../ArkLib/Data/CodingTheory/ReedSolomon/ListDecodability/DirectJetList.lean)
of order at most two. Its strictly decreasing positive stage degrees
are at most $v$. Each costs at most $vD_0^2P_2$, so even allowing
$v+1$ stages gives the last term in (1), since $P_2\le P_3$.
This completes the count.

## Numerical application

Use the unmodified [order-three interpolation blocks](third-order-list-bounds.md)
with jet degree truncated at $v$, $u=10$, and no further cap on $Y_3$.
For each profile $k=n/\mathrm{den}$, the source count is
$\sum_{t=0}^v C_3(t,W+1)(mA-(k-1)t)$.
Every summand has positive width. The verifier computes the
block rank by summing the minimum of the input and output counts from
the order-three proof. It compares the source count to $n$ times this
rank and compares (1) to the exact integer budget after clearing all
denominators. All eight profiles exceed their budgets with the previous
tiered charge. Interpolation supplies a nonzero $Q$ meeting the hypotheses
of (1) by multiplicity at the agreeing sites. Packing interleaved rows
over a rational function field preserves the characteristic, the degree
bound, distinctness and agreements.

| Budget | Rate | $A$ | $m$ | $W$ | $v$ | $b$ | Rank bound | Source surplus |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| BLS | 1/2 | 727003249 | 371 | 213 | 499 | 47 | 11652708492 | 19277064327 |
| BLS | 1/4 | 480366707 | 364 | 291 | 650 | 44 | 24033128228 | 5242690988 |
| BLS | 1/8 | 317884145 | 393 | 379 | 930 | 50 | 56114417545 | 46162533968 |
| BLS | 1/16 | 211818304 | 433 | 483 | 1366 | 61 | 131818826541 | 1168021893138 |
| 255 | 1/2 | 726979832 | 379 | 219 | 509 | 46 | 13158458848 | 29134084637 |
| 255 | 1/4 | 480338724 | 373 | 298 | 667 | 44 | 27082739659 | 28243899434 |
| 255 | 1/8 | 317862098 | 402 | 389 | 951 | 50 | 63332510401 | 400268531121 |
| 255 | 1/16 | 211802240 | 444 | 495 | 1401 | 61 | 149113670919 | 1561279167420 |

## Verification scope

[WeightedSeparantBudget.lean](../../../ArkLib/Research/ProximityGap/Frontier/WeightedSeparantBudget.lean)
proves the denominator exponent inequality, the arithmetic behind the
weighted induction step, and the surplus and cleared charge comparisons
at all eight inputs. The rank and source counts in those comparisons
are supplied by the integer verifier. The geometric argument, weighted
Taylor construction and assembly into the list bound remain written proofs.

## Failure of the direct extension to higher order

Consider the direct analogue of the regular term in (1) at order
$4\le d<k$, replacing $3$ by $d$ throughout. Allow **all** affine
weights $w_i=u+ib$ with $u>0,b\ge0$. The support has total degree at
most $v$, derivative weight at most $W$, and an optional cap $c\ge1$
on the last exponent. We test the rank bound obtained from the smaller
of the usual block counts with this cap on both sides. This is a
stronger test than retaining the cap only on the input side. The
following exclusion concerns this numerical certificate only.

Take $A$ from the BLS column at each rate. An improvement needs fewer
agreements, so we can grant the profile this $A$, increasing the source
and reducing the charge. Grant even a budget of $2^{128}$.
Without loss of generality $d\le W\le dv$ for a support using $Y_d$.
A larger weight cap is redundant and cannot lower the charge.
If $v=1$, the constant and the $d$ visible jets already contribute
$m(d+1)$ to the block count. In fact the monomials in these variables
times $X^j$, $0\le j<m$, have distinct origin images, assuming the
full positive widths $mA-(k-1)\ge m$. This also follows directly from
the two per-block counts. The source is at most $mA(d+2)$, insufficient
since $A/n<5/6\le(d+1)/(d+2)$.

Take $v\ge2$. Since $W\ge d$, one has
$$
 D=w_d+kb+2k(J-w_d)\ge k[2(v-1)u+(2W-2d+1)b].
$$
Thus $D/w_i\ge k/i$ for $i\ge1$, and $J/u\ge v$. The regular term
alone is at least $v P_d k^d/d!$. At every rate
$2P_5 k^5/120>2^{128}$ and the factors for $5<i\le d$ only increase
this bound. Order four requires
$$
 v P_4 k^4 \prod_{i=1}^4\min\{2v-2,(2W-7)/i\}\le2^{128}.          \tag{2}
$$
This follows by taking the lesser of the two coefficient ratios in
the affine numerator and denominator. It increases with $v$ and
is nondecreasing with $W$. The last possible values of $W$ are
$8,8,12,16$ respectively, using $v\ge\max(2,\lceil W/4\rceil)$.

For completeness there is a uniform cutoff on $m$ even when $W=4$
and (2) permits a large $v$. Write $D_0'=k-1$ and let $N_t$ count
eligible jet monomials at total degree $t$ before choosing the $X$
exponent. It stabilizes at $N_W$ for $t\ge W$. Each layer costs at
least $N_t(m-W-t)_+$ in the block count. The blocks
$W+t-m<y\le0$ have all the columns and at least this many available
rows per block because the output upper weight cutoff exceeds $W$
and the lower cutoff is nonpositive. The surplus is thus at most
the sum through $v$ of
$$
 N_t\big(mA-D_0't-n(m-W-t)_+\big).
$$
This necessary test only needs $v$ with $D_0'v<mA$. If this sum is
positive it stays positive through the last positive source width.
Indeed the bracket is increasing up to $m-W$ and thereafter is
positive on that range. On the extended range the source sum is at most
$N_W(mA+(mA)^2/(2D_0'))$ by the integral bound for a decreasing
function. For $m>2W$, the cost from $t\ge W$ is at least
$nN_W(m-2W)^2/2$, since $A>D_0'$. In all cases one needs
$$
                 m\left(1-\frac{A^2}{nD_0'}\right)<4W+2 .
$$
The coefficient is positive at the four tested agreements.

[The finite check](../../../scripts/probes/fourth_order_lists/weighted_order_limit.py)
enumerates each surviving $W,m,c$ and checks every eligible $v$ by
prefix sums. It uses the same block formulas as at order three, with
four variables of weights $1,2,3,4$ in the count and the fourth exponent
bounded by $c$ on both sides. Every remaining profile has nonpositive
surplus. The numbers tested are 37,826, 16,948, 18,638 and 31,395.
This leaves open other supports, sharper rank bounds, smaller degrees
of the agreement equations and other solution-counting arguments.
