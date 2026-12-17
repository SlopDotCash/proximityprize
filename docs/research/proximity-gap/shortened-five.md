# A fifth-order list bound after division by a shared polynomial

Put $N=2^{29}+1$, $E=1040000$ and
$B=\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
Over any field of characteristic at least the BLS scalar prime, take
$N+e$ distinct sites and any received word, with $0\le e\le E$.
The following table bounds the number of distinct polynomials of degree
at most $e$ with at least $g+e$ hits.

| $g$ | Original agreements at half rate | List size at most |
|---:|---:|---:|
| 12582954 | 549453865 | 151655850903207441364645186143076471439 |
| 12582955 | 549453866 | 149731069795084383394555119567818218045 |

Both bounds are below $B$. The second also covers 549453954 and
549453955 original agreements. This is a written proof with an
[exact arithmetic verifier](../../../scripts/probes/probe_shortened_five.py).
It imposes no affine dimension bound. The original-length conclusion
requires the shared divisor described below and leaves the
[unrestricted list problem](grand-list-experiments.md) open.

## Shortening and padding

Start with length $2^{30}$ and degree at most $D_0=2^{29}-1$.
Pack any positive finite width by powers of a transcendental over
the alphabet. This preserves exactly the simultaneous hits. It suffices
to consider finite lists, since any violation has a finite witness.
A singleton already satisfies the bound. Otherwise subtract one
listed polynomial $f_0$ and its evaluations from the messages and
word respectively. Let a nonzero polynomial $J$ of degree $h$ divide
all the differences and put
$$
 e=\max_{f\ne f_0}\deg(f-f_0)-h.
$$
Assume $e\le E$. Since $h\le D_0-e$, remove all grid zeros of $J$
and puncture further to exactly $N+e$ sites. Divide the word there
by $J$ and the differences by $J$ as polynomials. This preserves
distinctness and leaves at least $D_0+g-(D_0-e)=g+e$ hits per target.

It remains to prove the claim at $e=E$. For smaller $e$ add $E-e$
new sites, extending the field if needed. Multiply the messages and
the old received values by the product of the new linear factors,
evaluated at the old sites for the word. Prescribe zero at each
new site. Each target gains $E-e$ hits.

## Interpolation

Write $F$ for the resulting field, $K=F(X)$, $k=E+1$, $A=g+E$,
$s=5$. Use Hasse jets $Y_0,\ldots,Y_s$ of weights $0,\ldots,s$.
With total jet degree at most $v$ and weight at most $b$, let $Z$
count the monomials and $T$ sum their degrees. For a monomial of
degree $t$ allow $(mA-Et)_+$ coefficient powers of $X$, starting
at zero. Ask for divisibility by $U^m$ at each site $a$ under
$$
 X=a+U,\qquad Y_0=y_a+UZ_0,\qquad Y_i=Z_{i-1}+UZ_i\quad(1\le i\le s).
$$
At a hit, specialize the $Z_i$ to the Hasse jets of
$(f-y_a)/(X-a)$. Thus the evaluation has order at least $m$
there and degree strictly below $mA$, so it vanishes identically.

For the local rank bound $R$ enlarge to all coefficient powers.
Translation in $X,Y_0$ then preserves the space. A lower bound on
the global surplus is
$$
 S=mAZ-ET-(N+E)R.
$$
Dropping positive parts only decreases the dimension count. In
particular the formal width of the top degree in the second row is
negative. The table gives $S$ at $g=12582955$. Decrease it by $mZ$
for the first agreement threshold. All three surpluses stay positive,
so the first support supplies a nonzero equation $Q$ over $K$.

| $m$ | $b$ | $v$ | $Z$ | $T$ | $R$ | $S$ |
|---:|---:|---:|---:|---:|---:|---:|
|54|200|700|16862370966|6539760086510|10416731016|3545346347012|
|60|216|786|27555677839|11955377620338|18605787674|81536591754648338|
|540|2220|7020|23544537398488813|92459348125550184766|128983144423411378|7663770647752025380095986|

## Mixed determinants and the local rank

Here is the full upper bound using the
[integer pivot determinants](all-order-taylor.md#3-integer-pivot-factors).
Translate the received value to zero. Write the exponents as
$(l,e_1,\ldots,e_s)$, $x=\sum e_i$, $q=\sum i e_i$, $z=b-q$.
For a requested integer gain $a\ge0$, start at $r=a$. In order
$i=1,\ldots,s$ set
$$
 n_i=\max(0,\lceil r/(s+1-i)\rceil),\qquad r\gets r-n_i-e_i.
$$
If $\sum n_i\le z$ and $n_1\le l$, we can replace the monomial
by a triangular combination of local order at least $l+a$.

Indeed $n_i$ decrease weakly since the residual drops by at least
$n_i$ when the denominator drops by one. Use $n_i-n_{i+1}$ blocks
of head $i$, taking $n_{s+1}=0$. A head $h$ uses one value slot and
can take up to $s-h$ derivative letters of indices at most $h$.
Its gain is $h$ plus the number taken and its weight increase is at
most $h$. For indices at least $i$ the eligible capacity is
$$
 \sum_{h\ge i}(s-h)(n_h-n_{h+1})=(s-i)n_i-\sum_{j>i}n_j.
$$
Match letters from largest index down. Eligible place sets are nested,
so at each index the number unmatched is the maximum of the previous
unmatched count and the current tail count minus this capacity.
Adding the head gains gives at least $a$ provided
$$
 a\le\sum_{j<i}(e_j+n_j)+(s+1-i)n_i\quad(1\le i\le s),
 \qquad a\le x+\sum n_i.
$$
These follow from the recurrence, the last from $i=s$.

For a head $h$ with assigned indices $h\ge i_1\ge\cdots\ge i_u$
let $\lambda=(h,i_1,\ldots,i_u)$. Put
$V_j=\sum_{r=0}^j(-U)^rY_r$ for $j\ge0$ and zero otherwise.
Use the block
$$
 \frac{\det(V_{\lambda_i-i+j})_{1\le i,j\le u+1}}
      {(-U)^{\sum i_j}}.
$$
All indices are at most $h+u\le s$. Under substitution
$V_j=(-1)^j U^{j+1} Z_j$, so the divided determinant has order
at least $h+u+1$. To see polynomiality and triangularity, subtract
the previous column from each column in descending order down to
column two. Changed entries of index $r\ge0$ become $(-U)^rY_r$.
The index sum before expanding the first column is fixed at
$h+\sum i_j$. The largest possible first-column index is $h$,
uniquely in row one. Hence division is exact, and minimum weight
requires row one there and its $Y_0$ term. In any other permutation
of the remaining columns the first moved row gets a larger index
than its diagonal entry. All later diagonal indices are no larger.
Thus in increasing order of weight then exponents from $s$ down,
the initial term is $Y_0\prod Y_{i_j}$ with coefficient one.
The weight rises by at most $h$ and degree is unchanged.

Use products of these blocks with untouched letters and values.
The order on monomials is additive. Taking the largest feasible
gain individually gives a unit triangular change over $F[U]$,
also invertible modulo $U^m$. Each column of order $l+a$ contributes
at most $(m-l-a)_+$ dimensions. Feasible gains form an initial
interval since both the ceiling and the residual after subtracting
it are nondecreasing in the input residual.

To count them let $H_i(a)$ sum powers of $u$ over suffix tuples
starting at $i$ with initial residual $a$, by suffix weight plus
$\sum_{j\ge i}n_j$, including a factor $1/(1-u)$ for slack.
Start at $H_{s+1}(0)=1/(1-u)$. For $d=s+1-i$ and $n=\lceil a/d\rceil$,
summing over $e_i$ gives
$$
 K_i(0)=H_{i+1}(0)/(1-u^i),\qquad
 K_i(j)=H_{i+1}(j)+u^iK_i(j-1)\quad(j>0),\qquad
 H_i(a)=u^n K_i(a-n).
$$
Indeed $K_i(j)$ sums $u^{i e_i}H_{i+1}((j-e_i)_+)$.
Only $a\le\lfloor md/s\rfloor$ is needed at each stage since
$a-n\le\lfloor m(d-1)/s\rfloor$. The baseline rank per tuple is
$m(m+1)/2$. The $a$-th unit of gain saves one dimension for
$\lceil a/s\rceil\le l\le m-a$. All these exponents occur since
$v\ge b+m-1$. Therefore use
$$
 R=[u^b]\left(\frac{m(m+1)}2 H_1(0)-
 \sum_{a=1}^m(m+1-a-\lceil a/s\rceil)_+H_1(a)\right).
$$
A tuple contributes $v+1-x$ to $Z$ and
$(v(v+1)-x(x-1))/2$ to $T$. The verifier accumulates the first
two moments of $x$ by adding one letter at a time.

## Degrees, graphs and incidence

Use the [filtered degree](filtered-incidence.md#a-degree-for-the-prefix-argument)
over $K$. In slots $Y_0,\ldots,Y_j$ allow degree $rD$ and weight
$rG$ at level $r$, with $D\ge G\ge j$ positive. For dimension $b'$
multiply the leading Hilbert coefficient by $b'!$. Integrating the
remaining value-slot length over the simplex of positive slots gives
$$
 V_j(D,G)=\left((j+1)D-G\sum_{i=1}^j1/i\right)G^j/j!.
$$
Each component has degree at least one by comparison with ordinary
degree through $r$. A proper section of level $u$ multiplies degree
by at most $u$, including generic lengths. Use the sum over dilations
of the Hilbert differences $H(r)-H(r-u)$ on each reduced component.
On open complete intersections the
[local length argument](differential-cuts.md#cutting-the-other-components)
applies with the incoming lengths. Keep only components meeting the
open. Adjoining a free coordinate $t$ with independent degree cap
$r$ multiplies degree by $b'+1$.

For a regular equation $H$ of order $j$ with caps $(D,G-1)$ write
$z=Y_j$, $S=H_z$, $\mathcal P=\partial_X+\sum_{i<j}(i+1)Y_{i+1}\partial_{Y_i}$
and $R=\mathcal P H$. Work on $S\ne0$. The equation $St+R=0$
cuts the cylinder at level one. On this ambient graph use
$$
 \mathcal V=S\mathcal P-R\partial_z+
 (-\mathcal P R-tR_z-t\mathcal P S-t^2S_z)\partial_t,
 \qquad \mathcal D=\mathcal V/S.
$$
Indeed $\mathcal V(St+R)=0$ on the graph, and $\mathcal D H=0$
there regardless of the value of $H$. The derivation raises levels
by at most two for $\mathcal V$ since $\mathcal P$ adds at most one
weight. At target jets with $H=0$, differentiation gives
$t=(j+1)c_{j+1}$ and $\mathcal D$ agrees with actual differentiation.
Retain $c_i=Y_i$ for $i\le j$ and continue by
$c_{i+1}=\mathcal D c_i/(i+1)$.

As in the [cylinder calculation](differential-cuts.md#a-three-dimensional-component),
$c_{j+h}$ for $h\ge1$ clears by $S^{h-1}$ to caps
$$
 1+(h-1)(D-1),\qquad j+h+(h-1)(G-1-j),\qquad h
$$
in degree, weight and $t$-degree, counting $t$ also with degree one
and weight $j+1$ in the first two caps. Start with $t/(j+1)$.
Expand the constant-$H$ Taylor equation at offset $h\ge2$. Outside
the linear unknown with coefficient $\binom{j+h}j S$, positive
excesses $i+\text{offset}-j$ are less than $h$ and sum to at most
$h$. Their sum after subtracting one per positive excess is at most
$h-2$. Clearing by $S^{h-2}$ and solving gives the stated bounds.
Factorials through $k$ are invertible. The first $k$ coefficients
with a common denominator and the numerator of $c_k$ fit level $k$.

Set $C=43$. On a reduced graph component of dimension $b'$ and
degree $e_0$, direct incidence costs $e_0(Ck)^{b'}$. The output
$\sum_{i<k}c_i(Z-X)^i$ recovers the coordinates on the open by
expansion at $X$ and the graph equation. In positive dimension at
most $k-1$ evaluations can be fixed identically, by interpolation.
Each other hit costs a proper cut of level $k$. Thus the ratio
of available nonfixed sites to required hits there is at most
$(N+E-(k-1))/(A-(k-1))=N/g<C$. Sum incidences and induct, with
degree bounding the number of points in dimension zero.
For direct incidence with a [lower-order predecessor](graded-primary.md#the-cost-of-solving-a-regular-equation)
of order $h<j$, use its graph and recurrence internally through
order $h$, even for $h=0$. In the output retain all original
coordinates up to $j$ in their positions. This preserves injectivity
and gives the right polynomial at every target.

## Reducing the cost of proper cuts

Put $L=k+4900$ and $M=k+224900$. For order $j$ charts with $D\ge4$,
the following prices per unit of graph degree include generic lengths.

* A dimension-four open complete intersection initially defined at
  levels at most 1000 costs $L^4$.
* The regular graph of a squarefree product of order five whose
  factors all involve $Y_5$ costs $\max(kM^4,k^4 C^5/D)$.

Here and below degree includes multiplicities only once. To justify
the prices, use the [derivative test](differential-cuts.md#derivatives-at-a-generic-point).
At a target, vanishing persists on applying $\mathcal V$. For a
non-invariant minimal prime of generic length $m'$ some iterate of
a defining equation of order at most $m'$ cuts properly. Indeed
choose $y$ in the localized prime with $\mathcal V y$ outside it.
Then $y^{m'}$ belongs to the defining ideal and its $m'$-th derivative
reduces to $m'!(\mathcal V y)^{m'}$ modulo the prime. Apply the
product rule. Wherever $c_k$ is generically nonzero its numerator
also gives a proper cut, since actual polynomials have degree below $k$.

On a positive-dimensional invariant component with $c_k=0$ use
the [invariant slice](differential-cuts.md#invariant-components).
For clarity the extra saving here is $D$. The coefficients of the
output polynomial are $\mathcal D$-constant by telescoping and recover
the jets. Its projective coefficient image has degree at most
$e_0 k^{b'}$ by pulling back forms and clearing denominators.
The ideal and the ideal of the infinity section are stable under
coefficient differentiation over $K$. Top primes of the section
are stable by the same power argument, since lengths are at most
the image degree. None contains $\sum x_i X^i$ in coefficient
coordinates, since differentiation would put every $x_i$ there.
Thus the generic slice $\sum x_i X^i=\lambda u$, with homogenizing
coordinate $u$, retains the full degree on the affine part. The
evaluated value is transcendental by the infinity argument.
Localization in that value gives an integral affine slice and
preserves the injection into the source ring on $Y_0=\lambda$.
The latter slice has degree at most $e_0/D$ since
$(Y_0-\lambda)^D$ has level one and multiplies the slice length
by $D$. Pulling back on this slice bounds the image degree by
$e_0 k^{b'-1}/D$. Incidence in coefficient space uses linear
cuts and costs $C^{b'}$ times this degree. For $b'\le4$ this fits
$e_0 k^{b'}$ since $C^4\le4k$.

The dimension-five graph is invariant and generically reduced, so
its remaining components take a first cut by $c_k$ at level $k$.
Allow $M^4$ per unit degree after that cut. To control subsequent
levels, if defining equations have levels at most $U$, count a
large-length non-invariant component immediately by taking one
derivative cut on its reduced support followed by direct incidence.
This costs at most
$$
 e_0(U+2m')(Ck)^{b'-1}\le m'e_0 k^{b'}
 \quad\text{when}\quad (U+2m')C^{b'-1}\le m'k.
$$
A proper tail cut can use $k$ in place of $U+2m'$. The verifier
checks these thresholds, which suffice for all larger lengths.

| Dimension | Level bound $U$ | Large length begins at |
|---:|---:|---:|
| 4 initially | 1000 | 500000 |
| 4 after a dimension-five cut | $k$ | 110000 |
| 3 | $M$ | 2300 |
| 2 | $M$ | 55 |
| 1 | $M$ | 2 |

At smaller lengths the dimension-four derivative cuts fit level
$k$ initially or $k+220000$ after the dimension-five cut. Further
increases total at most $2(2300+55+2)<4900$. On remaining components
choose one $K$-linear combination of the available cuts avoiding all
minimal primes, possible since $K$ is infinite. All these functions
vanish at every remaining target. Remove already counted supports,
including their intersections, by open restriction. Proper sections
preserve the complete intersection and length bounds. This proves
the prices by induction. The bound $6000\cdot700^6 M^5<P_{\rm BLS}$
dominates maintained cycles and invariant image degrees, using the
initial cylinder factor at most six, initial cut levels at most 1000
for the auxiliary equation and at most five further cuts or image
multipliers. Components charged immediately do not reenter the cycles.

## The leading coefficient and singular locus

Set $(V,W)=(700,200)$ and $J_r=\sum_{i=0}^r(i+1)(Ck)^i$.
For a reduced base component of dimension at most $r$ in a nonzero
equation of caps $(V,W)$, direct incidence costs at most $J_r$
per degree in $(V,W+1)$. Choose the first generically nonzero
positive last partial and use its predecessor as regular equation.
If all vanish, Taylor expansion in that variable gives a nonzero
coefficient in fewer variables vanishing generically, so descend.
On a component of dimension $i$ the graph and direct estimate cost
$(i+1)(Ck)^i$ per degree. Its complement costs a proper level-one
cut and recursion. This is the [exceptional-set argument](graded-primary.md#the-three-exceptional-sets).

First count zeros of the leading $Y_5$ coefficient of $Q$. In the
first five slots take the squarefree product of factors involving
$Y_4$. Its regular graph costs $5V_4(V,W+1)L^4$. Intersecting it
with its last partial is proper and costs at most
$V_4(V,W+1)J_3$ on the singular part. Factors omitting $Y_4$
cost at most $V_3(V,W+1)J_3$ in four slots. Empty products have
no zeros. If $Q$ omits $Y_5$ this already covers all targets.

Away from those leading zeros take the squarefree product $H$ of
the factors of $Q$ involving $Y_5$. Lower-order factors cannot
vanish there. Since degrees are below the characteristic,
$H,H_z$ are coprime for $z=Y_5$. The dimension-four cycle
$H=H_z=0$ has degree at most $V_5(V,W+1)$. Group its reduced
components by the first $h\ge2$ for which $\partial_z^h H$ is
generically nonzero. Such an $h$ exists by the leading coefficient
condition. Process increasing $h$. First exclude all earlier closed
supports, whose targets including their boundaries have already
been counted. The open $\partial_z^h H\ne0$ excludes later groups.
There use the original complete intersection with its lengths on
the graph for the predecessor $\partial_z^{h-1}H$. The predecessor
vanishes at the targets and the ambient derivation is available
without imposing it scheme-theoretically. This costs $5L^4$ per
base degree. On each current reduced component also count the
boundary $\partial_z^h H=0$ by a proper level-one section and
$J_3$ per degree. Only then remove its entire support. Hence the
singular contribution is at most $V_5(V,W+1)(5L^4+J_3)$.

## Canceling local ranks and deleting factors

Every remaining target solves exactly one factor regularly. Take
any nonempty product $G$ of remaining factors with primitive
representatives over $F[X]$. Let $d,w$ be its jet degree and weight
and $\Delta$ the largest $x+Et$ of a term of $X$-degree $x$ and
jet degree $t$. All three degrees add under multiplication.
The local order $g_a$ of $G$ under the free substitution is finite
by invertibility over $F(U)$. Differentiating in $Z_5$ gives $U$
times the substituted $G_z$. Thus at a hit the evaluated derivative
has order at least $g_a-1$. On a regular target of $G$ it is
nonzero of degree at most $\Delta-E$, so any $A$ hits $I$ satisfy
$$
 \sum_{a\in I}g_a\le \Delta+g.
$$

For any of the three profiles let $Z_i$ count monomials of caps
$(v-id,b-iw)$, zero for negative caps. The
[telescoping quotient](telescoping-quotient.md#the-chain-of-spaces)
gives an auxiliary polynomial vanishing on the regular targets
and omitting at least one factor of $G$ if
$$
 S>g\sum_{i\ge1}Z_i.
$$
Indeed at step $i$ impose those caps and strict cutoff
$L_i=mA-i(\Delta+g)$ in the $x+Et$ grading. Let $S_i$ be this
global dimension and $R_i$ the sum of exact local image dimensions
using all coefficient powers modulo $U^{(m-i g_a)_+}$. Require
the local images to be multiples of the substituted $G$ from the
next local spaces. Multiplication injects those spaces by additivity
of order, including when the next threshold is zero. Thus the cost
is at most $R_i-R_{i+1}$. At the chosen hits these multiples vanish
after specialization, and the local thresholds sum to at least
$L_i$, forcing identical vanishing. By Gauss's lemma even global
multiples over $K$ have polynomial multipliers with the next caps
and cutoff $L_i-\Delta=L_{i+1}+g$. Their dimension is at most
$S_{i+1}+gZ_{i+1}$. If all steps produced only multiples, summing
through the first empty support would give
$S\le S_0-R_0\le g\sum_{i\ge1}Z_i$, a contradiction. Only $R_0$
uses the local rank upper bound.

For reduced caps $(c,q)$ with $c,q\ge0$ use the derivative tuple
count $p[q]$ and sum $x[q]$ of lengths through weight $q$.
The count is $(c+1)p[q]-x[q]$ for $c\ge q$ and at most
$(c+1)p[q]$ otherwise. A successful test at $d=0$ covers every
actual degree by support inclusion. Choose the first profile $t$
passing there, or the last profile if none passes. In the latter
case test all $1\le d\le V$ explicitly. At both thresholds the
largest degrees $d_w$ left by these tests are

| $w$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $d_w$ | 98 | 91 | 84 | 77 | 69 | 60 | 50 | 39 | 24 | 6 |

All weights at least 15 through 200 pass. At a failed test use
the dimension-five graph estimate with $D=\max(w+1,d_w)$, giving
$$
 T(w)=6V_5(D,w+1)\max(kM^4,k^4 C^5/D).
$$
Set $T(w)=0$ where all degrees pass.

At a successful test choose an omitted irreducible factor $H'$
of weight $a$. Its intersection with the auxiliary is proper over
$K$. For integral $\lceil v/V\rceil\le u\le400$ take
$G'=\max(a+1,\lceil b/u\rceil)\le V$. In caps $(V,G')$ the two
levels are at most one and $u$. Thus the dimension-four graph price
for [deleting this factor](telescoping-quotient.md#removing-the-factors-one-at-a-time)
is bounded by
$$
 D_t(a)=\min_u 5u V_5(V,G')L^4.
$$
Regularity holds at every target charged here. The remaining weight
is exactly $w-a$ and $a\ge5$. Therefore set $P(w)=0$ for $w<5$
and induct by
$$
 P(w)=\max\left(T(w),\max_{5\le a\le w}\{D_t(a)+P(w-a)\}\right).
$$

## Arithmetic check

Run from the repository root with assertions enabled.

    python3 -B scripts/probes/probe_shortened_five.py

The leading and singular contributions round up to
1325166866683576803743903787796383136 and
64621524630504695408173623369801289923 respectively.
At $g=12582955$ the maximum $P(w)$ rounds up to
83784378297896111182637592410220544987, deleting weights 173 and
13 from 200 and stopping at 14. At $g=12582954$ it rounds up to
85709159406019169152727658985478798381, deleting weights 14 and
186. The opening table rounds only after adding the exact fractions.

At $g=12582953$ the same rule gives
156227830789190123628622115685315518812, above budget.
For these fixed profiles $S/g$ increases with $g$ because the
constant term of $S$ is negative. At smaller positive gaps the
tests can only lose successes, and later profiles have weakly larger
deletion costs by inclusion of the caps. Thus this is the adjacent
limit of this numerical rule. It provides no failing list.
