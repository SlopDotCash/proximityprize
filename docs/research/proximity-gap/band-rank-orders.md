# How far can a higher Taylor order go?

The [diagonal obstruction](band-rank-barrier.md#exact-local-ranks-at-arbitrary-order)
requires order at least 28 before one could certify safety at one
error below either [known half-rate failing list](pole-palette.md).
Using binomial minors raises this requirement to **order at least 41**.
This is a necessary condition on a particular proof method. It gives
neither a failing list at a smaller radius nor a certificate at order 41.

Use the exact-rank test (1) of the [preceding note](band-rank-barrier.md)
with all its support hypotheses, generalized to order $s$. In particular
the characteristic exceeds the maximal jet degree $v$, and we allow the
actual upper cutoff on the exponent of $X$. Put
$$
 n=2^{30},\quad D=n/2-1,\quad A=n-524287870+1=549453955,\quad
 \rho=D/n,\quad a=A/n,\quad u=a/\rho.
$$
The error count immediately preceding the other witness would require
a smaller agreement. It suffices to rule out $L\le mA$ at this larger
value. All finite comparisons and coefficient checks below use exact
arithmetic in the [checker](../../../scripts/probes/fourth_order_lists/band_rank_orders.py).

## The necessary cap inequality

Orders through 27 are already excluded. For each $28\le s\le40$
we have $D^{s+1}n>(D+1)^{s+2}$. The diagonal bound therefore gives
$L>(D+1)m$, so the local ranks through layer $m$ are unchanged by
the upper cutoff. If $v<m$, the short-layer inequality
$(s+2)A>n+(s+1)D$ in the same proof fails at all these orders.
Hence assume $v\ge m$.

The binary lower bound in the [order-three proof](band-rank-barrier.md#a-lower-rank-from-binary-translation)
uses only the first derivative and the value variable. Group all
other exponents in reverse lexicographic order, comparing the last
derivative exponent first. Their diagonal blocks are again binomial
matrices. Write $x$ for total derivative degree, $i$ for the first
derivative exponent. In any layer $t$ of full width $L-Dt\ge m$
the extra term per triple in (4) of that proof generalizes to
$$
                   (x+i-t-|m-t|)_+.
$$
As before, at fixed $x$ the retained fraction is nondecreasing with
$i$. Averaging first without restrictions gives the sum
$$
 \sum_{i=0}^x\binom{x-i+s-2}{s-2}(x+i-t-|m-t|)_+
   =\binom{2x-t-|m-t|+s-1}{s}.
$$
Indeed $t\ge x$, so changing to $x-i$ gives the ordinary second
prefix sum of the binomial coefficients. A top argument below the
bottom gives zero throughout.

Using these extra terms for $t\le m$ and decomposing the nonincreasing
retained fractions as before, some cap $0\le h\le v$ must satisfy
$$
 \sum_{t=0}^v \binom{\min(h,t)+s}{s}
       \big(ma-\rho t-(m-t)_+\big)
    >\sum_{t=0}^m \sum_{x=0}^{\min(h,t)}
                                   \binom{2x-m+s-1}{s}.          \tag{1}
$$
For $d\ge0$ write
$$
 E(d)=\sum_{e\ge0}(e+1)\binom{d-2e+s-1}{s},\qquad
 J(d)=\sum_{e\ge0}\binom{d-2e+s-1}{s},\qquad C(d)=\binom{d+s+1}{s+2},
$$
with all three functions zero at negative arguments. Their generating
functions are respectively $z(1-z)^{-s-1}(1-z^2)^{-2}$,
$z(1-z)^{-s-1}(1-z^2)^{-1}$ and $z(1-z)^{-s-3}$. Multiplying the
earlier coefficientwise comparisons by $(1-z)^{-(s-3)}$ gives
$$
           E(d)\ge C(d)/4,\qquad J(d)\ge\tfrac12\binom{d+s}{s+1}.
$$

## Small caps

For $h<m$ interchange the sums on the left of (1) and complete the
square as in the [small-cap estimate](band-rank-barrier.md#small-caps).
An upper bound is
$$
 B=\frac12\sum_{x=0}^h \binom{x+s-1}{s-1}
     \big[\rho(um-x+1/2)^2-(m-x)(m-x+1)\big].
$$
If $2h\le m$, put $z=m-x\ge1$. Then $um-x\le (2u-1)z<1.05z$, and
$\rho(1.05z+1/2)^2<z(z+1)$, making the bound negative.

Otherwise put $d=2h-m\ge1$, $j=m-h\ge1$. The right side of (1) is
$E(d)+jJ(d)$. To check that it is at least $B$, expand
$$
 4(s+2)!\left[\frac14\binom{d+s+1}{s+2}
              +\frac j2\binom{d+s}{s+1}-B\right]
$$
as a polynomial in $d-1,j-1$. The checker substitutes $m=d+2j,h=d+j$
and evaluates $B$ symbolically. The weights in $B$ sum to
$\binom{h+s}{s}$, and their normalized first and second moments are
$$
 \frac{sh}{s+1},\qquad \frac{sh^2}{s+2}+\frac{sh}{(s+1)(s+2)}.
$$
These follow by binomial summation after expanding $x^2=x(x-1)+x$.
All coefficients of the displayed polynomial are nonnegative at each
of the thirteen orders. This excludes every small cap.

## Large caps

If $h\ge m$, increase $h$ to $v$ on the left of (1), which only adds
positive terms. The right side equals $E(m)$. Thus with $y=v/m$ the
same binomial summation as for the diagonal bound requires
$$
     (s+2)a>(s+1)\rho y+\tfrac54 y^{-(s+1)}.
$$
For orders through 37, AM–GM contradicts
$4A^{s+2}\le5nD^{s+1}$. For orders 38 through 40 the right side is
decreasing up to $y=1013/1000$ and still exceeds the left side there.
Consequently $v>1.013m$ at these orders.

This last fact provides extra layers. Let $q=\lceil m/80\rceil-1$.
Every layer through $m+q$ has full width because
$D(v-m-q)>Dm/2000\ge m$. Repeat the decomposition leading to (1),
now including the extra terms on $m<t\le m+q$ for $x\le m$.
Any new cap obtained this way still satisfies (1), so it is at least
$m$. For $t=m+b$ and $x=m-e$ the additional summand is
$\binom{m-2b-2e+s-1}{s}$. Summing over $1\le b\le q$ and $e\ge0$
increases the right side of (1) to
$$
                  E(m)+E(m-2)-E(m-2q-2).
$$
The first two terms together are at least $C(m)/2$, and
$E(d)\le C(d+1)/4$. Subtracting generating functions in these two
inequalities gives respectively
$$
    \frac{z}{2(1-z)^{s-1}(1-z^2)^2},\qquad
    \frac{1}{4(1-z)^{s-1}(1-z^2)^2},
$$
with nonnegative coefficients. Since $m\le80(q+1)$ and $s+1\le41$,
$$
 \frac{C(m-2q-1)}{C(m)}
 \le \left(\frac{120}{121}\right)^{s+2}.
$$
For a nonzero numerator, each factor in the binomial ratio is at most
$1-(2q+1)/(m+s+1)\le120/121$. The zero case is immediate.

Including the baseline $C(m)$, the rank charge is now at least
$\gamma C(m)$ with
$\gamma=3/2-(120/121)^{s+2}/4$. The last application of AM–GM
requires $a^{s+2}>\gamma\rho^{s+1}$. The checker verifies the reverse
strict inequality at each remaining order, completing the exclusion.
