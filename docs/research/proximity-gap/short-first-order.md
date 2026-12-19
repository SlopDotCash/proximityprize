# How far first-order residual products reach

At length $n=2^{30}$ and tolerance $2^{-128}$ the following are
**safe ordinary MCA counts** on every injective Reed–Solomon grid
over a prime field at least as large as the BLS scalar field, at
every positive finite interleaving width. Here $k=nR$ is the message
dimension. The improvement is over the four original
[short-product profiles](short-residual-products.md).
[Higher-order interpolation](cubic-parent-mca.md) already gives
stronger prize bounds.

| Rate | Safe errors | Gain over short products | Rank test impossible from | Integers between |
|---|---:|---:|---:|---:|
| $1/2$ | 332,938,915 | 6,418,083 | 332,969,544 | 30,628 |
| $1/4$ | 570,341,442 | 6,412,354 | 570,379,882 | 38,439 |
| $1/8$ | 731,117,861 | 6,453,541 | 731,154,483 | 36,621 |
| $1/16$ | 839,518,741 | 4,794,901 | 839,549,999 | 31,257 |

The right side describes a sharp limit of the specified rank test. At and above the
indicated count, **no positive multiplicity, derivative cap or total
jet degree cap** can pass the independent local rank comparison below
for the standard first-order weighted monomial space. This remains true
even with free reconstruction and the scalar degree tilt used here.
The preceding counts pass this rank test, as shown below. Passing
the test alone does not establish MCA safety, and its failure does
not imply failure of MCA.
Different support shapes, cross-site relations and higher jets remain
outside its scope.

## Finite certificate

Use the exact-support formulation and scalarization of the
[short-product proof](short-residual-products.md#separating-the-witnesses).
Fix received words $u,v$ and choose one witness $f$ per bad label $Z$.
Put $A=n-e$ and $d=k-1$. The equation construction follows
[Dao, Kominers and Thaler](https://opencryptology.org/2026/2056.pdf)
and the first-order framework of
[Gabizon](https://opencryptology.org/2026/2048.pdf).
For reconstruction and the quotient dimension we use
[Vitto, Section 6](https://opencryptology.org/2026/3310.pdf#page=20)
as specialized in the short-product proof.

| Rate | Order $m$ | Derivative cap $h$ | Jet cap $\beta$ | Scalar height $H$ | Samples $s_2,s_1$ |
|---|---:|---:|---:|---:|---:|
| $1/2$ | 8,827 | 2,737 | 12,179 | 41,056,902 | 118, 53 |
| $1/4$ | 8,085 | 3,681 | 15,161 | 48,286,563 | 175, 80 |
| $1/8$ | 7,554 | 4,173 | 19,283 | 59,663,450 | 248, 115 |
| $1/16$ | 7,080 | 4,682 | 24,710 | 75,008,404 | 346, 165 |

### Tilt the scalar degree

Use monomials $Z^c X^i Y^a V^b$ with $V$ representing the first
derivative, $i+da+(d-1)b<mA$, $b\le h$ and $c+a+b\le H$.
Let $\beta=\lfloor(mA-1)/(d-1)\rfloor$ and $H\ge\beta$.
For $t=a+b$ the number of source terms before counting $Z$ is

$$
 S_t=\sum_{b=0}^{\min(t,h)}[mA-dt+b]_+ .
$$

At a site $x$ substitute $X=x+\tau$, $Y=u(x)+Zv(x)+\tau z$,
$V=z+\tau w$ and kill the image modulo $\tau^m$.
In the translated source, a block indexed by the initial
$\tau$-degree $i$ and total degree $t$ in the two jet variables
has $Y$ exponents from $\max(0,t-h)$ to $\min(i,t)$.
Its binomial columns on successive powers of $w$ have rank the
minimum of their number and $m-i$. The column indices are consecutive,
so the square block of the first rows has determinant one up to sign.
Here $mA-(d-1)h>dm$, so the weight restriction omits no local columns.
Summing the row counts by their index $j$ gives

$$
 C_t=\sum_{j=0}^{\min(h,t)}[m-\max(0,t-h)-2j]_+ .
$$

Translation can raise the $Z$-degree by at most the jet degree it
removes. At output degree $t$ the scalar degree is thus at most $H-t$.
The binomial column spaces are fixed independently of $Z$. With
$G=\sum_t(S_t-nC_t)>0$ and $I=\sum_t t(S_t-nC_t)$ it suffices that
$(H+1)G>I$. Take $H=\max(\beta,\lfloor I/G\rfloor)$.
This gives a nonzero polynomial $Q$. On any hit, substituting the
actual value and derivative makes the local expansion divisible by
$\tau^m$ because the value difference quotient and derivative agree
modulo $\tau$. On $A$ hits the degree in $X$ is below $mA$, forcing
$Q(X,Z,f,f')=0$ identically.

### Pay for singular sections at lower order

Over $K=F(X)$ factor $Q$ in $K[Z,Y,V]$. Write $R$ for the product
of the distinct irreducible factors of positive $V$-degree and $S$
for the product of the remaining distinct factors. The witnesses
with $R=0$ and $R_V\ne0$ belong to a single regular stage of
bidegree at most $(H,\beta)$ in $Z$ and the jets. Every remaining
witness satisfies

$$
 W(Z,Y)= S\operatorname{Res}_V(R,R_V)=0 .
$$

If $R=1$ use $W=S$. Otherwise the resultant is nonzero since $R$
is squarefree, primitive in $V$ and $h$ is below the characteristic.
Its two degrees are at most $(2h-1)H,(2h-1)\beta$ by homogeneity.
Consequently $W$ has degrees bounded by $H_1=2hH$ and
$B_1=2h\beta$. At most $H_1$ labels annihilate its factors independent
of $Y$. Take the squarefree product $U$ of the positive $Y$-degree
factors. The witnesses with $U=0$ and $U_Y\ne0$ form one order-zero
stage. If $U$ is nonconstant its remaining singular labels are roots
of the nonzero $\operatorname{Res}_Y(U,U_Y)$, of degree at most
$(2B_1-1)H_1$ in $Z$. The characteristic exceeds $B_1$.
The combined allowance outside the two regular stages is $2B_1 H_1$.

The [Taylor reconstruction](short-residual-products.md#why-the-inputs-hold-for-reedsolomon)
works over $K$ at either stage. Differentiating rational coefficients
in $X$ leaves the degree estimates in $Z$ and the jets unchanged.
A stage with $j$ jet variables and caps $(L,B)$ admits exact hit
residuals of bidegree at most $(1+2kL,1+2k(B-1))$.

### Increase separation by counting slopes on a punctured grid

Order the witnesses of one stage by decreasing exact hit-set size.
Set $g=\lfloor\sqrt{Ad}\rfloor+1000$ and $r=A-g+1$.
For the current witness $i$ an earlier witness $j$ with
$|H_j\setminus H_i|<r$ also loses fewer than $r$ sites from $H_i$.
On any fixed $A$-subset of $H_i$ its slope
$(f_j-f_i)/(Z_j-Z_i)$ therefore agrees with $v$ on at least $g$ sites.
Two distinct slopes coincide on at most $d$ sites. If $J'$ slopes
each mark $g$ hits, their site frequencies have sum $J'g$ and sum of
squares at most $J'g+J'(J'-1)d$. Cauchy–Schwarz gives

$$
 J'\le J=\left\lfloor\frac{A(g-d)}{g^2-Ad}\right\rfloor .
$$

Each slope defines a single affine graph through $i$, with at most
$e$ other labels by the fresh-site argument in the short-product
proof. Thus there are at most $Je$ earlier near witnesses.

Use $s_j$ samples with replacement outside $H_i$. At most
$\lfloor(M-1)\lambda\rfloor$ earlier far witnesses need scalar
corrections for a suitable sample, where $M$ is the number of labels
in this stage and $\lambda=((e-r)/e)^{s_j}$. A witness hitting the
entire grid is first and uses the constant product. Put

$$
 z_0=s_j(1+2kL)+Je,\quad t_0=s_j(1+2k(B-1)),\quad
 F(z)=(z+1)\binom{t_0+j}{j}-(z-L+1)\binom{t_0-B+j}{j}.
$$

All binomials and scalar capacities here are in range. By triangular
independence modulo the stage equation,
$M\le F(z_0)+D\lfloor(M-1)\lambda\rfloor$ with
$D=F(z_0+1)-F(z_0)$. The probe checks $D\lambda<1$ and uses
$\lfloor(F(z_0)-D\lambda)/(1-D\lambda)\rfloor$. The two caps plus
$2B_1H_1$ fit the BLS budget. Recomputing the height and charges
with one additional error at the same orders and sample lengths
exceeds that budget in each case.

## A uniform obstruction to the rank test

We now allow arbitrary $m\ge1$, arbitrary cap $h\ge0$ and an
optional total degree cutoff $a+b\le T$. The test asks for more
source monomials than $n$ times the dimension of one local image.
We show that even the exact local dimensions fail the test at all
$e$ at or beyond the indicated barrier. Write
$\rho=(d-1)/n$. Set $\delta=\rho$ at half rate and $\delta=d/n$
at the other three rates. Let $\alpha$ be the hit fraction at the barrier
for that rate, so $A/n\le\alpha$.

### Truncation and reduction to a full rectangle

For each $a,b$ there are $z_{ab}=[mA-da-(d-1)b]_+$ choices of
the $X$ exponent. Charge the local rank to columns in increasing
$b$ in each block. A translated monomial with $X$ exponent $i$
enters block $(i+a,a+b)$ and has $\min(i,b)$ preceding columns.
They are all present since their weight is the same, their derivative
degree smaller and their total jet degree equal. It adds rank exactly
when $m-i-a>\min(i,b)$. Thus the contribution is

$$
 \min\{z_{ab},\max(0,m-a-b,\lceil(m-a)/2\rceil)\}.
$$

If $mA-(d-1)b\le dm$, then $z_{ab}\le d(m-a)_+$, so every
contribution to source minus $n$ times rank in this row is nonpositive.
Drop this final segment of derivative degrees. In every remaining row
there is no clipping of the rank. Using $n\delta$ for the ordinate
weight, raising the hit fraction to $\alpha$ and relaxing the ceiling gives an upper
bound for the surplus divided by $n$ as the sum of

$$
 f_{ab}=[m\alpha-\delta a-\rho b]_+-\max(0,m-a-b,(m-a)/2).
$$

At half rate the remaining rows have $b<0.4m$ by
$\alpha<1.4\rho$. At other rates we may also drop all $b\ge0.7m$.
Indeed, for fixed retained $b$, $f_{ab}$ is nondecreasing up to
$a=m$ and nonnegative thereafter. The maximum prefix sum in $a$
is therefore at the empty or full row. With $z=\alpha-0.7\rho$
the full row is bounded above by

$$
 \frac{(mz+\rho/2)^2}{2\rho}-\frac{m(m+1)}4 <0 .
$$

Here $\sum_{a\ge0}[u-\rho a]_+\le (u+\rho/2)^2/(2\rho)$ for
$u\ge0$ by summing the arithmetic progression. The checker verifies
$z>0$, $2z^2<\rho$ and $z/2+\rho/8<1/4$.

Write $h$ for the last remaining row, assuming some row remains.
Set $u=0.4$ at half rate and $u=0.7$ elsewhere.
The source term inside the positive part is positive for every
$t=a+b\le m+h$. At half rate this follows from
$mA-(d-1)h>dm$ and at the other rates from $\alpha>1.7\delta$.
For $t=a+b\le h$, each $f_{ab}\le m(\alpha-1)+(1-\rho)t<0$
since $\alpha-1+(1-\rho)u<0$. From $h$ to $m$ the diagonal sums
$\sum_{b=0}^h f_{t-b,b}$ are nondecreasing. From $m$ to $m+h$
the sum equals

$$
 (h+1)(m\alpha-\delta t+(\delta-\rho)h/2)
 - (m+h-t)(m+h-t+1)/4 .
$$

This is concave with positive right endpoint. Later sums are nonnegative.
The diagonal sums therefore change sign at most once, from negative to nonnegative.
Any total-degree prefix has surplus bounded by the larger of zero and
the sum of all rows. It suffices to prove the latter is negative.

### Full-row majorant

Write $x=h/m$. The relaxed source is at most

$$
 \sum_{b=0}^h \frac{(m\alpha-\rho b+\delta/2)^2}{2\delta}.
$$

For $2h\le m$ the exact full local rank is
$(h+1)(m(m+1)/2-(m-1)h/2+h(h-1)/3)$.
Replacing each ceiling by the relaxed half costs at most $b/2$
in row $b$, hence at most $h(h+1)/4$ in total. Multiply the
relaxed surplus by $2/(h+1)$. The result is at most

$$
 m^2\left[\frac{\alpha^2}{\delta}-1+x(1-\alpha\rho/\delta)
                 -\frac{(2-\rho^2/\delta)x^2}{3}\right]
 -m(1-\alpha)+h(1/6-\rho/2+\rho^2/(6\delta))+\delta/4 .
$$

The finite correction is negative using $\alpha\le0.7$ and
$\rho\le\delta\le1/2$. The bracket is negative at its maximum on $[0,1/2]$,
checked by clipping its vertex to the interval.

For $2h\ge m$ sum first over $b$ at fixed $y=m-a>0$.
The relaxed rank is at least

$$
 \sum_{y=1}^m\left((h+1)y/2+y^2/8+y/4\right)
 =hm(m+1)/4+m^3/24+7m^2/16+19m/48 .
$$

This uses $\sum_{b=0}^h[y/2-b]_+\ge y^2/8+y/4$.
The finite source terms are

$$
 \frac{m^2\alpha^2}{2\delta}+\frac{m\alpha}2+\frac{\delta}8
 +\frac{hm\alpha(\delta-\rho)}{2\delta}
 +\frac{h^2}{4}(\rho^2/\delta-\rho)
 +h(\rho^2/(12\delta)-\rho/4+\delta/8).
$$

The last two terms are nonpositive. The checker verifies
$0\le(\delta-\rho)/(2\delta)\le1/100$. Since $h<m$,
$\alpha^2<\rho\le\delta\le1/2$ and $\alpha\le0.7$, the total is
at most $0.51m^2+0.35m+1/16$, strictly below
$hm/4+7m^2/16+19m/48$ for $h\ge m/2$ and $m\ge1$.
The remaining cubic coefficient is

$$
 F(x)=\frac{x\alpha^2}{2\delta}-\frac{\alpha\rho x^2}{2\delta}
       +\frac{\rho^2 x^3}{6\delta}-\frac{x}4-\frac1{24}.
$$

On $[1/2,\alpha/\rho]$ its derivative is
$(\alpha-\rho x)^2/(2\delta)-1/4$. The left endpoint is already
covered since $F(1/2)$ is one quarter of the preceding bracket
at $x=1/2$. If the maximum is interior, its value is
$\alpha^3/(6\rho\delta)-\alpha/(4\rho)+\sqrt{\delta/2}/(6\rho)-1/24$.
The probe checks negativity by isolating the radical and squaring
positive quantities. This finishes the bound for every $m,h,T$.

The translations of $X$ and $Y$, and their inverses, preserve
$c+a+b\le H$, the weight bound and both jet caps. In translated
coordinates each scalar power therefore contributes an independent
copy of the corresponding local columns.
Finally the tilted comparison with weights $[H+1-t]_+$ is the
sum of the comparisons for total degree prefixes $0,\ldots,H$,
each intersected with any imposed cutoff. None has positive surplus.
The test cannot certify a better radius by spending additional
scalar height or by improving the residual count alone.

### Positive predecessors for this rank test

At one fewer error than each barrier take $m=10^{10}$ and
$h=3\,101\,020\,527$, $4\,553\,208\,515$, $5\,524\,746\,187$ and
$6\,613\,030\,655$, respectively. For the actual ordinate weight
$d$ and $w=mA$ let $z_b=w-(d-1)b$. The checker verifies $z_h>dm$.
All local columns are present. Summing the unrounded lower parabolas
gives a source count at least $S_*=\sum_{b=0}^h z_b(z_b+d)/(2d)$.
With $H=10^{20}$ and $\beta=\lfloor(w-1)/(d-1)\rfloor$ the checker
verifies $(H+1-\beta)S_* > (H+1)n C(m,h)$. This suffices for both
the ordinary and tilted rank tests. At any smaller error count the
same supports still satisfy the degree restriction. The local rank
was already unclipped and cannot increase. These large
predecessor parameters do not enter the finite MCA counts above.

## Replay

Run `python3 -B scripts/probes/probe_short_first_order.py`.
The [probe](../../../scripts/probes/probe_short_first_order.py) checks
the profile counts, both successor tests and the exact rational signs.
It cross-checks local clipping on small shapes.

The [Lean arithmetic checks](../../../ArkLib/Research/ProximityGap/Frontier/FirstOrderRankSigns.lean)
give a second proof of the strict signs. Write $P=n\rho$ and $D=n\delta$.
The two polynomials in `StrictSigns` are the quadratic bracket times
$3nD$ and $F$ times $24nD$. They are strictly negative on the respective
rational intervals $[0,1/2]$ and $[1/2,1]$, which include all retained
ratios $h/m$. The proof bounds each polynomial by a rational tangent
line and checks both endpoints. The `predecessors` theorem verifies
the closed-form margins at the preceding error counts with the slightly
larger degree charge $w/(d-1)$. The local rank formula, reduction for
unbounded multiplicities and application to ordinary MCA remain written.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FirstOrderRankSigns.lean
```
