# The entropy constant for simultaneous interpolation

Write $H(R)=-R\log R-(1-R)\log(1-R)$ with natural logarithms.
For fixed $0<R<1$ the **best agreement fraction** in the enlarged
local dimension test below is
$$
        R+\frac{H(R)}{\log s}
            +O_R\left(\frac{\log\log s}{(\log s)^2}\right)
        \qquad(s\longrightarrow\infty).
$$
Here $s$ is the highest derivative order. This determines a threshold
for producing a common equation by a specified test. It does not
determine the size of its solution set.

The motivation is [the count of simultaneous vanishing conditions
in Section 3 of *The abc conjecture*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L1039-L1188).
It separates a degree budget from an additional weighted budget.
On ordinary Taylor jets, averaging **the second budget itself**
produces a geometric random variable and a closed expression for
the cost of each degree. For a converse we use a field of our choice
and prescribe the jet at one extra point. No number-theoretic
assertion in the preprint is needed.

## The test

For a jet monomial $Y^\alpha$ in slots zero through $s$ let
$t=|\alpha|$, $w=\sum_i i\alpha_i$. For a finite set $\mathcal I$
of such monomials stable under deleting copies of $Y_0$, let
$R_m(\mathcal I)$ be the rank over $\mathbb Q$ of the substitution
$$
 X=T,\quad Y_0=TU_0,\quad Y_i=U_{i-1}+TU_i\quad(1\le i\le s)
$$
modulo $T^m$, on $X^xY^\alpha$ for all $x\ge0$, $\alpha\in\mathcal I$.
Only $0\le x<m$ matter. We take the infimum of $a\ge R$ for which
some positive integer $m$ and such $\mathcal I$ satisfy
$$
             \sum_{\mathcal I}(ma-Rt)_+ > R_m(\mathcal I).       \tag{1}
$$
For $R=D/n$, $a=A/n$ the left side times $n$ is the number of
coefficients of strict degree below $mA$ with weights $1,D,\ldots,D$.
Translation in $X,Y_0$ preserves the enlarged source and integral
rank cannot increase after reduction. Thus (1) forces a nonzero
common interpolant at all received words, on every injective grid.
This is the undiscounted test. Below we also treat finite-width
tests using weights $D-i$ on slot $i$.

## An upper bound by averaging the cap

Take $t\le v$, $w\le W$. In a block of fixed $t,y=w-x$, each output
$T^b U^\beta$ has $|\beta|=t$, $w(\beta)\le W$ and
$b=t+w(\beta)-y$. Fix an integer $j\ge0$. For $y>W-j$ count
columns. For $y\le W-j$ count rows with $b<m$, dropping $b\ge0$.
The resulting upper bound on the rank is
$$
 \sum_{t\le v,\ w\le W}
      ((j-W+w)_++(m-t+W-w-j)_+),                              \tag{2}
$$
summing over monomials. In fact the column interval is
$W-j<y\le w$ and the row interval is $t+w-m<y\le W-j$.

Choose $0<q<1$ and average the signed surplus using
$\Pr(W=h)=(1-q)q^h$. A monomial enters with probability $q^w$,
and conditional on entry, $E=W-w$ again has that geometric law.
Put
$$
 C_t=\sum_{|\alpha|=t}q^w=\prod_{i=1}^s\frac{1-q^{t+i}}{1-q^i},
 \qquad
 F(u)=\mathbb E(E-u)_+=
 \begin{cases}
 q^{u+1}/(1-q),&u\ge0,\\
 q/(1-q)-u,&u<0 .
 \end{cases}
$$
The product follows by partitioning the monomials according to
whether slot $s$ occurs, verifying the recurrence
$C_{t,s}=C_{t,s-1}+q^s C_{t-1,s}$ with both edge values one.
As $\mathbb E(j-E)_+=j+q(q^j-1)/(1-q)$, a sufficient condition is
$$
 \sum_{t=0}^v C_t
 \left(ma-Rt-j-\frac{q(q^j-1)}{1-q}-F(j+t-m)\right)>0 .         \tag{3}
$$
Indeed, this even counts negative source widths against the surplus.
All expectations converge and a positive average has a positive
summand for some cap.

Take $q=\exp(-1/s)$, $j=\lfloor-s\log(1-R)\rfloor$,
$J=\lfloor-s\log R\rfloor$, $m=v+j-J$, and
$$
           v=\lfloor s(\log s-\tfrac12\log\log s)\rfloor .
$$
Normalize the $C_t$ to a probability distribution. For $d=v-t$,
$$
 \Pr(d\ge i)\le\theta^i,\qquad
 \theta=\frac{1-q^v}{1-q^{v+s}},\qquad
 z=\frac{\theta}{1-\theta}=O(s/\sqrt{\log s}).
$$
This follows by comparing each $C_{t-1}/C_t=(1-q^t)/(1-q^{t+s})$
with $\theta$ and summing. At $t=v$ the expected local cost in
(3) is $j+O_R(1)$ because $q^j+q^J=1+O_R(1/s)$.
Upon decreasing $t$ by $d$, the extra cost after the source
credit $Rd$ is
$$
 F(J-d)-F(J)-Rd
 =\sum_{i=0}^{d-1}(\min(1,q^{J-i})-R).
$$
Writing $u=q^{-1}-1$, its expectation is at most
$$
 (q^J-R)z+q^J\frac{uz^2}{1-uz}=O_R(s/\log s).
$$
Indeed sum $\theta^{i+1}(q^J(1+u)^i-R)$ over $i\ge0$.
The denominator is positive for large $s$. Thus for $a=R+\delta$
it suffices that
$$
 m\delta > (1-R)j+RJ+O_R(s/\log s)
               =sH(R)+O_R(s/\log s).
$$
In particular a sufficient slack is at most
$H(R)/\log s+(\tfrac12 H(R)\log\log s+O_R(1))/(\log s)^2$.
For every fixed $\epsilon>0$ and sufficiently small $\delta>0$
one can take $s=\lceil\exp((H(R)+\epsilon)/\delta)\rceil$.
This improves the leading sufficient coefficient
$R\log(40/(9R))$ in the [partition gate](../../../ArkLib/Data/CodingTheory/HiddenDerivative/Parameters/RatePartition/Gate.lean),
since $-(1-R)\log(1-R)\le R<R\log(40/9)$. The comparison is only
about interpolation.

At $R=1/2$, take $s=2^h$, $q=2^{-1/s}$, $m=v=(h-4)s$ and
$j=J=s$. Now $z=2^{h-3}-2$, $q^J=1/2$, $u\le1/s$ by convexity of
$2^x$ on $[0,1]$. The sufficient inequality becomes
$\delta>(s+z^2/(2(s-z)))/m$. For $h=16,20,26$, respectively,
the slacks $0.084077,0.063059,0.045861$ suffice.

## A received word with many different jets

Take a test field of size $Q>N$, any $N$ distinct grid points, and
one off-grid point $c$. Suppose $0\le s<D<A<B\le N$. We claim that
if
$$
 \binom NB\ge Q^{B-D+s},\qquad
              18A(B-D+s)<Q(D-s)(B-A),                           \tag{4}
$$
there is a single received word admitting **no** nonzero simultaneous
contact polynomial of order $m$ with discounted degree strictly
below $mA$, for **any** positive integer $m$.

Fix a tuple $z$ of $s+1$ field elements as the Hasse jet at $c$.
The degree-$\le D$ polynomials with that jet form a translate of
$(X-c)^{s+1}\mathbb F_Q[X]_{<D-s}$. For a uniform received word
let $X_z$ count members with exactly $B$ hits. The
[exact-support second moment](list-volume-obstruction.md) gives
$$
 \mu=\binom NB Q^{-(B-D+s)},\qquad
 \mathbb EX_z=\mu(1-1/Q)^{N-B},\qquad
 \mathbb EX_z^2\le\mu+\mu^2 .
$$
Indeed two different messages in the translate have fewer than
$D-s$ common hits. At intersection size $i<D-s$, the number of
ordered pairs obeying the common evaluations is $Q^{2(D-s)-i}$
before requiring distinctness. For given two hit sets, meeting the
specified received values has probability $Q^{-(2B-i)}$.
Each polynomial has a unique exact hit set. The diagonal costs
at most $\mu$. Since $\mu\ge1$ and $(1-1/Q)^{N-B}>1/3$,
Cauchy–Schwarz gives $\Pr(X_z>0)>1/18$. Averaging in $z$ gives
one word realizing more than $Q^{s+1}/18$ distinct jets.
[JetDensity.lean](../../../ArkLib/Research/ProximityGap/Frontier/JetDensity.lean)
checks this averaging step given the two moment bounds.

Suppose $P$ is a nonzero interpolant for this word. For every such
message $f$, over $\mathbb F_Q(X)$ the polynomial in the jet variables
has multiplicity at least
$$
                \ell=1+\left\lfloor\frac{m(B-A)}{B-D+s}\right\rfloor
$$
at $j_s f$. To prove this, take $0\le h<\ell$ and descend on the
index sum $w(\alpha)$ among $|\alpha|=h$. At a hit $a$, specialize
the free slots to the Hasse jets of $(f(X)-f(a))/(X-a)$ at $X=a+T$.
Now take the coefficient of a formal increment of multi-index
$\alpha$ in the free slots. Each increment can enter its own slot
with factor $T$, or the next slot with factor one. Only the former
choice throughout produces $T^h P^{[\alpha]}(X,j_sf)$.
Every other term uses a jet partial of higher index sum at the
same total order, hence vanishes by descent. The coefficient is
divisible by $T^m$. Consequently $P^{[\alpha]}(X,j_sf)$ has at least
$m-h$ zeros with multiplicity at each hit, and degree strictly
below $mA-h(D-s)\le(m-h)B$. It is zero identically. This argument
uses no division by a factorial.

Divide out common polynomial content in $X$ after these identities.
At $X=c$ the primitive polynomial remains nonzero and has total jet
degree $v<mA/(D-s)$. Its multiplicity is at least $\ell$ at every
realized tuple. The sum of multiplicities on $\mathbb F_Q^{s+1}$
is at most $vQ^s$. For the latter inequality, induct on the number of
variables using the leading coefficient in the last variable.
At each base tuple of multiplicity $b$ for that coefficient, take
a nonvanishing base partial of order $b$. The resulting univariate
polynomial has the original last degree and each original
multiplicity is bounded by $b$ plus its multiplicity on that line.
Summation gives the bound. Thus $1/18<v/(Q\ell)$, in contradiction
with (4).

## Converse for the normalized test

If (1) holds, set
$$
 N=\lceil s(\log s)^2\rceil,\quad D=\lfloor RN\rfloor,\quad
 A=\lceil aN\rceil,\quad B=A+1.
$$
Take a power of two $Q$ in $(N,2N]$. Each undiscounted width is
at least $N(ma-Rt)_+$ after truncation. As the local substitution
matrix has integer entries, (1) would give an interpolant for every
received word, in particular the one above. For $\delta=a-R$
of order $O(1/\log s)$ the binomial mode estimate gives
$$
 \frac{\log\mu}{N}\ge
 H(B/N)-\frac{\log(N+1)}N-\frac{B-D+s}{N}\log Q
 \ge H(R)-\delta(\log s+2\log\log s)-O_R(1/\log s).
$$
Here $\binom NB\ge\exp(N H(B/N))/(N+1)$ since $B$ is a mode
of the binomial law with parameter $B/N$. The second inequality in
(4) holds for large $s$ since the ratio of its sides is
$O_R(1/\log s)$. It follows that the infimum of the slack in (1)
is at least
$$
 \frac{H(R)}{\log s}
 -\frac{2H(R)\log\log s+O_R(1)}{(\log s)^2},
$$
proving the stated asymptotic together with the upper bound.

## Finite consequences

At $n=2^{30}$ and $D=k-1$, take $B=A+1$. The counts $A$ below are
one agreement above the [construction counts](grand-list-experiments.md),
using the stronger BLS-specific half-rate construction.

| Rate | $A$ | Test field $Q=n+3$ through order | Smooth test field $Q=3n+1$ through order |
|---|---:|---:|---:|
| 1/2 | 549453955 | 23194164 | 21398831 |
| 1/4 | 278921216 | 19091976 | 17607738 |
| 1/8 | 142606336 | 11837154 | 10822206 |
| 1/16 | 71303168 | 8417401 | 7784534 |

For each indicated order (4) holds. For this table use the sharper
binomial mode bound $3/(4(2\sqrt n+1))$ in place of $1/(n+1)$.
The variance is at most $n/4$, so Chebyshev puts at least $3/4$ of
the mass within $\sqrt n$ of the mode. Both tests only get easier at
smaller orders. For the first column this rules out **any** rational
origin-rank dimension test using a translation-stable source under
the discounted cutoff, even with the actual upper coefficient powers
retained. Passing such a test would supply an interpolant on this
test field. In the smooth column $5^3$ has order $n$ modulo $3n+1$.
Lift that grid to complex roots of unity and the received symbols
to integers. A full column rank minor for each $m$ remains nonzero
under this lift. The same lifted word therefore obstructs even a
joint interpolation argument for that characteristic-zero grid.
A nonzero minor can vanish again at a different prime. These examples
do not construct a bad list over a sponsor field.

[Exact checks](../../../scripts/probes/entropy_jets.py) verify the
prime and root claims, use a rational tail bound for the logarithm
series at $(x-1)/(x+1)$ after dyadic rescaling, and compare (3) with
direct cap averaging in 320 small examples.

    python3 -B scripts/probes/entropy_jets.py

## Changing length while keeping finite coefficient widths

Here is a stronger obstruction, including **all orders through $D$**
when the mean derivative weight is bounded. Use the same $n,D,A$ as
in the preceding table. Take $0\le s\le D$, a finite monomial support
stable under deleting $Y_0$, and coefficient widths
$$
             u_\alpha=L-Dt+\epsilon w,\qquad
             L\le mA,\qquad \epsilon\in\{0,1\}.
$$
Keep just positive widths and allow powers $0\le x<u_\alpha$.
Let $R_0$ be the actual rational origin rank. Call the monomial
thick if $u_\alpha\ge m$. The proposed test is
$\sum u_\alpha>nR_0$.

### A minor along the value exponent

Write the substitution in the coordinates $Y_1,\ldots,Y_s,U_s$,
an invertible triangular change over $\mathbb Q[T]/(T^m)$. Then
$$
 Y_0=\sum_{i=1}^s(-1)^{i-1}T^iY_i+(-1)^sT^{s+1}U_s.
$$
Group by the exponent $a$ of $Y_0$. The highest possible exponent
of $U_s$ is $a$. At that exponent the distinct columns that survive
are distinct monomials up to sign, with $T$-exponent $x+(s+1)a$.
Thus
$$
 R_0\ge\sum_\alpha\min(u_\alpha,(m-(s+1)a)_+).
$$
Fix all positive-slot exponents. The occurring $a$ form an initial
interval, and the widths decrease by $D$ per step. If there are $z$
thick monomials in this interval, the thin monomial at $z+i$ has
width at most $m-Di$. When $s<D$, the minor at $a=i$ therefore
pays its full width. When $s=D$, use $a=\lfloor i/2\rfloor$ since
$(D+1)\lfloor i/2\rfloor\le Di$. This uses each term at most twice.
The sum of all thin widths is at most $cR_0$, with $c=1$ for $s<D$
and $c=2$ otherwise. This needs no closure hypothesis on the
positive slots.
[JetThin.lean](../../../ArkLib/Research/ProximityGap/Frontier/JetThin.lean)
checks both sums given the widths. The rank minor, field transfer
and analytic comparisons are written arguments.

### Transferring just the thick monomials

Success now implies a **nonempty** thick set with total width
greater than $(n-c)R_0$. On this set suppose the mean of $\epsilon w$
is at most $mH$. For an integer $\lambda>1$ set
$$
 N=\lambda(n-c),\qquad D'=\lambda D,\qquad
 A'=\lambda A+(\lambda-1)H.
$$
At length $N$, the new discounted widths $mA'-D't+w$ dominate
$\lambda u_\alpha$ **in sum**, since before positive truncation
their differences are at least
$(\lambda-1)(mH-\epsilon w)$. Thus the new source has more than
$NR_0$ coefficients. The thick set is still closed under deleting
$Y_0$. Its enlarged rank is at most $R_0$ since it already had
every power through $m-1$. Hence we have forced a common interpolant
on every word at the new parameters.

With the following choices, (4) at $D',A',B=A'+1$ rules this out.
The first group uses $c=2$ and the worst $s=D$ throughout, with
the same weaker $c=2$ valid at all smaller orders. In particular
**the undiscounted test fails at every order $s\le D$**, for every
$m$ and every allowed support.

| Rate | $\lambda$ | $Q$ | Excluded through mean $\epsilon w/m$ |
|---|---:|---:|---:|
| 1/2 | 515 | 552977038333 | 13879170 |
| 1/4 | 286 | 307090161107 | 12345152 |
| 1/8 | 199 | 213674622587 | 7634712 |
| 1/16 | 147 | 157840048169 | 6180618 |

Suppose instead that the thick set is stable under replacing any
factor by a lower slot of the same total degree. For each pair
$i<s-i$, swapping exponents injects the monomials heavier on
$s-i$ into those heavier on $i$, preserving the size of the
imbalance. Thus the mean weight $\bar w$ is at most $s\bar t/2$.
Also $D\bar t\le mA+\bar w$, so $\bar w/m\le As/(2D-s)$.
Using $c=1$ gives the following additional exclusions for such
sets, without an independent weight cap. Both the required mean
bound and the left-to-right ratios in (4) improve at smaller $s$.

| Rate | $\lambda$ | $Q$ | Through order $s$ | $H=\lceil As/(2D-s)\rceil$ |
|---|---:|---:|---:|---:|
| 1/2 | 12 | 12884901877 | 34028784 | 17983087 |
| 1/4 | 12 | 12884901877 | 28246115 | 15489691 |
| 1/8 | 10 | 10737418247 | 17224146 | 9777715 |
| 1/16 | 12 | 12884901877 | 12606630 | 7391535 |

These exclusions address what can be guaranteed by summing local
ranks. They leave open joint constraints in the sponsor field,
tests adapted to the actual list and the number of trajectories
on any equation produced by other means.
