# How many observations determine a message?

Take any received pair on the BLS grid of size $n=2^{30}$. Write
$m=2^{22}$, $k=128m$, $n=256m$ and work over the algebraic closure $K$.
Suppose more than
$$
 B=154095187621958656428822154526901524485
$$
distinct bad challenges $t_i$ each have a witnessing message $f_i$
with at least $132m$ agreements. Choose any such **badness witness**
at each label. Its full agreement set must admit no joint explanation
of the two received rows by polynomials of degree below $k$.
This requirement applies to every presentation below. Consider the space
$$
 V=\left\{\sum_i a_i f_i:\ \sum_i a_i=\sum_i a_i t_i=0\right\},
 \qquad \mathcal L=K(f/g:f,g\in V,\ g\ne0).
$$

**Theorem.** The field $\mathcal L$ contains a nonconstant function.
Its index $d=[K(X):\mathcal L]$ satisfies
$$
                d<8m/5\quad\text{or}\quad d=2m .
$$
In the second case it is one of the fields
$$
 K(X^{2m}),\qquad K(X^m+cX^{-m})\qquad(c\in\mu_{256}).
$$
There is no hypothesis on the agreement sets. Even the common divisor of
all the polynomials in $V$ may be arbitrarily large within the degree bound.

This is a written inverse theorem with a
[rational arithmetic certificate](../../../scripts/probes/probe_mca_sampling_capacity.py).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaSamplingCapacity.lean)
checks two sample counting inequalities. The geometry, analytic bounds
on the generating functions and passage to the theorem are external.
An index of one is possible in the first alternative. The theorem
does not determine the Grand MCA threshold.

## Why look at the messages?

The [counterexample with an exceptional challenge](mca-recovering-quotients.md)
shows what can go wrong if we mark agreements first. Even the zero
message can admit a huge choice of marks. With sufficiently irregular
marks one can get a completely different answer to the question of
which grid points play the same role.

Instead subtract the affine interpolant $F+tU$ through any two
messages. The residuals $f_i-F-t_iU$ span exactly $V$. Thus $V$
is independent of those two choices. Its projective evaluation at
$x$ records how all the messages can vary at that site, after removing
the effect of the challenge itself. Two sites with proportional
evaluations represent the same observation up to scale. They may
still disagree about what the observed value should be.

If $V$ is zero the messages lie on a single affine line. If $\mathcal L$
is constant and $V$ is nonzero, all residuals are scalar multiples of
one polynomial $H$. One agreement away from the zeros of $H$ determines
that scalar as an affine function of $t$. Some such agreement exists
by degree. These cases cost at most $n$ affine lines in all.

A line of messages $F+tU$ carries at most $n-k=2^{29}$ bad labels.
Let $J$ count sites at which the agreement is an identity in $t$.
Each other site supplies at most one label. For $J\ge k$, badness
requires at least one of these other sites. For $J<k$ the bound is
$(n-J)/(132m-J)\le32$. This excludes both constant cases.

Now Lüroth gives $\mathcal L=K(P/Q)$ for coprime homogeneous forms
of degree $d$. Homogenize the residuals in degree $k-1$ and remove
their common divisor $H$. The projective map they define factors
through $\phi=P/Q$. Indeed its coordinates on each affine chart
belong to the ratio field, and a rational map from the smooth
projective target line to projective space extends everywhere.
Write the outer map by forms of common degree $r$ having no common
zero. Their pullbacks also have no common zero. Two such presentations
of the same map differ by a constant, as their ratio has neither
zeros nor poles. Thus in affine coordinates
$$
 f_i=F+t_iU+H Q^r q_i(P/Q),\qquad
 \deg q_i\le r,\qquad rd+\deg_{\rm hom} H=k-1.                     \tag{1}
$$

This is the reason to count samples. A message can have hundreds of
millions of agreements yet only need $r+1$ distinct observations.
Counting choices of the entire agreement set would charge the same
message repeatedly. To cancel this multiplicity we give **every**
sample that determines it a weight and prove a lower bound on the
sum of those weights for each message. A related collision count
controls the sum over all available samples, even ones no label uses.

## A version allowing the map to vary

The proof works over any prime field of order at least $2^{254}$
with the indicated grid. The comparison uses the displayed numerical
budget. Allow the following more general model throughout the count.
Use a smooth irreducible projective curve $C$ and a nonconstant
function $t$ on it. For each label choose a point $c_i$ above $t_i$.
Allow $F+tU$ in (1) to be replaced by a polynomial $F_c$ of degree
below $k$, and $H,P,Q$ to vary with $c$. Require the coefficients of
all four polynomials and $t$ to have poles bounded by one effective
divisor of degree $\Delta\le 2^{17}$ away from the chosen points.
Require a reduced degree-$d$ presentation generically and at those
points, $H_{c_i}\ne0$ and $\deg H+rd<k$. The $q_i$ are independent
choices. The original problem (1) uses the parameter line with
$\Delta=1$. We may take $r\ge1$ as the scalar case uses only one
observation and the same determinant count below.

For $d\ge8m/5$, exceeding $B$ forces $d=2m$ and a fixed one of the
two displayed quotient fields, up to projectivity on the target.
Here and below, fixed means fixed on a dense open part of the curve.
The projective class of a degree-$d$ presentation is its two-dimensional
span of coefficient vectors. A generically constant span remains so
at every chosen point by the vanishing of minors. Hence a fixed map
can be used at all these points by changing the outer forms.
When the map varies, use a constant target chart avoiding all grid
poles both generically and at every chosen point. This is possible
over the infinite field $K$.

### Count response classes, including their values

Put
$$
 s=n/d,\qquad R=r+1,\qquad b=k-rd,\qquad
 S=(n-b)/d=r+s/2,\qquad \ell=(132m-b)/d=r+s/64 .
$$
Delete exactly $b$ grid sites including all generic zeros of $H$.
Partition the remaining sites by equality of the following pairs over
$K(C)$,
$$
       \left(Y_x,Z_x\right)=
       \left(\phi(x),\frac{u(x)+tv(x)-F_c(x)}{H_c(x)Q_c(x)^r}\right).
$$
Write $w_j$ for the size of class $j$ divided by $d$.
Then $0<w_j\le1$ and $\sum w_j=S$. We shall bound $E=\sum w_j^2$.
A label hits a class when $q_i(Y_x)=Z_x$ after specialization.

Drop labels where a remaining denominator vanishes or a pair of
distinct generic values of either coordinate coincides. There are
fewer than $2^{91}$ such labels. A nonidentity of two fractions has
at most the degree of its cleared pole divisor in zeros, and
$$
       [2n+(2r+4)\tbinom n2]\Delta<2^{91},\qquad R\le80 .
$$
Every remaining label hits classes of total weight at least $\ell$,
with distinct first coordinates. In particular any $R$ hit classes
determine the entire polynomial $q_i$ at its parameter point.

### What a sample costs

A given $R$-subset of classes is hit by at most $N$ labels, where
$$
 N=2^{29}\quad\text{for fixed maps},\qquad
 N=2^{35}\quad\text{in general}.                                  \tag{2}
$$
For a subset occurring even once the interpolation determinant is
nonzero over $K(C)$ and at all its occurrences. Its columns at a
site $x$ are $H_c(x)P_c(x)^jQ_c(x)^{r-j}$, $0\le j\le r$.
Solve the interpolation equations over the function field. Each
additional agreement is the vanishing of a bordered determinant,
adding the column $u(x)+tv(x)-F_c(x)$. Its pole degree is at most
$(R^2+1)\Delta$, or $(R+1)\Delta$ for a fixed map.

If at least $k$ agreements are identities, the resulting message
is affine in $t$ by interpolation on those sites, giving the affine
line bound. Otherwise the earlier nonidentity count costs at most
32 times the pole degree. This proves (2). It also applies for $r=0$
by using single sites outside the generic zeros of $H$ and dropping
specializations making $H$ vanish there. No map coefficients are
needed in that case.

For $d\ge3m$ one can finish immediately. Choose sites uniformly
without replacement of their first coordinates. After $j$ successes
at most $b+jd$ sites are excluded. The probability of hitting again
is at least $(132m-b-jd)/(n-b-jd)$. Consequently, counting successful
labels in expectation gives
$$
 M\le 2^{91}+2^{35}\prod_{i=0}^{42}\frac{128+3i}{4+3i}<2^{115}.
$$
Here $r\le42$ and each factor with positive $i$ decreases with $d$.


## The collision bound

Henceforth $8m/5\le d<3m$. For a fixed $\phi$, let $g$ count its
grid-preserving deck transformations of the forms $x\mapsto ax$
and $x\mapsto a/x$. This group has dyadic order dividing $d$.
Writing $q=g/d$, the [rectangular Wronskian estimate](mca-fiber-compression.md#how-much-of-the-grid-can-lie-in-nearly-full-fibers)
with side lengths four gives
$$
                 E\le s(1+2q)/3+23(1-q)^2.                        \tag{3}
$$
Indeed the sum of squared cell sizes counts ordered grid pairs.
Each independent component of $\phi(x)=\phi(y)$ with bidegree
$(a,a)$ contributes at most $na/3+23a^2$. The descended coordinate
degrees are at least $n/a>4$ and $8na<p$. Dependent graphs outside
the group contribute nothing, so the sum of the independent degrees
is **at most** $d-g$. Singularities and ramification can only increase
the count on the normalizations. No hypothesis on how completely
the grid occupies a fiber is needed here.

For a genuinely moving map choose two inequivalent generic specializations
over a common field extension. Every generic class gives equal first
coordinates for both. The [common correspondence argument](mca-moving-fibers.md#a-competing-map-must-lose-collisions)
bounds these pairs by those from a common quotient of degree $h$
plus $2(d-h)^2$, where $h$ is a proper divisor of $d$. For $d\ge2m$
this gives $E\le s/2+2\le66$. For $d<2m$ and $h\le d/3$ it gives
$E\le160/3+2<56$. In the remaining case $h=d/2\in[4m/5,m)$ the
common quotient has grid deck order at most $m/8$ by divisibility.
Applying (3) to the common part gives
$$
 E\le80\left(\frac13+\frac23\frac5{32}+\frac{23}{256}\right)+\frac12<56.
$$

The following table includes the bounds obtained from (3).
At fixed dyadic $g$, on writing $D=d/m$, the expression in (3)
is a quadratic in $1/D$. Its two nonconstant coefficients are
positive for the $g$ to be tested, all at most $m$.
Thus only the first allowed multiple of each $g$ needs checking.

| Case | Range of $s$ used | Upper bound on $r$ | Upper bound on $E$ | Charge per sample |
|---|---:|---:|---:|---:|
| Fixed, $8/5\le D<13/8$ | $[128,160]$ | 79 | 77 | $2^{29}$ |
| Fixed, $13/8\le D<2$ | $[128,157.54]$ | 78 | 80.2 | $2^{29}$ |
| Moving, $8/5\le D<2$ | $[128,160]$ | 79 | 56 | $2^{35}$ |
| $2<D<3$, or moving with $D=2$ | $[85,128]$ | 63 | 66 | $2^{35}$ |
| Fixed, $D=2$, $g<d$ | $[128,128]$ | 63 | 95 | $2^{29}$ |

## Which weights to use?

Let $J_i$ denote the classes hit by label $i$. For every list of
positive weights $b_j$, summing (2) over $R$-subsets gives
$$
 \sum_i e_R(b_j:j\in J_i)\le N e_R(b_j:j\text{ arbitrary}),          \tag{4}
$$
where $e_R$ is the elementary symmetric polynomial. From now on
the sum on the left omits the discarded labels.

One answer is given by the binary
[Z-channel capacity formula](https://en.wikipedia.org/wiki/Z-channel_%28information_theory%29).
Put $z_j=Rw_j/\ell<1$ and $b_j=z_j(1-z_j)^{(1-z_j)/z_j}$.
For $0\le u\le z_j$ we have $x^u\le1+b_jx$ on $x\ge0$.
At $u=z_j$ this is weighted AM–GM with terms
$1/(1-z_j)$ and $b_jx/z_j$. For the other exponents use convexity
in $u$. Each $J_i$ has $\sum_{J_i}z_j\ge R$. Reduce the exponents
proportionally until their sum is $R$. Multiplication gives
$$
                 \prod_{J_i}(1+b_j x)\ge x^R .
$$
The capacity inequality proved in Lean yields
$e_R(b_j:j\in J_i)\ge R^R/(R!e^R)$. In particular one can use a
single evaluation at $\alpha>0$ on the right side of (4) to obtain
$$
 M\le2^{91}+
 N\frac{R!e^R}{R^R\alpha^R}\prod_j(1+\alpha b_j).                  \tag{5}
$$

For clarity, the coefficient estimate is a version of the
[capacity argument of Gurvits](https://arxiv.org/abs/math/0510452).
For a split real polynomial $p$ positive on the nonnegative axis,
of positive degree, all its roots are negative. Hence
$$
 p(x+y)\le p(x)\exp(yp'(x)/p(x))\qquad(x,y\ge0)
$$
by multiplying $1+v\le e^v$ over the roots. Choose $y=p(x)/p'(x)$.
If $p(t)\ge a(t/R)^R$, AM–GM gives
$p(x+y)\ge ay(x/(R-1))^{R-1}$, with the last power interpreted as 1
for $R=1$. This proves the same lower bound for $p'$ with $R$ reduced
by one and $a$ divided by $e$. Rolle's theorem preserves real roots.
Iterating from $a=R^R$ gives the coefficient bound. The use of
these weights for partial observations and the connection to the
grid collision estimate are the parts specific to this problem.

### A stronger count by integrating over the observation time

A single weight for each class loses information. If a label hits
many small classes it takes a different amount of time to see $R$
of them than when it hits few large ones. Let a class of weight $w$
be observed at rate $w$, independently. The probability that we have
seen it at time $x$ is $1-e^{-wx}$. The odds are $e^{wx}-1$. We
can integrate over **all** times, so each label gets credit at its
own time scale.

Here is the exact argument without any probabilistic assumptions.
For $|A|\le R$, set
$$
 p_A=\int_0^\infty e^{-\ell x}\prod_{j\in A}(e^{w_j x}-1)\,dx,
 \qquad T_A=\sum_{j\in A}w_j .
$$
Since $\ell>R$ the integrals converge. We have $\ell p_\varnothing=1$,
and integration by parts gives
$$
             (\ell-T_A)p_A=\sum_{j\in A}w_jp_{A\setminus\{j\}}
             \qquad(A\ne\varnothing).
$$
Sum over $A\subseteq J_i$ of size $a+1$. The right side is
$\sum_{|U|=a,\,U\subseteq J_i}(T_{J_i}-T_U)p_U$.
Since $T_{J_i}\ge\ell$, induction from the empty set gives
$$
  1\le\sum_{A\subseteq J_i,\ |A|=R}(\ell-T_A)p_A
     \le\ell\sum_{A\subseteq J_i,\ |A|=R}p_A .
$$
This is the recurrence used in the Lean theorems `flow` and
`integrated`. Double counting now gives
$$
 M\le2^{91}+N\int_0^\infty
           \ell e^{-\ell x}e_R((e^{xw_j}-1)_j)\,dx.                 \tag{6}
$$
The gain is large enough to handle the whole table with room to
spare. This argument only needs the total weight, the second moment
and the upper bound of one on each individual weight.


## Certifying the integral

Use natural logarithms. Fix $[a,b]\subset[0,4]$ and a tilt
$0<\tau\le1$. Write $F(v)=\log(1-\tau+\tau e^v)$ and
$$
 J(x)=
 \begin{cases}
 F(x)-\tau x,& e^b\tau^2\le(1-\tau)^2,\\
 x^2/8,&\text{otherwise}.
 \end{cases}
$$
Then $F(xw)\le\tau xw+w^2J(x)$ on this interval for $0\le w\le1$.
The universal bound follows from $F''\le1/4$. For the sharper case
the derivative of $(F(x)-\tau x)/x^2$ has the sign of
$\int_0^x(2v-x)F''(v)\,dv$. The density $F''$ is symmetric and
decreases with distance from $\log((1-\tau)/\tau)$. This center
lies at or to the right of $x/2$. Pairing $v$ with $x-v$ proves
the sign is nonnegative.

Set $v_j=\tau(e^{xw_j}-1)$. Take independent Bernoulli variables of
odds $v_j$. If their sum is $Z$, coefficient extraction gives
$$
 e_R((e^{xw_j}-1)_j)=
 \tau^{-R}\exp\left(\sum_j F(xw_j)\right)\Pr(Z=R).
$$
For total variance $V>0$, every point probability is at most
$\sqrt{\pi/(8V)}$. Indeed the squared modulus of the characteristic
function is
$\prod_j(1-4v_j\sin^2(\theta/2)/(1+v_j)^2)$.
Bound the product by the exponential of the negative sum of the
subtracted terms. In Fourier inversion on $[-\pi,\pi]$ use
$\sin(|\theta|/2)\ge|\theta|/\pi$ and extend the resulting Gaussian
integral to the whole line.

Let $f(v)=v/(1+v)^2$ and $v_*=\min(f(\tau a),f(\tau(e^b-1)))$.
Convexity of the exponential gives
$\tau a w_j\le v_j\le\tau(e^b-1)w_j$. Since $f$ has a single
maximum and $f(wv)\ge wf(v)$, we have $V\ge Sv_*$.
For table endpoints $s_0,s_1,r_1,E_1$ we can therefore use
$$
 \ell\Pr(Z=R)\le
 K_*=\min\left(r_1+s_1/64,\quad
    \frac{627}{1000}\frac{33}{64}\sqrt{s_1/v_*}\right).
$$
Use just the first bound if $v_*=0$. This uses
$\ell/\sqrt{S}\le(33/64)\sqrt s$, by increasing $r$ to $s/2$.

Combining gives an upper bound $K_* e^{U(x)}$ on the integrand in (6),
where
$$
 U(x)=\max_{s\in\{s_0,s_1\}}sx(\tau/2-1/64)+E_1J(x)-\log\tau
     +r_1\max(0,-\log\tau-(1-\tau)x).
$$
This function is convex on $[a,b]$. The certificate uses the larger of
the endpoint values on each interval of length $1/100$. It takes the
best of a few rational tilts independently per interval. Beyond 4
the logarithmic derivative of each positive summand of the integrand
is at most $R/(1-e^{-x})-\ell$, since
$w/(1-e^{-xw})\le1/(1-e^{-x})$. Integration shows that the remaining
integral costs at most the bound at 4 times
$$
             (1-e^{-4})^{-r_1-1}/(s_0/64-1).
$$

The [verifier](../../../scripts/probes/probe_mca_sampling_capacity.py)
uses $e^x\le(1-x/2^{40})^{-2^{40}}$ with upward dyadic rounding.
For a fractional power between 0 and 1 it uses the secant in the
exponent. In the sharper case, $e^{J(x)}$ is bounded by multiplying
the upper bounds for $1+\tau(e^x-1)$ and $e^{-\tau x}$.
The integer comparisons in the five table rows include the cost of
the discarded labels. The respective logarithms to base two, rounded
up to two decimals, are **126.52, 126.71, 125.97, 115.36, 126.55**.
The budget exceeds $2^{126.85}$.

## The surviving case

The five comparisons leave only $d=2m$, a fixed map and $g=d$.
The grid-preserving group is cyclic or dihedral, giving the fields
stated at the start. Even here, the last row of the table applies if
$E\le95$. So a surviving family must have $E>95$. This has a direct
meaning. For each first coordinate keep only the largest response
class. The sum of the squared normalized class sizes over that
coordinate is at most its largest normalized size, because their
sizes sum to at most one. Thus on **more than $95d$ sites** the
normalized received responses agree with a single function of the
quotient coordinate. In (1) this is true simultaneously for the
constant and linear coefficients in $t$. It is one common set of
sites, independent of the challenges.

The known [eighth-root attack](mca-phase-collisions.md) works on a
finer quotient of degree $m$. The theorem does not exclude finer
partitions, a birational map, or an overrun on one of the surviving
degree-$2m$ quotients. What it does exclude is the possibility of
evading the restriction on larger quotients merely by agreeing on
parts of many fibers. The next obstruction is to the **existence**
of a useful common quotient or of a large subfamily sharing one.
