# Counting Taylor coefficients with simultaneous degree limits

Fix $n=2^{30}$, any injective grid over a prime field $p\ge P_{\rm BLS}$
and any positive interleaving width. The following are lower bounds
on the first number of errors at which a closed ball can contain more
than $\lfloor p/2^{128}\rfloor$ codewords.

| Rate | Required hits $A$ | First failure at least | Gain over [hit and miss counts](hit-miss-contact.md) |
|---|---:|---:|---:|
| 1/2 | 724,501,697 | 349,240,128 | 136,204 |
| 1/4 | 476,187,979 | 597,553,846 | 231,514 |
| 1/8 | 313,671,439 | 760,070,386 | 151,576 |
| 1/16 | 207,687,292 | 866,054,533 | 192,526 |

This is a written argument with an [integer and rational verifier](../../../scripts/probes/fourth_order_lists/filtered_incidence.py).
The [frequency lemmas](../../../ArkLib/Research/ProximityGap/Frontier/HitFrequency.lean)
prove the pair-count and centered inequalities in Lean. The results
still leave a [gap to the first known failing lists](grand-list-experiments.md#what-still-needs-a-proof).

## Why change the degree count?

The [previous proof](separate-degrees.md) tracked both total degree
and derivative weight through a Taylor recurrence. At the moment of
counting points, it put the initial value and the remaining derivatives
in separate projective spaces. That gave the entire degree allowance
to the initial value even in terms already containing high powers of
the derivatives. Those powers consume some of the same allowance.
I wanted to count only monomials that the recurrence can actually use.

There are two traps in doing this directly. The number of lattice
points need not be polynomial in the dilation parameter. Subtracting
two estimates with uncontrolled lower-order terms can lose the entire
claimed bound. Also a common upper limit on degrees cannot freely
replace the degree of an actual equation inside an inclusion-exclusion
formula. We use a sum over dilations for proper cuts, and calculate the
leading coefficients for the two initial equations by a rational
generating function. Each factor is charged at its own degrees.

This use of simultaneous constraints in the order-four counting argument
is the proposed change to the method in this repository. The underlying
ideas of intersection indices and lattice counting are well established.
See [Kaveh and Khovanskii](https://arxiv.org/abs/0812.0433) and
[Sam and Woods](https://arxiv.org/abs/0904.0679) for related theory.
There is no claim of priority for these methods.

## A degree for the prefix argument

Over the algebraic closure of the Taylor coefficient field let $F_{a,b}$
be spanned by monomials in $c_0,\ldots,c_j$ of total degree at most $a$
and weight at most $b$, where $c_i$ has weight $i$. For positive integers
$D,W$ put $F_r=F_{rD,rW}$. For a closed affine variety $X$ of dimension
$s$ let $H_X(r)$ be the dimension of the image of $F_r$ in its coordinate
ring. Define
$$
                  e(X)=s!\lim_{r\to\infty} H_X(r)/r^s .
$$

Here are details justifying this definition. The exponent vectors
$(r,\alpha)$ form the integral points of a rational polyhedral cone.
Take integral generators of its rays. Subtracting integer parts of
nonnegative real coefficients on those generators leaves an integral
vector in a bounded region, so finitely many additional generators suffice.
The graded algebra $\bigoplus F_r T^r$ and its image on $X$ are therefore
finitely generated. Hilbert–Serre gives an eventual quasi-polynomial
for $H_X$. Its growth order is $r^s$ by comparison with ordinary degree
through $\lfloor r\min(D,W/j)\rfloor$ and $rD$. Monotonicity compares
consecutive residue classes, cyclically, so all leading coefficients
coincide. For finite reduced sets the limit is their cardinality.
For a union of pure dimension $s$, the leading coefficient is additive
on the irreducible components. Restriction gives the upper bound. For
the lower bound multiply on each component by a polynomial vanishing
on all the others and nonzero on that component. These images are
independent, at the cost of shifting the filtration by a fixed constant.

For $X$ irreducible and $f\in F_m$ nonzero on its generic point, each
component of a nonempty cut has dimension $s-1$. Multiplication by $f$
is injective in the coordinate ring and gives
$$
       H_{X\cap V(f)}(r)\le H_X(r)-H_X(r-m),
$$
where negative arguments have value zero. Sum through $r=R$.
Only the last $m$ terms on the right survive. Dividing by $R^s/s!$
and taking limits proves $e(X\cap V(f))\le m e(X)$. Discarding components
outside the chosen open set can only decrease the bound.

Now use the [pinned incidence argument](pinned-incidence.md#the-incidence-lemma).
If a family has $a$ common hits, a new evaluation is affine linear in
the first $k-a$ Taylor coefficients. The charts below express its
cleared numerator in $F_{k-a}$. Each proper cut costs at most $k-a$
and the incidence multiplier is $(n-a)/(A-a)$. Since their product is
at most $B=kn/A$, induction gives $e(X)B^s$ for a finite list on the
chart. The first coefficients are retained, so the finite-fibre condition
holds. The affine closure is used for $e$ and only components meeting
the regular open chart enter the induction.

## Initial equations and the exact leading term

Write $C_j(a,b)=\dim F_{a,b}$. For one equation of actual degree pair
$(d,w)$ its multiples in $F_{a,b}$ have dimension $C_j(a-d,b-w)$,
by additivity of each degree. For two coprime equations the bounded
multiples intersect in exactly the bounded multiples of their product.
Thus the two backward differences of $C_j$ in their actual directions
**upper bound** the dimension after the two cuts. There can also be
relations in which higher-degree terms cancel.

For example, using inflated degrees in this step is false already in
two coordinates. The coprime equations $c_0,c_1$ leave the origin.
Pretending both have pair $(1,2)$ gives
$C_1(10,10)-2C_1(9,8)+C_1(8,6)=66-108+42=0$.

The normalized leading coefficient of $C_j(rD,rW)$ is
$$
 V_j(D,W)=\frac1{j!}\left((j+1)DW^j-H_jW^{j+1}
 -\sum_{i=1}^j\frac{(-1)^i}{i}\binom ji(W-iD)_+^{j+1}\right),
 \qquad H_j=\sum_{i=1}^j 1/i .
$$
In this formula the normalization is $(j+1)!/r^{j+1}$. To verify it,
sum the Gaussian binomial for exact total degrees $t=0,\ldots,a$.
Expanding $\prod_{i=1}^j(1-z^{t+i})$ and summing over $t$ gives
$$
 \sum_{b\ge0} C_j(a,b)z^b=
 \frac{a+1+\displaystyle\sum_{\varnothing\ne S\subseteq[1,j]}
 (-1)^{|S|}z^{\sum S}\frac{1-z^{|S|(a+1)}}{1-z^{|S|}}}
 {(1-z)\prod_{i=1}^j(1-z^i)}.
$$
At $z=1$ the two terms of each geometric numerator contribute leading
powers of $b$ and $(b-|S|a)_+$, with divisor $|S|j!(j+1)!$.
Summing uses $\sum_{i=1}^j(-1)^i\binom ji/i=-H_j$, by integrating
$((1-x)^j-1)/x$. For a nontrivial root of unity of order $u$ the
denominator outside the numerator has pole order $\lfloor j/u\rfloor$.
A geometric term adds at most one pole, and the empty subset has
prefactor $a+1$. Coefficient extraction thus contributes at most
$O(r^{\lfloor j/2\rfloor})$ at all these roots together for any fixed
shift of $(rD,rW)$. This is smaller than $r^4$ for $j=3,4,5$.

On each chamber the lower polynomial terms at $1$ lose one degree
per difference. At a wall $W=iD$ the affected shifted coefficient
index stays bounded, so those terms give $O(1)$ directly. It follows
that for $j-3$ differences the bound on the four-dimensional degree
is the corresponding directional derivative of $V_j$ divided by
$(j+1)!/4!$.

## Chart multipliers

Take one irreducible factor of actual degrees $d,w$ and set
$D=\max(1,d-1)$ and $W=w-3$. Use the [three recurrences](separate-degrees.md#equations-linear-in-the-last-derivative)
without making a power substitution. Those bounds on total degree and
weight give membership in $F_r$ after clearing every Taylor prefix of
length $r$. Write $\partial_{d,w}=d\partial_D+w\partial_W$.
In units of $B^4$, the multipliers are

| Case | Multiplier |
|---|---|
| Linear in $Y_4$, coefficient omits $Y_3$ | $V_3$ |
| Linear in $Y_4$, coefficient uses $Y_3$ | $(A/n)\partial_{d,w}V_4/5$ |
| Quadratic in $Y_4$ | $\partial_{d,w}\partial_{d,w+1}V_5/30$ |

In the second row the [proper pole cut](telescoping-quotient.md#the-coefficient-involves-y_3)
uses the numerator of $c_k$, in $F_k$. This contributes $kB^3=(A/n)B^4$.
In the third row the two equations are $H$ and its first Taylor
coefficient $\partial_X H+\sum_{i=0}^4(i+1)c_{i+1}\partial_{c_i}H$.
The latter is linear in $c_5$ with coefficient $5H_{c_4}$. Irreducibility
and the nonzero partial imply coprimality over the original field.
Field extension preserves proper dimension. The highest-weight
part of $H$ is nonconstant. A derivative in its highest occurring
coordinate introduces the next coordinate and cannot cancel.
This proves weight $w+1$. Applying the same argument to the
highest-weight terms of total degree $d$ proves degree $d$ as well,
including the case of weight zero. Degrees are below the characteristic.
The $X$ derivative increases neither degree.

The verifier loops through every feasible pair of degrees through
the stated limits, taking the larger possible linear multiplier when
$w\ge7$. A product of last degree two is either one quadratic or two
linear factors. For the latter it checks every degree split and sums
the two charges. Counting intersection words twice only raises this
bound. All last degrees at least three have weight at least twelve
and pass the deletion tests below.

## Which planes can have any points?

Use the [band calculation](telescoping-quotient.md#initial-rank-in-the-auxiliary-space)
and its [rectangle refinement](separate-degrees.md#the-rectangle-in-two-coordinates).
For this section $t,y,M=m+y-t,W,c$ are the local parameters of the
space being tested. Put $z=W+1-M$, $q=\min(z,c+1)$ and $h_0=z+c$.
For positive $y$ on the row side of the split, $1\le M\le W$.
The evaluation points have
$$
 t\ge x_1\ge x_2\ge x_3\ge x_4\ge0,\qquad
 M\le \sum x_i\le W,\quad x_4\le c .
$$
The previous proof used the lowest possible $x_1$ without the cap and a
fixed ratio of the two ends of the interval. The cap can exclude many
planes altogether. Also, each surviving plane can impose at most as many
conditions as there are polynomials left on that plane.

Define
$$
 a=\max(\lceil M/4\rceil,\lceil(M-c)/3\rceil),\quad b=\min(t,W),
 \quad S=(b-a+1)_+ .
$$
Indeed $\sum x_i\le \min(4x_1,3x_1+c)$, so $a\le x_1\le b$.
Skip the saving if $M>4t$. Work in the smaller cutoff
$Y=\min(y,\lfloor(4t-M)/4\rfloor+1)$ and write $d=Y-S$.
When $d>0$, take **any** integer $d\le R\le Y$. Put $s=Y-R$.
Among monomials of weight below $Y$ retain the group with exponents
$(i,j,u,r)$ satisfying
$$
 i\ge s,\qquad r<q,\qquad u+2r<h_0 .
$$
These columns survive all earlier reductions. Their total degree is
at most $Y-1\le t$, and $4i+3j+2u+r\le4(Y-1)\le4t-M$.
One may always use the full reduced spanning set before counting its
dimension. Subtracting the previously proved omissions and the new
saving therefore uses disjoint columns.

Write $F_{\lambda}(x)$ for the number of nonnegative exponent tuples
of weights $\lambda$ strictly below $x$. Their number in this group is
$$
 F_{1234}(R)-F_{1234}(R-4q)
 -F_{1232}(R-3h_0+2q-2)+F_{1232}(R-3h_0-2).
$$
Subtract $s$ from $i$, remove the terms with $r\ge q$, and on the
remaining forbidden terms use $u'=u+2r-h_0,\ r'=q-1-r$.
The inverse substitution is nonnegative since $2(q-1)\le h_0$.

Choose $\ell,h\ge0$ with $\ell+h=R-d$. There are $s$ middle planes.
In the group replace $x_1^i$ by
$x_1^{i-s}\prod_{a+\ell\le t'<b+1-h}(x_1-t')$.
This is a triangular change, since decreasing $i$ stays within all
prior upper bounds. The new columns vanish on the middle planes.
If $S=0$ the band is empty and their rank is zero. Otherwise, on any
single plane their rank is at most $T=F_{234}(R)$ by restriction.
There are also the following population bounds.

* On $x_1=a+e$, the nonnegative differences $x_1-x_2,x_2-x_3,x_3-x_4$
  with weights $3,2,1$ have sum at most $4a-M+4e$. Another description
  uses $x_1-x_2,x_2-x_3,c-x_4$ with weights $2,1,1$ and sum at most
  $3a+c-M+3e$. Each description determines the point.
* On $x_1=b-e$, the differences $x_2-x_3,x_3-x_4,x_4$ with weights
  $1,2,3$ have sum at most $W-b+e$.

For either description of the lower planes sum the smaller of the
population bound and $T$ over $0\le e<\ell$. Use the lesser total.
Add the corresponding sum on the upper planes over $0\le e<h$.
Subtracting this rank allowance from the column count gives a saving.
Take the maximum with zero and among the candidate choices.

The [counter](../../../scripts/probes/fourth_order_lists/adaptive_planes.cpp)
takes $R=\min(Y,ud)$ for $u=1,3,4,5,6,8,12$. With $v=R-d$ it tests
the following guesses for $\ell$, rounded down and clipped to $[0,v]$,
$$
 (v+W-b-(4a-M)+4)/5,\quad
 (7(v+W-b)-10(3a+c-M)+30)/37 .
$$
These guesses approximately balance the two plane populations. No
optimality is used. The rank cap $T$ is applied by an upper-bound
search in the increasing simplex counts, then stride sums of steps
$4,3,1$ give the corresponding population totals. For $W\le12000$
the tables are bounded by $\binom{4W+12}4$ and the per-degree saving
by $W\binom{W+4}4<2^{64}$. The outer sums use Python integers.
The [controls](../../../scripts/probes/fourth_order_lists/adaptive_planes.py)
compare 1,143 individual blocks against explicit monomials and plane
counts and test 36 degree layers against direct elimination.
This saving replaces the earlier middle-plane saving in **both**
interpolation spaces. Their row/column split may be chosen by any
rule since either side supplies an upper bound.

## High contact on the quadratic product

Restore $D=k-1$, $\delta=A-D$. The quarter and eighth rates use
the [hit and miss argument](hit-miss-contact.md) in weight eight
through degree **eleven**. To see why this works let $G$ have last
degree $q$ and derivative weight at most $4q$. Put $B=[Y_4^q]G$,
a nonzero polynomial in $X,Y_0$. At any site $a$ of contact $g$,
$$
                    (Y_0-y_a)^g\mid B(a,Y_0).
$$
Translate $a,y_a$ to zero. In the forward chart, an input monomial
$X^xY^\alpha$ contributes only terms $T^r U^\beta$ with
$|\beta|=|\alpha|$ and
$|\alpha|+\sum j\beta_j-r=\sum j\alpha_j-x$.
In the block where this last invariant equals $4q$, every input has
$x=0$ and weight $4q$. Its lowest term is
$T^{\alpha_0}U_0^{\alpha_0+\alpha_1}U_1^{\alpha_2}U_2^{\alpha_3}U_3^{\alpha_4}$.
Among inputs of least $\alpha_0$ these terms are distinct, so none
can have $\alpha_0<g$. This proves the divisibility by taking the
last coefficient.

For $q=2$ and total degree at most eleven this gives $B(a,Y_0)=0$
whenever $g\ge10$. The next degree genuinely fails. At the origin
$G=Y_4(Y_0^{10}Y_4+X^{10})$ has contact ten and leading coefficient
$Y_0^{10}$. The regular solution $f=1+X^2$ misses the prescribed zero
and contributes no root of $B(X,f)$ there.

By the backward chart estimate in the hit and miss proof, for
$H=\{a:g_a\ge10\}$ and any choice of $A$ hits $E$ of a solution with
$B(X,f)\ne0$, we have
$$
 \sum_{a\in E}g_a\le\Delta-2D+A+|E\cap H|-|H\setminus E|.
$$
At most nine words were excluded by the polynomial root bound over
the rational function field. Suppose $n^2$ distinct words violate
the proposed bound $\Delta+\Gamma$ on this sum, using one offending
choice per word. After exclusion $L\ge n^2-9\ge n\delta$ words remain.
For the proportions $p_i$ of the chosen sets containing $i$, pair
intersections give
$\sum p_i=A$ and $\sum p_i^2\le D+\delta/L\le D+1/n$.
Centering at one half gives
$$
 \sum_{i\in H}(2p_i-1)
 \le A-n/2+\sum_i |p_i-1/2|
 \le A-n/2+\sqrt{n^2/4-n\delta+1}.
$$
The first inequality follows by choosing only the positive terms.
The second is Cauchy–Schwarz. The average contact is therefore
strictly below $\Delta+\Gamma+1$ for
$$
 \Gamma=2\delta-n/2+\lfloor\sqrt{n^2-4n\delta+4}/2\rfloor .
$$
This contradicts integrality. Reserve $n^2$ words at each such
deletion and use $\Gamma$ in the [exact width loss](hit-miss-contact.md#exact-boundary-widths)
on the rest. The exceptional charge across all steps is at most
$(1+\lfloor W_4/l\rfloor)n^2$.

## Count only useful layers

After substitution, a Hasse derivative of order $i$ has degree at most
$D-i$. We can exploit this in the auxiliary space without changing
the primary equations or their regular charts. Use the additive degree
$$
 \Delta_*(Q)=\max_{X^x Y^\alpha\text{ in } Q}
       \left(x+D|\alpha|-\sum_i i\alpha_i\right).
$$
This is a bound on the degree in $X$ after substitution.
In the [chain of spaces](telescoping-quotient.md#the-chain-of-spaces)
differentiate in $Y_4$ as before. This time the derivative costs $D-4$.
For the ordinary contact estimate put $\gamma=\delta+4$. For the
weight-eight quadratic argument above, the coefficient $B$ costs
$2D-8$, so take $\gamma=\Gamma+8$. In both cases, after the same
exceptions, the hit sum is at most $\Delta_*(G)+\gamma$.
Use the cutoff $mA-i(\Delta_*(G)+\gamma)$ at step $i$.

In the auxiliary support let $Z$ be the number of jet monomials,
$P$ their sum of total degrees, $U$ their sum of derivative weights
and $R$ the bound on initial rank per site. A jet of degree $t$ and
weight $u$ contributes $(mA-Dt+u)_+$ initial coefficients. We take
$Dv\le mA$, giving initial surplus $mAZ-DP+U-nR$. The sum $U$ equals
$WZ$ minus the sum of the counts with weight caps $0,\ldots,W-1$.
As the degree approaches $mA/D$, keeping one more layer can add very
few coefficients while still incurring a rank or a deletion cost.

For a product of total degree $d$ and weight $w$ one has
$\Delta_*(G)\ge Dd-w$ by testing a term of degree $d$.
At step $i$ the remaining jets have weight $u\le W-iw$. Hence
$$
 mA-i(\Delta_*(G)+\gamma)-Dt+u
 \le L-Dt,\qquad L=mA+W-i(Dd+\gamma).
$$
Since $x\mapsto(x+\gamma)_+-x_+$ is nondecreasing, summing
$(L+\gamma-Dt)_+-(L-Dt)_+$ over jets at all steps $i\ge1$
upper bounds the total loss. This uses the same reduced caps
$v-id,W-iw,c-iq$ as before. In particular the $+W$ in the loss
and the $+4$ or $+8$ in the contact allowance must accompany the
source gain. The local rank spaces already allow all powers of $X$.
The proper intersection cost uses only jet degrees over the rational
function field, so the changed $X$ cutoff does not affect it.

## Numerical certificate

Use the [cross-order accounting](cross-order-lists.md#the-last-proper-intersection)
and the [quotient chain](telescoping-quotient.md#the-chain-of-spaces).
The primary parameters are $(m_4,W_4,v_4,l,b)$ with full last cap,
and the auxiliary parameters are $(m,W,v,c)$.

| Rate | Primary | Auxiliary | Rounded multiplier |
|---|---|---|---:|
| 1/2 | 2330,1601,3110,40,47 | 7600,5320,10187,855 | 306 |
| 1/4 | 2330,2202,4099,45,46 | 8000,7520,14191,1128 | 845 |
| 1/8 | 2850,3249,6575,64,52 | 8000,9040,18696,1020 | 1,908 |
| 1/16 | 2850,3734,8642,67,68 | 8000,10600,24758,1248 | 9,078 |

The primary rank $R_4$, monomial count $Z_4$ and degree sum $P_4$
give the smallest tested cutoff
$L_4=1+\lfloor(DP_4+nR_4)/(Z_4-1)\rfloor$.
It satisfies $Dv_4<L_4$ and $L_4+(l-1)\delta\le m_4 A$.
The degree limits for the remaining product begin at weights four
and eight, respectively. A dash means there is no remaining case.
Zero means that weight is removed entirely using the improved cutoff
through degree eleven and the ordinary cutoff from degree twelve.

| Rate | Linear | Quadratic | Largest auxiliary loss $(d,w,q)$ |
|---|---|---|---|
| 1/2 | 20,18,14,8 | — | 9,7,1 |
| 1/4 | 26,24,21,18,13,7 | 0,4 | 14,8,1 |
| 1/8 | 33,31,28,25,22,17,10 | 0,5 | 12,8,2 |
| 1/16 | 41,39,36,33,29,24,17,9 | 21,14,7 | 15,9,2 |

At half rate one less agreement violates $L_4+(l-1)\delta\le m_4 A$.
At the other rates it fails the indicated auxiliary test on these
supports. This is a limitation of this certificate alone. The
[Lean comparison](../../../ArkLib/Research/ProximityGap/Frontier/FilteredIncidence.lean)
checks the final inequalities on the supplied counts, including the
exceptional allowance. The rank, degree and geometric arguments above
remain written proofs. To reproduce the calculation run
`python3 scripts/probes/fourth_order_lists/filtered_incidence.py` with
a C++17 compiler available as `c++` or `CXX`.
