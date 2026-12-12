# A cubic variation for the degree-twelve obstruction

The last quadratic test at [half rate](half-cuts.md) concerns an
equation whose leading coefficient in the last jet has ordinate
degree ten. The [earlier contact test](filtered-incidence.md#high-contact-on-the-quadratic-product)
uses nine. At ten, a hit of contact ten can spend its entire
multiplicity on a single root of the special fibre without making
the coefficient vanish identically. A discriminant argument then has
to separate repeated factors, including the square of a quintic.

There is a shorter way to treat all multiplicity patterns. Move all
jet variables along one direction whose coordinates are consecutive
powers of an auxiliary parameter. The top power sees a bivariate
coefficient. One special value of the parameter cancels all the
positive jets simultaneously. Comparing the two evaluations gives
one more order of vanishing. A cubic variation delays the loss of
that extra order until contact eleven, exactly where the degree-ten
coefficient must vanish identically. This also explains the choice
of a cubic in place of another partial derivative in the last slot.

## A general coefficient lemma

Let $G(X,Y_0,\ldots,Y_r)$ have derivative weight at most $w$,
with $Y_i$ of weight $i$. Write $C_\alpha(X,Y)$ for the coefficient
of $\prod_{i>0}Y_i^{\alpha_i}$, where $Y=Y_0$, and
$x(\alpha)=\sum_{i>0}\alpha_i$. For $j>0$ form
$$
 K_j(X,Y)=\sum_{\substack{\sum i\alpha_i=w\\x(\alpha)\le j}}
           \partial_Y^{[j-x(\alpha)]} C_\alpha(X,Y)
$$
using Hasse partials. If $G$ has total jet degree at most $d$ and
discounted degree $\Delta$ with weights $1$ on $X$ and $D-i$
on $Y_i$, then
$$
            \deg_Y K_j\le d-j,\qquad
            \deg_X K_j(X,f)\le\Delta-jD+w
$$
for $\deg f\le D$. Each summand removes $j$ factors of total
weight $w$.

At a site $a$ with received value $y$, let $g$ be the order in $T$
of the forward substitution
$$
 X=a+T,\quad Y_0=y+TU_0,\quad
 Y_i=U_{i-1}+TU_i\quad(1\le i\le r).
$$
For any hit $f(a)=y$ we claim
$$
 \boxed{\operatorname{ord}_a K_j(X,f)\ge
             g-j+1-\mathbf1_{\{g\ge w+j\}}.}                 \tag{1}
$$
In fact the same inequality holds for ordinary multiplicity at
$(a,y)$.

Choose $U_i$ representing the jet $J$ of $f$ at $a+T$. The Hasse
derivatives of $(f(X)-y)/(X-a)$ give such a choice by the product
rule. For multiplicity take $U_0$ indeterminate and leave the others
free. Perturb each $U_i$ by $Vz^i$. The displacements of the slots
are $VL_i$ with
$$
 L_0=T,\qquad L_i=z^{i-1}(1+Tz)\quad(i>0).
$$
Every coefficient of $Q(T,z)=[V^j]G(a+T,J+VL)$ is divisible by
$T^g$. Its $z$-degree is at most $w$. To reach $z^w$ the displaced
factors consume the full weight and leave only zero slots.
The leading coefficient of each displacement is $T$. Hence
$$
                  [z^w]Q=T^j K_j(a+T,J_0).
$$
At $z=-1/T$ all positive displacements vanish, so
$$
 T^w Q(T,-1/T)=T^{w+j}(\partial_{Y_0}^{[j]}G)(a+T,J).
$$
On the left every term below $z^w$ carries at least one additional
$T$. Thus the top coefficient has order at least $\min(g+1,w+j)$
as well as order at least $g$. Removing $T^j$ proves (1).
For the multiplicity version the second argument is $y+TU_0$,
so distinct powers of $U_0$ separate the translated monomials.

[CubicVariation.lean](../../../ArkLib/Research/ProximityGap/Frontier/CubicVariation.lean)
proves the local bound in `forward_contact`. It derives the
degree and leading coefficient from the weight restriction and
transfers divisibility through the perturbation. The inputs include
a domain, nonzero $T$, an injective map into a ring containing
$-1/T$ and divisibility of the forward substitution. The specific
partition formulas and global counts below remain written.

## The quadratic test

Take $r=4$, $d=12$, $w=8$ and last degree two. Write
$B=[Y_4^2]G$, $b=[Y^{10}]B$, and index the positive slots by their
partition of eight. The only terms of lengths two and three give
$$
 K_2=B,\qquad K_3=B_Y+C_{134}+C_{224}+C_{233}.
$$
Assume $b\ne0$ and put $e=\Delta+8-12D$, so $0\le\deg_X b\le e$.
For every set $E$ of $A>D$ hits put $s=\sum_{a\in E}g_a$.
Then, with at most ten exceptional polynomials $f$ in total,
$$
             \boxed{s\le\Delta-3D+8+2A+e.}                  \tag{2}
$$

The [maximal-weight divisibility](filtered-incidence.md#high-contact-on-the-quadratic-product)
gives $(Y-y_a)^{g_a}\mid C_\alpha(a,Y)$ for every summand of
weight eight. In particular $g_a\ge11$ forces $b(a)=0$.

* If $K_3\ne0$, exclude its at most nine roots over the rational
  function field. Sum (1) with $j=3$ at all chosen hits and use
  the degree bound. There are at most $e$ sites of contact at
  least eleven. This gives (2).
* If $K_3=0$, at contact at least ten all three length-three
  coefficients vanish on the fibre since each has degree at most
  nine in $Y$. Thus $B_Y(a,Y)=0$, forcing $10b(a)=0$. The
  characteristic exceeds ten. There are at most $e$ such sites.
  Excluding the at most ten polynomial roots of $B$ and using
  $j=2$ in (1) gives $s\le\Delta-2D+8+A+e$, which implies (2).

This proof includes $B$ with arbitrary repeated or vertical factors.
No regularity hypothesis on a hit was used. If $b=0$, the older
degree-nine argument applies.

## Consequence for the quotient

Use $\gamma=A-D+4$ and the frequency allowance $\eta_F=\Gamma+8$
of [filtered incidence](filtered-incidence.md). Define
$$
                   e_*=\eta_F+3D-2A-8.
$$
If $b\ne0$ and $e\le e_*$, (2) permits the same Middle test as for
$b=0$, with the existing reserve of $n^2$ exceptions. Otherwise
the term $Y_0^{10}Y_4^2$ forces graded degree at least 40, and we
use the ordinary allowance $\gamma$ with
$\Delta+8\ge12D+e_*$. This also covers $d\ge13$ whenever $e_*\le D$
and the graded degree is at least 40, by monotonicity of the
[graded loss](graded-tilt.md#the-quotient-test). When $d\ge13$ and
the graded degree is at most 39 the coefficient of $Y_4^2$ still has
ordinate degree at most nine.

## Sharpness of the cutoff

At the origin set
$$
 L_i=\sum_{a=0}^i(-X)^aY_a,\qquad G=Y_0L_4^2 .
$$
The forward substitution is $T^{11}U_0U_4^2$. Here $K_3=X^8$
has order eight, so a uniform $g-2$ lower bound would fail.
Even with a linear last slot, $G=L_4L_3L_1$ has the same contact
and the same $K_3$. This prevents simply extending the extra order
to contact eleven in the next linear case.

## Half-rate application

At $n=2^{30}$, $k=2^{29}$, on every injective grid over a prime
field of size $p\ge P_{\rm BLS}$ and for every positive interleaving
width, **723,341,383 agreements** suffice for list size at most
$\lfloor p/2^{128}\rfloor$ at every centre. The first failure is
at least **350,400,442**, a gain of 6,135 over
[the differential cut calculation](half-cuts.md).
This is a computer-assisted written result.

Use that calculation with $A=723341383$, $D=k-1$, keeping the
primary, Light, Middle and Linear supports. In the same notation
the two revised supports are as follows.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ for $3t+2x$ |
|---|---:|---:|---:|---:|---:|
| Graded linear | 2000000 | 1461520 | 2696000 | 271640 | 9429800 |
| Quadratic | 50000 | 35863 | 67400 | 4600 | 235750 |

The primary cutoff $1679418367286$ has margin $4648940384970532279674$.
Use all the [earlier tests](half-cuts.md#which-factors-are-removed)
at the new $A$. In particular $\gamma=186470476$. At weight nine
the reduced allowance is $171470476$ and the other branch uses
excess $4368978250$. In the quadratic weight-eight case apply
the split proved above with $\eta_F=132733538$ and
$e_*=296663497<D$. The single Quadratic comparison therefore takes
$(d,w,q,\eta,e,\mu_0)=(12,8,2,186470476,296663497,40)$.

Use the [same charges](half-cuts.md#charges) with one change.
Charge Linear on aggregate caps $(39,11)$ and Graded linear
separately on $(15,8)$, since the latter only applies to a last
factor with precisely those degrees. The largest starting raw cap
is $2696000<k-2600$. The reserve of $52n^2$ already includes the
exceptions in (2) since this test replaces one prior comparison.
All remaining isolated cases and their base-point subtractions
are unchanged.

| Support | Tests | Minimum surplus minus loss |
|---|---:|---:|
| Light | 3 | 12665531257097977126 |
| Middle | 5 | 2740503794777516433383766 |
| Linear | 7 | 5781626094533692779071061162 |
| Graded linear | 1 | 7856361222004896034109790982908986 |
| Quadratic | 1 | 20214097770561661454180718783 |

The full charge rounds up to $146586231961937718727768420003032099434$,
below the minimum budget by $7508955660020937701053734523869425051$.
At $A-1$ the Graded linear margin is
$-23822874482813529621296980668620949$. This excludes the fixed
test, leaving the exact first failure open.

Run [cubic_variation.py](../../../scripts/probes/fourth_order_lists/cubic_variation.py)
to check the displacement and specialization identities on 2,032
quadratic and 2,342 cubic terms. Run
[variation_half.py](../../../scripts/probes/fourth_order_lists/variation_half.py)
with assertions enabled to recompute the six support ranks, all 17
comparisons and the list ceiling.
