# One extra agreement and the freedom to choose the message

The [three-direction example](mca-transverse-lines.md) leaves a
question about inverse theorems. Perhaps the messages we chose
conceal a symmetry of the word. If a different polynomial can
explain the same label just as well, which symmetry is intrinsic?

Here is one way of making that question precise. Over the BLS scalar
field take $m=2^{22}$, $n=256m$, $k=128m$, $Y=X^m$. There is **one
received pair** with the following properties.

* More than $\lfloor p/2^{128}\rfloor$ distinct labels are bad at
  $132m$ hits, even after deleting any $2^{44}$ of the designated labels.
* Among the eligible messages below, the maximum number of hits
  across all labels and messages is **exactly $132m$**. This includes every polynomial
  of degree below $k$ whose product by a fixed cubic has exponents
  in residues $0$ through $162569$ modulo $m$.
* Make the deletion, then choose **any** eligible message with at
  least $132m$ hits at each surviving label. For their
  [residual space](mca-sampling-capacity.md) $V$, every subspace
  $V'\subseteq V$ of codimension at most **53** still satisfies
  $K(V'/V')=K(X)$, over the algebraic closure $K$. The homogeneous
  gcd of $V$ is one, so there is no common agreement site.
* Without any restriction on the message, a score of $132m+1$
  would require **at least 8,388,599 hits outside every choice of
  133 fibers** by the [power graph argument](mca-diagonal.md#consequences-for-the-mca-problem).

The first assertion is an unrestricted construction. The exact
maximum and the reselection result refer to this pair and a class
of messages. The [stronger failure bound](mca-phase-collisions.md)
for Grand MCA uses a different pair and 2,451 more agreements.
These results do not determine the unrestricted crossing.

## Why a single changed observation matters

A line of candidate messages $P+tR$ agrees jointly with two received
rows at many places. If we use $R$ itself to change the intercept,
we just reparametrize the line. But suppose $R(c)=0$ on **all**
the lines. Then $R/(X-c)$ still vanishes at every other root.
Use it to move the intercept and repair the single observation at
$c$. The lines now move at a different relative speed at every site,
namely $1/(x-c)$. A pair of unintended agreements typically determines
both the label and the change in intercept.

To make this work, one needs a count of the pairs that can interfere.
A count of all possible agreement sets would be too big. Instead
we first use the size of each fiber to distinguish identities from
isolated hits. The identically agreeing fibers encode a locator in
a much smaller group. Four matching values of the locator force
its roots to occur in opposite pairs, by a short multiplicative
relation. When a reselected message competes with one of the lines
at its own label, the repaired coordinate supplies another relation.
It forces a second pairing, reducing 256 possibilities for a root
to 64 blocks. This is where the same observation that created the
freedom to move the lines also limits the freedom to reselect them.

## A family with a free intercept

Use $\zeta=7^{(p-1)/256}$, $i=\zeta^{64}$, $\omega=\zeta^4$,
$Z=Y^4$ and $D=Y(Y^2-1)$. Reserve the two pole fibers $Y=\pm1$
and the four fibers $W$ given by $Z=-1$. All other fibers are ordinary.
Use the [primary sign rule](mca-transverse-lines.md#the-ordinary-received-word)
with these 113 variable indices and these 19 padding indices
$$
 \begin{aligned}
 \mathcal I &=\{1\le j\le127:8\nmid j\}\cup\{112\},\\
 \mathcal H &=\{\pm8,\pm24,\pm40,\pm56,\pm72,\pm88,\pm104,\pm120\}
                 \cup\{16,48,80\}.
 \end{aligned}
$$
Choose a sign for each $j\in\mathcal I$, with even negative count
and negative index sum zero modulo 256. For the resulting set $T$
of powers of $\zeta$ write $L_T(Y)=\prod_{y\in T}(Y-y)$ and
fix one reference $T_0$. Their values at $0,1,-1$ agree by the
sign rule. There are $C_0=20282409603651670423947251810570$
such masks. The padding fibers indexed by $\mathcal H$ are ordinary
and disjoint from the variable fibers and $Y=\pm i$. Denote their
monic locator by
$H_f(Y)$ and remove one point $a$ over a selected value $\rho$.
Set
$$
 H=\frac{H_f(Y)}{X-a},\quad N=H_f L_{T_0},\quad
 A=\frac{N(Y)}{X-a},\quad (u_{\rm old},v_{\rm old})=(A/D,0)
$$
on ordinary sites. The formula is polynomial in the numerator even
at $a$. The primary messages $H(L_{T_0}-L_T)/D$ have $132m-1$ hits
there, avoiding both fibers over $\pm i$ in their marks.

For the extra lines use
$$
 G=(Z-\omega)(Z-\omega^{-1}),\quad
 Q_e(Y)=G\prod_{j=2}^{31}(Z-\omega^{\epsilon_j j}).
$$
Require even negative count and negative index sum 22 modulo 64.
There are $B_0=8388607$ choices, with common values at $Z=0,1,-1$.
In particular all the $Q_e$ are monic of degree 128 in $Y$.
The fixed part uses eight primary fibers. The variable part may
now use padding fibers. The two families only need to agree with
the same received word on their respective marks.

Take $b_1,b_2$ with $Z=\omega,\omega^{-1}$ respectively, and
$c$ over $i$. Choose them so $a+c-b_1-b_2\ne0$ and $ac\ne b_1 b_2$,
excluding at most two choices of $c$. Put
$$
 M=(X-b_1)(X-b_2),\quad q=(X-a)(X-c),\quad C=(X-a)M,\qquad
 R_e=Q_e(Y)\frac{X-c}{M}.
$$
The slopes $R_e$ have $k-1$ distinct ordinary roots. Interpolate
$P_*$ of degree less than $k-1$ on the roots of one $R_*$ with
values $u_{\rm old}$. Define
$$
 B=\frac{A-DP_*}{R_*},\qquad P_e=\frac{A-BR_e}{D},\qquad
             P_e^\lambda=P_e+\lambda\frac{Q_e(Y)}{M}.
$$
Here $B$ is polynomial of degree $4m$. As in the
[interpolation argument](mca-transverse-lines.md#interpolating-many-lines-at-once),
$P_e-P_*=B(R_*-R_e)/D$ is polynomial. Indeed the variable factors
have difference divisible by $D$, and $G/M$ is polynomial.
The degree is at most $4m+(k-1-4m)-3m<k$ by cancellation of
the leading term in $Z$. The new summand has degree $k-2$.

At $c$ set $(u,v)=(P_e^\lambda(c),0)$, and on $W$ receive
$(P_e^\lambda,R_e)$. These values are common to all $e$ because
$Q_e$ agrees there and $D,M$ are nonzero. Elsewhere on the ordinary
sites keep the old word. Each line $P_e^\lambda+tR_e$ now has
$k-1+4m=132m-1$ joint hits. At a pole $x$ the $R_e(x)$ have a
common nonzero value and the $P_e^\lambda(x)$ are pairwise distinct.
This follows by differentiating $D(P_e-P_{e'})=B(R_{e'}-R_e)$ and
using [derivative separation](mca-derivative-pole.md) at the indices
$4j$, as for the earlier lines. The extra summand is common there.
The primary values are likewise pairwise distinct at either pole.

At every pole site prescribe
$$
       C(x)u(x)=x^{-1}+\lambda^2+x\lambda^3,\qquad v(x)=s H(x).
$$
The nonzero scalar $s$ will avoid the slopes specified below.
At each such site every primary message and every extra line selects
one label by agreement there. When those labels are all distinct the
attack works by the [line event](../../../ArkLib/Research/ProximityGap/Frontier/McaTransverseLine.lean).
In the primary case the second polynomial is forced to be zero on
the marks. On the extra lines the joint hits force it to be $R_e$.
Either way it fails at the selecting pole.

## Three coefficients suffice on each fiber

Let $J(Y)$ of degree four agree with $N/Q_*$ at $0,1,-1$ and in
the coefficients of $Y^4,Y^3$ at infinity. These five conditions
are independent. The identity
$$
     q B=M J(Y)+D L(X),\qquad \deg L\le1
$$
follows by multiplying through by $Q_*$ and using
$q B Q_*=M(N-D(X-a)P_*)$. The difference on the left after
subtracting $MJ$ vanishes modulo $D$ since $Q_*$ is a unit there.
It has degree at most $3m+1$ by the two conditions at infinity
and $\deg P_*\le k-2$.

Write $L_\lambda=L-\lambda(X-a)$. Except at most one $\lambda$,
$M,q,L_\lambda$ form a basis of quadratics, since $M,q,X-a$
are independent by evaluation at $a$ and comparison of degrees.
On $W$ the cleared received combination is
$$
 C(u+tv)=M\frac{N-JQ_*}{D}+(tq-L_\lambda)Q_* .                 \tag{1}
$$
On ordinary sites other than $c$ it is $MN/D$. This holds also
at $a,b_1,b_2$ after clearing. At poles it is a quadratic plus
$1/X$ because $CH=M H_f(Y)$. These expressions will be the
templates. The reciprocal term is important. A quadratic can hit
a pole template at most three times, by multiplication by $X$.

### Eligible messages

Always impose $\deg f<k$. Either of the following conditions suffices.

1. All residue exponents of $Cf$ modulo $m$ belong to $[0,162569]$.
2. For some nonzero $T(X)$ with $\deg T\le d-3$ and $d\le131071$,
   all residue exponents of $TXCf$ belong to $[0,d]$.

For any polynomial, writing it as $\sum_{j<m} X^j F_j(Y)$ gives
its unique representative of degree below $m$ on each fiber by
specializing $Y$. For $Cf$ the total degree is at most $128m+2$,
so each coefficient with $j\ge3$ has degree at most 127 in $Y$.
In the first case if one of these is nonzero, there are at most
127 nonpole fibers where the restriction can be quadratic. Elsewhere
on the nonpoles at most $d=162569$ sites per fiber hit the template.
The two poles contribute at most $d+1$ each. Even granting $c$
separately the total is at most
$$
                       127m+129d+3<132m.
$$

For the second case multiply every template by $TX$. These are
polynomials of degree at most $d$ on their fibers. If there are
at most 128 identity fibers, the total is at most
$128m+128d+1<132m$. On 129 identity fibers the coefficient vector
of $TXCf$ lies in $T\cdot K[X]_{\le3}$. Every coordinate has degree
at most 128 in $Y$, since the total degree is at most $128m+d$.
Projecting onto the quotient by that subspace gives zero identically
by the root bound. Canceling $T$ shows that $XCf$ is cubic on the
fibers with polynomial coefficients in $Y$. At least 132 fibers must
now be identities since $131m+256\cdot3+1<132m$. On at least 130 of
these the template for $X C(u+tv)$ has zero constant coefficient.
That coefficient of $XCf$ vanishes identically by the same root bound.

In both cases $132m$ hits force $Cf$ to be quadratic in $X$ over
$K[Y]$. The proof only uses an upper bound on the local repetitions
in the first case and on the degree after clearing in the second.

## Two short-relation tests

Write $\varphi_j=(1-\zeta^j)/(1+\zeta^j)$. We use these implications
over the BLS field.

| Columns $v_j$ | Indices | Allowed torsion | Bound on $\sum a_j^2$ |
|---|---|---|---:|
| $1-\zeta^{2j}$ | odd $1\le j<64$ | $\mu_{128}$ | 8192 |
| $\varphi_j$ | $1\le j<64$ | $\mu_4$ | 128 |

In each row $\prod v_j^{a_j}$ in the stated group and the squared
length bound imply $a=0$. The [verifier](../../../scripts/probes/probe_mca_free_intercept.py)
uses the [first basis](../../../scripts/probes/mca_fiber_value_bases.json)
from [fiber values](mca-fiber-values.md#arithmetic-certificates)
and a [second basis](../../../scripts/probes/mca_opposite_ratio_basis.json)
for this smaller radius without any parity constraints. For the second
one the projection modulus is $(p-1)/923606947201028$. The verifier
checks projected logarithms by powering, the generator order, the
kernel index by determinant, then excludes nonzero vectors in the
closed ball using the same integer enclosure as before.

**Opposite roots.** Suppose a simple locator on $\mu_{256}$ takes
equal nonzero values within each opposite pair of fourth roots of unity.
Write $t_j$ for its root indicator and $h_j=t_j-t_{j+128}$,
using indices modulo 256. Then $h_0=h_{64}=0$. Its two ratios
between opposite points give products of $\varphi_j$ with exponents
$$
        U_j=h_j-h_{128-j},\qquad V_{64-j}=h_j+h_{128-j}
        \quad (1\le j<64)
$$
in $\{1,-1\}$. This follows by rotating the second pair through
$-i$ and using $\varphi_{-j}=-\varphi_j$,
$\varphi_{128+j}=1/\varphi_j$. In the first ratio, the exponents
at $j,-j$ combine by addition after absorbing the sign. For the
second they are centered at 64 instead of zero. The possible
overall sign from the degree is harmless.

The two squared lengths sum to
$2\sum_{j=1}^{127} h_j^2\le252$. The shorter vector vanishes.
The other is then even. Its half has squared length at most 63
and product in $\mu_4$, so it too vanishes. Thus the root set is
invariant under negation. The same result applies to any rotation
of the four anchors, in particular $W$.

**Scalar count.** For monic simple ordinary locators $E$ of degree
132 with prescribed $E(1),E(-1)$ there are at most $2^{186}$ choices.
Fix the 122 available bits with even exponent. For each odd $j<64$
let $A_j,B_j$ be the occupancies of $\{\zeta^{\pm j}\}$ and
$\{-\zeta^{\pm j}\}$ respectively. Comparing products $E(1)E(-1)$
with a fixed example gives the first short-relation test with
exponents the differences of $A_j+B_j$, of squared length at most
$32\cdot16$. Thus these sums are fixed. In the ratio $E(1)/E(-1)$
the exponents of $\varphi_j$ consequently change by twice the
differences of $A_j$, up to signs in the product. After halving,
the product lies in $\mu_4$ and the squared length is at most
$32\cdot4=128$. Thus both occupancies are fixed. Each quadruple
admits at most four choices, giving $2^{122}4^{32}$.

## What a high score determines

Suppose an eligible message has at least $132m$ hits. Write
$$
         Cf=M F_0(Y)+q F_1(Y)-L_\lambda F_2(Y),
                    \qquad \deg F_j\le128.
$$
At least 132 nonpole fibers agree identically with the quadratic
templates. Otherwise at most $131m+254\cdot2+6+1$ hits are possible.
An ordinary identity forces $F_1=F_2=0$ there and an identity
on $W$ forces $F_1=tF_2$ by (1). Hence $F_1=tF_2$ identically.

### Scalar case

If $F_2=0$, then $f=F_0(Y)/(X-a)$ and no $W$ identity is possible.
Thus $E=N-D F_0$ has 132 distinct ordinary roots. It is monic of
degree 132 with fixed values at both poles. The locator determines
$F_0$. Polynomiality forces $F_0(\rho)=0$, so $\rho$ is one of
its roots. At $a$ the uncleared discrepancy is
$ma^{m-1}E'(\rho)/D(\rho)\ne0$. This leaves at most $132m-1$
ordinary hits before repairing $c$.

An agreement at $c$ determines $\lambda$ since the received
intercept has nonzero coefficient $Q_*(i)/M(c)$ there. Exclude
this value. At each site on $W$ an agreement takes the form
$$
                       t=t_x(0)-\lambda/(x-c).
$$
These equations are distinct even at different sites of one fiber.
A pole hit also determines $t$ as a polynomial in $\lambda$.

### Transverse case

Otherwise exactly 128 ordinary identities form $S$, and all four
$W$ identities occur. We have $F_2=d_S L_S$ with scale fixed by
$F_2(w)=Q_*(w)$ on $W$. Since $Q_*$ is constant and nonzero there,
the opposite-root test leaves at most $2^{126}$ choices by choosing
antipodal pairs outside $W$. The identities on $S$ and $W$ determine
$F_0$ by interpolation independently of $\lambda,t$.

Set $J_S=(N-DF_0)/F_2$, a polynomial of degree four by the ordinary
identities. The discrepancy on the old ordinary word equals
$$
 u_{\rm old}-f=\frac{F_2(Y)}{M}
        \left(g_S(X)-\lambda-t(X-c)\right),\qquad
 g_S=\frac{M J_S(Y)/D+L}{X-a}.                              \tag{2}
$$
We can discard candidates that are never polynomial. The exceptional
sites in (2) have the following exact accounting.

* If $\rho\in S$ grant $a$ as part of its fiber. Otherwise polynomiality
  forces $g_S$ regular at $a$, and a hit gives the ordinary constraint
  $\lambda+(a-c)t=g_S(a)$.
* If $b_j^m\in S$, remove $b_j$ from the automatic count. The simple
  zero cancels the denominator, leaving a nonzero factor. A hit
  imposes $\lambda+(b_j-c)t=g_S(b_j)$.
* If $b_j^m\notin S$, polynomiality already imposes that equation.
  An actual hit also requires $t=g'_S(b_j)$ by differentiating the
  parenthesis. These are distinct conditions.
* Grant $c$ separately. Its hit equation is affine in $\lambda$
  alone since both slopes vanish. Exclude its solution whenever
  the equation is nonidentical and soluble.

Every other ordinary hit outside $S$ imposes
$\lambda+(x-c)t=g_S(x)$. If $h$ of the two $b_j$ have fibers in $S$,
the initial count is at most $132m-h+1$ including the grant for $c$.
There are $2-h$ compulsory polynomiality conditions. Thus a score
of $132m+1$ needs at least two conditions, counting actual extra
hits and polynomiality together. When both derivative conditions
could be present the two ordinary conditions are already compulsory.
We never need to compare two derivative conditions with each other.


## Choosing one parameter

Choose $s$ nonzero so $sH(x)$ differs from every possible transverse
slope $F_2(x^m)(x-c)/M(x)$ at each pole, including the attack slopes.
This costs at most $1+2m(2^{126}+1)$ choices. Every pole hit now
determines $t$ polynomially in $\lambda$. Its coefficients at degrees
two and three are a nonzero multiple of $(1,x)$. At different pole
sites the polynomials must be different. At the same site, two
designated labels from different populations have different quadratic
coefficients because their slopes differ. Within either population
the earlier derivative separation gives distinct constant terms.

For either type of candidate compare the required conditions as
equations for $t$ in $\lambda$. At distinct nonpole sites the linear
coefficients $-1/(x-c)$ differ. A derivative condition has coefficient
zero. A pole equation differs from all these by its quadratic term.
Thus a simultaneous pair of the kinds needed above forces a root
of a nonzero polynomial of degree at most three. The same holds for
a coincidence between designated labels. In the scalar case a score
of $132m+1$ needs two hits on $W$ or the poles taken together, which
is such a pair.

We use a sharper scalar count for this padding. Equation (5) below
holds before any derivative condition. The central occupancy has
two possibilities and the block at 32 is empty. Each remaining
even sibling block has at most $1+4+1=6$ choices, including signs.
The block containing $\rho$ has at most three since the root $\rho$
is required and its index is even. The 32 odd block occupancies
are determined by (5), with at most four orientations each. This
gives $2\cdot3\cdot6^{29}4^{32}=6^{30}4^{32}$ candidates.

Write $L_0=2m(C_0+B_0)$, $N_0=6^{30}4^{32}+2^{126}$. The forbidden
parameter count is at most
$$
 D_0=1+N_0+3\binom{L_0}{2}+3N_0(n+2)^2<6p/7.
$$
The first term handles linear dependence of the basis, the next
handles $c$ for all candidates, the third separates designated
labels and the last handles pairs of conditions. For a given
candidate there are at most $n+2$ conditions, including two
derivative conditions. This proves the exact maximum and the
construction, since $2m C_0-2^{44}>\lfloor p/2^{128}\rfloor$.

We can insist on one more property of the same $\lambda$. Compare
every designated transverse label and the labels of the two primary
families below with every single condition for every candidate.
Ignore identical polynomials in this comparison.
The number of coincidences summed over the surviving parameter
choices is at most
$$
 3N_0(n+2)2m(B_0+2^{55}+2^{51})<p-D_0.
$$
Choose a surviving parameter with no such coincidences.
The [Lean selection lemma](../../../ArkLib/Research/ProximityGap/Frontier/McaFreeIntercept.lean)
checks this simultaneous avoidance and averaging step abstractly.

## What can replace a designated line?

Consider one of the remaining transverse labels at its selecting
pole $x$. A scalar competitor would require a hit on $W$ or a
pole. None of these label equations is identical to the designated
one, even at $x$ since its slope is zero and $R_e(x)\ne0$.
For a transverse competitor any imposed nonpole condition or
any other pole hit would also be nonidentical. Thus both $b_j^m$
belong to $S$ by polynomiality. The initial count without $c$
and $x$ is at most $132m-2$. Both $c$ and $x$ must be hits.

Consequently the hit at $c$ is identical in $\lambda$. Comparing
coefficients there gives $F_2(i)=Q_*(i)\ne0$, so $i\notin S$.
By (1) the polynomial
$$
                       N-DF_0-J F_2
$$
vanishes on $S$ and $W$. At $c$ the intercept comparison gives
the same vanishing at $i$, since the $L_\lambda$ terms there agree.
This is 133 roots in degree at most 132. Hence
$$
                    D F_0=N-JF_2 .
$$
In particular $F_2$ is monic by the leading term, and at $0,1,-1$
it has the values of $Q_*$ because $J$ is nonzero there.

By the opposite-root test on $W$ the polynomial $F_2$ is even.
Its values at $1,-1,i,-i$ now all agree. Write $F_2(Y)=R(Y^2)$.
Then $R$ has distinct roots on $\mu_{128}$, and its values at
$1,-1$ coincide, as do its values at $i,-i$. We only need equality
within each opposite pair in the opposite-root test. Apply it to
$R$ on $\mu_{256}$, extending the indicator by zero. Thus
$$
             F_2(Y)=U(Y^4),\qquad \deg U=32 .
$$
The monic locator $U$ avoids $\pm1$ and takes the prescribed values
at $0,1,-1$. It has both $\omega$ and $\omega^{-1}$ as roots by
the two $b_j$.

At either pole $F_2$ gives the designated slope. The identity
$DF_0=N-JF_2$ and (1) give the message as
$$
        A/D + \frac{(X-c)F_2}{M}\,(t-\Phi),\qquad
        \Phi=\frac{B}{D}-\frac{\lambda}{X-c}.
                                                               \tag{3}
$$
Subtract the designated expression. At a pole the slope difference
vanishes and $\Phi$ has a simple pole with nonzero residue, since
$B$ is nonzero at every zero of $D$. Therefore the hit at $x$
requires equality of the two slope derivatives at $x$, equivalently
equality of the derivatives of the two degree-32 locators at $Z=1$.
In particular a replacement can compete with **at most one**
designated line, even when the selecting site varies.

### Counting locators that change occupancies

Let $c_j$ now denote occupancy of $\omega^{\pm j}$ for
$1\le j\le31$, and use superscript $*$ for the reference, where
$c_1^*=2$ and every other occupancy is one. The ratio of $U(1)$
and $U(-1)$ fixes $c_j-c_{32-j}$ for $1\le j<16$ by the second
short-relation test. Indeed the exponents of $\varphi_{4j}$ in
the comparison are changes in those differences, with squared
length at most $9+14\cdot4$. The central factor is fourth-root
torsion. Thus $c_1=2$ forces $c_{31}=1$, and parity of the degree
forces $c_{16}=1$.

Put $d_j=c_j-c_j^*$ for $1\le j<16$. Changes on siblings are
equal. Comparing products $U(1)U(-1)$ gives
$$
          \sum_{h=0}^3 d_{\min(2^h j\bmod32,-2^h j\bmod32)}=0
                  \quad(j=1,3,\ldots,15).                     \tag{4}
$$
Indeed in the group of order 32 the chord $1-\omega^{2j}$
has exponent change $2d_j$ after pairing siblings, modulo roots
of unity. Splitting even indices as in the
[product argument](mca-fiber-values.md#recovering-the-tree-from-the-two-products)
gives twice the displayed sum on each primitive chord.
To apply the first short-relation test expand
$1-\zeta^{8j}=\prod_{\ell=0}^3(1-\zeta^{2(j+32\ell)})$.
After folding indices under inversion the eight groups partition
the 32 primitive columns and all absolute exponents are at most
eight. This proves (4).

Enumerate the seven even $d_j$ in $\{-1,0,1\}$, use (4) to
determine the odd ones, and keep $d_1=0$, $|d_j|\le1$ and
$\sum_{j<16} d_j=0$ by the fixed degree.
There are 35 patterns. In each pattern the two prescribed
values at $1,-1$ fix the phase on its singleton pairs. A sign flip
at $j$ multiplies the two values by $-\omega^{-j},\omega^{-j}$.
Starting with a single count at $(0,0)$ and adding the translate
by $(1,j)$ for each singleton therefore counts the possible
orientations by parity and sum modulo 64. Summing the largest cell
of each pattern other than the reference gives **41,798**.
Within the reference pattern derivative separation forces the
designated locator itself. This leaves at least $B_0-41798$
lines that cannot be changed at any of the retained labels.

## Which primary masks are rigid?

A remaining primary label in either of the two families described
below has to be explained by a scalar candidate with the very same
pole value. Indeed the compulsory conditions for a transverse
candidate or an extra hit away from the selecting pole would give
a nonidentical equation. A transverse hit at that pole has nonzero
message slope since $F_2$ has only ordinary roots, while a scalar
hit has zero message slope. For a scalar candidate equality of the
pole values means equality of the derivatives of $E$ and $H_f L_T$
at the selecting pole, by differentiating $E=N-D F_0$.

For this paragraph index inverse pairs in the order-256 group.
Let $c_j$ be the occupancy of $\zeta^{\pm j}$ and $s_j$ the
difference of the two indicators, positive exponent first.
Our choice of padding gives a reference $E_*=H_f L_T$ with
$$
 c^*_j=
 \begin{cases}
  0 & j=32,64,96,\\
  2 & j\equiv8\pmod {16},\\
  1 & \text{otherwise}.
 \end{cases}
$$
Set $d_j=c_j-c^*_j$. In particular $d_{32}=d_{96}=0$ because
$W$ is excluded. The two [fiber value tests](mca-fiber-values.md#recovering-the-tree-from-the-two-products)
give
$$
 d_j=d_{128-j},\qquad
 \sum_{j\in\mathcal P_r}d_j+d_{64}=0
                  \quad(r=1,3,\ldots,63).                    \tag{5}
$$
Here $\mathcal P_r$ contains the six indices obtained by doubling
$r$ zero through five times and folding modulo 128 under inversion.
For clarity, the product comparison has primitive exponents
$\sum_{\mathcal P_r}(d_j+d_{128-j})+2d_{64}$, with absolute value
at most 16. Indeed the reference total is 12 on each path and the
other total is between 0 and 28. The resulting zeros give all path
parities. The ratio comparison for $i\varphi_j$ then has exponents
$d_j-d_{128-j}=c_j-c_{128-j}$ with squared length at most 252
and product in $\{1,-1\}$. For the latter assertion the parity of
$\sum_{j<64}(c_j-c_{128-j})+c_{64}$ is fixed by the degree.
This uses the parity-constrained test at squared radius 257,
also rerun by the verifier.

Impose one condition on $E_*$. In each quartet
$$
       \{j,128-j,\ 64-j,64+j\},\qquad 1\le j<32,\quad 8\nmid j,
$$
at least one of the two indicated sibling pairs has equal signs.
We show this prevents all derivative collisions. Equality at the
positive pole gives formal equality of the signed derivative sums
by the [derivative certificate](mca-derivative-pole.md#counting-values-including-the-carries).
The root signs both vanish since $c_{64}$ is even by (5) and
degree parity. The differences divided by two have absolute value
at most one and belong to the certified lattice since the two
sibling differences have matching parity. The negative pole simply
exchanges siblings.

Here are details of the formal argument. Put
$C_j=(1+\zeta^j)/(1-\zeta^j)$. At the leaves the two coefficients
on siblings must be negatives of one another, since the contributions
from every ancestor are opposite by $2C_{2j}=C_j-C_{128-j}$ and the
odd columns are formally independent. If the two reference signs
were equal, the two changes are of the same weak sign. Both changes
are therefore zero. By (5) the other sibling pair in the quartet
has the same occupancy change, since paths through the two pairs
agree above that level after folding. Its occupancy is thus also
unchanged. Its sign changes are zero or of absolute value two.
The latter is impossible by binary dominance on a leaf path.
In detail the weight of a change of two at that level exceeds
the sum of all possible ancestor changes, each of magnitude at
most two at successively halved weights. Once that entire level
is cleared we apply the argument to the next one. When comparing
paths the already cleared lower levels all contribute zero.
This handles valuations zero, one and two.

Let $r=c_{64}$ and let $x_1,x_2$ be the two sibling-block changes
at valuation four. The two valuation-three blocks below each have
change $-r-x_j$ by (5). Comparing degrees yields
$$
           0=r+2(x_1+x_2)+4\sum_{j=1}^2(-r-x_j)
            =-7r-2(x_1+x_2).
$$
Thus $r=0$ since $|x_j|\le1$. The valuation-three reference blocks
are doubled, implying $x_j\ge0$, so both vanish. Fixed-occupancy
derivative separation finishes the proof of rigidity.

### A pair of subspaces exchanged by no common symmetry

Freeze the sign at 112 positive. In the first family choose equal
signs within each of the 56 variable sibling pairs, reversing an
even number of whole pairs. These $2^{55}$ masks have the required
phase because the indices of each pair sum to 128. Write
$Z_1=Y-Y^{-1}$. For equal positive signs a pair contributes
$$
          (Y-\zeta^j)(Y+\zeta^{-j})=Y(Z_1-\zeta^j+\zeta^{-j}).
$$
Reversing both signs negates the root in $Z_1$. From any starting
mask reverse one fixed pair together with each other pair in turn.
The 55 resulting differences are independent by evaluation at the
original roots of the other 55 pairs. Those roots and their negatives
are distinct across pairs, since the two preimages under $Y-1/Y$
are $Y,-1/Y$. The differences after dividing by $D=Y^2Z_1$ span
the space of message differences
$$
       H(Y-\zeta^{112})Y^{54}K[Z_1]_{\le54}.
$$
Indeed monicity cancels the top term of the degree-56 products
and even parity cancels the constant term.

For the second family start with all positive signs and reverse
the individual indices $1,6,125,124$. They sum to 256 and lie in
four different quartets. Freeze the four affected pairs, whose
degree-eight locator we denote by $B_1(Y)$. Make an even number of
whole pair reversals on the other 52 pairs. These $2^{51}$ masks
still satisfy the quartet condition. Their analogous differences span
$$
       H(Y-\zeta^{112})B_1(Y)Y^{50}K[Z_1]_{\le50}.
$$
The intersection of the two spaces is zero. Otherwise $B_1/Y^4$
would be a rational function of $Z_1$ and invariant under
$Y\mapsto-1/Y$, but its roots on the four changed pairs violate
that invariance. Both spaces together therefore give 106 dimensions
inside $H(Y-\zeta^{112})K[Y]_{\le108}$.

## The field after deletion and reselection

Allow $2^{44}$ deletions. A primary mask or line loses its two-label
property only after $2m-1$ losses. Put $l=\lfloor2^{44}/(2m-1)\rfloor$.
Each of the two primary families still has a starting mask and all
the neighboring pair reversals above with repeated labels. Each
missing mask spoils at most 56 starting choices and $56l<2^{51}$.

A repeated primary message puts all message differences in $V$.
Indeed the difference of two labels for that one message gives
zero polynomial with nonzero label difference, which lets us
cancel any other label difference. Thus $V$ contains the two
primary spaces. For any subspace $V'$ of codimension at most 47,
at least 59 dimensions of their sum survive in $V'$. Within the
same fixed multiplier, multiplication by $Y$ puts the original
space and its translate in degree at most 109. Since $2\cdot59>110$,
there are nonzero $g,Yg$ in $V'$, so $K(V'/V')$ contains $K(Y)$.

At least $B_0-41798-l=6249657>2^{22}$ distinct forced lines
retain two labels apiece, with both signs still represented at
each variable index since $41798+l<4194296$. An affine space of
dimension $r$ contains at most $2^r$ distinct reference-pattern
locators by splitting at a varying pair into its two proper root
hyperplanes and using induction. Thus the monic $Q_e$ still span
at least 24 linear dimensions. The corresponding slopes and
intercepts relative to a primary message belong to $V$. Under
multiplication by $C$ and projection away from the scalar direction
$M K(Y)$, they give the two independent copies $qQ_e,-L_\lambda Q_e$
by (1) and the slope formula. Thus $V'$ contains a nonscalar element.

Divide this element by $g$. A quadratic numerator over $K(Y)$
divided by $M$ can be invariant under negation only when it is
scalar over $K(Y)$. Indeed the cross-multiplied identity has
degree at most four in $X$, below $[K(X):K(Y)]=m$. It is therefore
a polynomial identity with coefficients in $K(Y)$, and $M(X)$
is coprime to $M(-X)$. This proves the claim. Every nontrivial
subgroup of the cyclic dyadic Galois group over $K(Y)$ contains
negation, so the ratio field is $K(X)$.

The slopes of degree $k-1$ exclude a common zero at infinity.
The only possible common finite roots of the surviving slopes
are $c$ and the fixed $G$ fibers away from $b_1,b_2$. The first
primary space has no common zero there. This proves the gcd claim.
A common agreement site would annihilate $V$ by its definition.

### The sharp contraction threshold

Here is a stronger version of the dimension argument. Divide out
$G$ from each $Q_e$ and regard the result as a polynomial in $Z$.
For any set of $s$ variable indices in one phase, these monic
polynomials $\sum_{j=0}^s a_j Z^j$ have a common constant term,
common values at $\pm1$ and one further linear constraint
$$
             a_{s-1}+a_1/a_0
                    =-\sum_{j\ {\rm variable}}(\omega^j+\omega^{-j}).
$$
This is the sum of the roots and their reciprocals with a minus sign.
For $s\ge12$ the four constraints on monic polynomials are
independent, as seen by first varying the constant and the two
middle coefficients at 2 and 3 and then the coefficient at $s-1$.
Thus the affine dimension is at most $s-4$.

The verifier starts with the twelve indices
$2,5,11,13,15,21,24,27,28,29,30,31$. In each of the 128 phases
there are 30 to 34 masks. In the coordinates $(a_1,\ldots,a_8,1)$
there are three disjoint bases of nine rows each. These coordinates
suffice since $a_{11}$ is determined and the two pole values then
determine $a_9,a_{10}$. Order the masks by $1583b\bmod4096$ for
the reversal bits $b$ in increasing index order, least significant
first. Take a greedy basis and remove it, three times.

In the coordinates of any of these bases every nonzero functional
supported on at most two coordinates is nonzero on at least eleven
rows. The verifier takes every pair of columns, counts the rows
zero on both, then adds the largest multiplicity of a projective
ratio among the rest to bound the number of vanishing rows.
This calculation remains valid over $K$ since proportionality of
two nonzero vectors is preserved by extension. A functional
nonzero on at most eight rows would have support at most two
in at least one of the three bases. Consequently any proper
affine hyperplane misses at least nine rows.

Now add one variable at a time, keeping all phases. Within a phase
the two children each span a hyperplane of the allowed affine space
by induction and multiplication by the fixed linear factor.
They are distinct because the two orientations have different
roots, and every locator from one side is nonzero at the new root
of the other side. A hyperplane cutting both children properly
misses at least twice the previous bound. One containing a child
misses the other child entirely, which suffices by the lower bound
30 at the start and doubling of the minimum population. Thus every
hyperplane in the final phase misses at least
$9\cdot2^{18}>41798+l$ masks. The surviving repeated $Q_e$
have full linear span dimension 27.

Take the 106 primary dimensions and independent lifts of the two
27-dimensional copies modulo the scalar direction, obtaining a
space $U\subseteq V$ of dimension 160. If $V'$ has codimension at
most 53, write $W'=U\cap V'$. It has dimension at least 107,
including at least 53 scalar dimensions. After removing the fixed
primary factor these scalar polynomials have degree at most 108.
Their ratios generate a subfield of index at most two in $K(Y)$.
Indeed a space of dimension $r$ giving ratios through a map of
degree $d$ needs degree at least $(r-1)d$. To see this, divide
the space by a nonzero member. The common bound on the pole divisor
of the ratios has degree at most 108, and pulling back the common
pole divisor from a Lüroth coordinate multiplies its degree by $d$.
On the projective line a divisor supporting $r$ independent
functions has degree at least $r-1$.

Write $\mathcal L=K(W'/W')$. A nonscalar ratio breaks negation as
above, so $\mathcal L K(Y)=K(X)$. A proper $\mathcal L$ could thus
only have index two. Its involution preserves $K(Y)$ since that
field would have degree two over the field of scalar ratios.
It normalizes the rotation group, hence preserves its pair of
fixed points $0,\infty$. The scaling involution is already excluded.
This leaves $X\mapsto\eta/X$.

In this case there are at most 55 scalar dimensions in $W'$ by
the degree bound, so the image modulo scalars has dimension at
least 52. Divide by a fixed scalar member. As rational expressions
in a formal variable over $K(Y)$ the resulting functions have
quadratic numerator and denominator $M$, up to scalar factors.
Use the two simple poles $b_1,b_2$ as coordinates modulo scalars.
Each coordinate has dimension at most 27. Indeed evaluation of
$q F_1-L_\lambda F_2$ at a fixed $b_j$ is a constant combination
of two members of the same 27-dimensional locator space,
followed by a fixed scaling in $K(Y)$. Thus some member has a pole
only at $b_1$, and another only at $b_2$. As before, cross
multiplication has degree at most four, so invariance under
inversion is an identity in the formal variable, with the induced
action on the coefficient field. It would have to fix both
$b_1$ and $b_2$, impossible since their squares differ. This proves
the assertion through codimension 53.

At codimension 54 the original designated messages themselves
admit a proper-field contraction. Project their residual space
modulo the scalar direction. Its image has dimension at most 54
by the two locator copies, and at least 54 by the repeated lines.
The kernel consists of scalar messages, whose ratios lie in $K(Y)$.
This gives sharpness for the construction.

### An independent argument using only the extra lines

There is another way to see why the quotient fails, which uses
just these repeated lines and allows codimension ten. The differences
of their slopes span a space $U_0$ of dimension at least 23.

With two labels on each line we can interpolate its intercept and
slope. Taking differences between lines puts both $U_0$ and
$\Phi U_0$ in $V$ by (3). Requiring $g\in U_0$ and $\Phi g$ both
to lie in $V'$ costs at most 20 dimensions. Choose two independent
such $g$. Their ratio is a nonconstant $G_0(X^{4m})$ of degree at
most 32 in $X^{4m}$. Thus $K(V'/V')$ contains both $G_0(X^{4m})$
and $\Phi$.

For completeness, these functions generate $K(X)$. At zero and
infinity $\Phi$ has poles of order $m$, all its other poles being
simple. At infinity
$$
 \Phi=\gamma X^m(1+(a+c-b_1-b_2)/X+O(X^{-2})),\qquad \gamma\ne0 .
$$
Indeed $\Phi=(M/q)(N/(DQ_*))-P_*/R_*-\lambda/(X-c)$.
Change target coordinates on $G_0$ so it has a zero of order
$r\in[1,32]$ at infinity. Then $G_0(X^{4m})\Phi^{4r}$ minus its
limiting value has order one there. A Lüroth generator of this
field is therefore unramified at infinity. Every other point in
that fiber must have a pole of $\Phi$ of order at least $m$, so
only zero is possible, also unramified. The generator has degree
at most two.

In degree two the involution exchanges zero and infinity and has
form $X\mapsto \eta/X$. Comparing $\Phi$ with its transform at
infinity, the two regular remainders contribute only terms of order
at least $m$ after dividing by $X^m$. The factors depending on $Y$
also have corrections of order at least $m$. Thus $M/q$ and a
nonzero constant times $(M/q)(\eta/X)$ coincide to order at least
$m$ at infinity. These rational functions have degree two, so they
are identical up to that constant. The involution would preserve
both $\{a,c\}$ and $\{b_1,b_2\}$. It must exchange each pair since
neither is antipodal. This would force $ac=b_1 b_2$, excluded by
the choice of $c$. Hence the field is full.


## How an unrestricted witness would have to look

Suppose an arbitrary polynomial beats the maximum by at least one.
Multiply the templates by $X$, including on the poles, so they
are all cubic. If any 129 fibers together have at most $m-4$
template discrepancies, take $T$ to be the locator of those
discrepancies. On each of these fibers $TXCf$ agrees identically
with the multiplied template. Both sides reduce to degree below
$m$ there. The coefficient vector of $TXCf$ in $X$ modulo $X^m-Y$
has degree at most 128 in $Y$, since $\deg(TXCf)\le129m-1$.
The same quotient-space argument as for eligible messages forces
$XCf$ to be cubic, then $Cf$ quadratic, impossible.

Thus every 129 fibers have at least $m-3$ discrepancies. Averaging
over subsets of any 133 fibers gives at least
$\lceil133(m-3)/129\rceil=4324357$ discrepancies there.
The repair at $c$ can restore just one hit. To reach $132m+1$
requires at least $4324357-m=130053$ hits outside that set.
Keeping all five extra fibers in the interpolation at once gives
the stronger [bound of 8,388,599](mca-diagonal.md#consequences-for-the-mca-problem)
in the statement. The smaller estimate has the separate Lean
check below.

## Verification boundary

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaFreeIntercept.lean)
proves the selection lemma for lists of nonzero polynomials of
degree at most three and the dispersion inequality from the local
discrepancy bound. The [event lemma](../../../ArkLib/Research/ProximityGap/Frontier/McaTransverseLine.lean)
is separate. Run the arithmetic checks from the checkout root with

```sh
uv run --python 3.12 --with python-flint python scripts/probes/probe_mca_free_intercept.py
```

The algebraic construction, reduction to the tested relations,
classification of coincidences and function-field argument are
written proofs. The derivative separation uses the separate
[existing certificate](mca-derivative-pole.md).
