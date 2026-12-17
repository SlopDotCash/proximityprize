# Simultaneous Taylor rank with a finite coefficient cutoff

For one jet monomial the same polynomial in $X$ supplies Taylor
coefficients at every site. If its degree is small, counting the
coefficients once can cost less than counting local conditions at
every site. This written argument makes the comparison on groups of
monomials that respect translation by arbitrary received ordinates.

## 1. The rank bound

Work over a field $F$ with $n$ distinct sites $a$ and values $y_a$.
Use nonnegative integer support caps $v,W,c$, positive multiplicity $m$,
and $D=k-1$. Write a jet monomial as
$$
 Y^\alpha=Y_0^{t-x}Y_1^iY_2^jY_3^aY_4^r,\qquad
 x=i+j+a+r,\qquad h=i+2j+3a+4r.
$$
Here the exponent $a$ is a summation index independent of the site.
The caps are $t\le v$, $h\le W$, $r\le c$. For a strict integer cutoff
$L$ allow coefficient polynomials in $X$ of dimension
$$
 u_{t,h}=(L-Dt+\epsilon h)_+,\qquad \epsilon\in\{0,1\}.
$$
The primary source uses $\epsilon=0$ and the auxiliary source uses
$\epsilon=1$. At a site $a$ the test is substitution modulo $T^m$ by
$$
 X=a+T,\qquad Y_0=y_a+TU_0,\qquad Y_j=U_{j-1}+TU_j\quad(1\le j\le4).
$$
Write $E$ for the map stacking these tests on the finite source.
Let $R$ be an upper bound on the rank at a single site with **all**
powers of $X$ allowed under the same jet caps. One can use the
[compressed Taylor rank](compressed-contact.md#which-rank-is-exact).

On the board $0\le t\le v$, $0\le x\le\min(t,W)$ take any subset
$\mathcal B$ closed upwards in each coordinate within the board.
For an integer $b$ put
$$
 \lambda(b,c,r)=\max\left(0,\left\lceil b/5\right\rceil,
             \left\lceil(b-c+r)/4\right\rceil\right).
$$
Then
$$
 \boxed{\displaystyle
 \operatorname{rank} E\le nR-\mathcal G,\qquad
 \mathcal G=\sum_{(t,x)\in\mathcal B}
   \sum_{\substack{i+j+a+r=x\\h\le W,\ r\le c}}
    \left[n\lambda(m-t+x,c,r)-u_{t,h}\right].}              \tag{1}
$$
One may replace $\lambda$ inside this sum by
$\max(\lambda,m-t+h-W)$. One may also replace each width by any upper
bound, for example $(L-Dt+\epsilon W)_+$. The empty selection gives
the ordinary local estimate.

## 2. A coefficient constraint in the kernel

Translate the site and ordinate to zero. Take a polynomial
$P(T,Y_0,\ldots,Y_4)$ of last degree at most $c$ whose substitution
has order at least $b$ in $T$. Every coefficient at $Y_4^r$ in
$P(T,0,Y_1,\ldots,Y_4)$ is divisible by $T^{\lambda(b,c,r)}$.

Indeed, change variables from $Y_0$ to
$V=Y_0-TY_1+T^2Y_2-T^3Y_3$. This leaves the last degree cap intact.
After substitution $V=-T^4Y_4+T^5Z$ with $Z=U_4$. The coordinates
$Y_1,\ldots,Y_4,Z$ are independent since the map from $U_0,\ldots,U_4$
has triangular inverse over $F[T]$ and preserves divisibility by $T$.

Group terms $T^j V^uY_4^r$ with coefficients in $F[Y_1,Y_2,Y_3]$
by $a=j+4u$ and $\ell=u+r$. Their combined image is
$$
 T^a\sum_u C_u(-Y_4+TZ)^uY_4^{\ell-u},\qquad
 \max(0,\ell-c)\le u\le\min(\ell,\lfloor a/4\rfloor).
$$
A monomial $T^{a+s}Y_4^{\ell-s}Z^s$ determines the two indices
$a,\ell$, so distinct groups cannot cancel. In a nonzero group,
$\sum_u C_u(-1+z)^u$ is nonzero by its highest degree. After removing
the factor $(-1+z)^{\max(0,\ell-c)}$, a unit at zero, the remaining
degree bounds the order there. Hence
$$
 b\le a+\lfloor a/4\rfloor-\max(0,\ell-c).                \tag{2}
$$
When $Y_0=0$, the term with indices $j,u,r$ is divisible by $T^s$
for $s=j+u$. Its last exponent is unchanged. Since
$a=s+3u\le4s$ and $\ell=u+r$, (2) gives $b\le5s$ and
$b\le 2s+2u+c-r\le4s+c-r$. This proves the coefficient constraint
in every characteristic.

## 3. The local rank lost by deleting a layer

In translated coordinates let $\mathcal R(t,x)$ be the enlarged
local rank on homogeneous jet degree $t$ with at most $x$ factors
from $Y_1,\ldots,Y_4$. Set $\mathcal R(t,-1)=0$. The caps $W,c$ remain
in force. Every input factors as $Y_0^{t-x}P$ with $P$ homogeneous of
degree $x$. Substitution of the common factor gives $T^{t-x}U_0^{t-x}$,
so membership in the kernel requires contact at least $b=m-t+x$ for $P$.

The terms of $P$ surviving at $Y_0=0$ are precisely the new layer.
By §2 their coefficients in the kernel vanish in the first
$\lambda(b,c,r)$ orders. The corresponding input monomials are
independent modulo the kernel and the previous layer together, since
the previous layer has zero projection onto these coefficients. Thus
$$
 \mathcal R(t,x)-\mathcal R(t,x-1)\ge
 \sum_{\substack{i+j+a+r=x\\ h\le W,\ r\le c}}\lambda(b,c,r).       \tag{3}
$$
All input powers of $T$ may be truncated at $m$ here.

For the optional improvement, group terms $T^sY^\alpha$ of $P$ by
$y=h-s$. After substitution each output $T^jU^\beta$ has
$\mathrm{wt}(\beta)-j=y-x$, so groups have disjoint outputs.
A group has input $T$ degree at most $W-y$ and output $T$ degree
at most $W-y+x$. If $b>W-y+x$, the group in a kernel element has
zero image even before truncation and thus vanishes by invertibility
over $F(T)$. This forces $s\ge b-x+h-W=m-t+h-W$ as claimed.

Alternatively, if $\rho(b,x,W,c)$ denotes the exact enlarged homogeneous
rank at degree $x$ and multiplicity $b$, taken to be zero for $b\le0$,
the common factor gives
$$
 \mathcal R(t,x)=\rho(m-t+x,x,W,c).
$$
Every homogeneous polynomial of degree $x$ under those caps is allowed
after factoring. Hence exact differences may replace the entire inner
sum in (3) whenever available.

## 4. Combining the sites

Split the finite source along $\mathcal B$. Enlarge the complementary
part by allowing all coefficient powers. Translation in $Y_0$ only
lowers $t$ at fixed $x$, so this enlarged part is translation invariant
by upward closure in $t$. Translation in $X$ also preserves it.
At a translated site, homogeneous degrees $t$ have disjoint output
supports since substitution preserves total degree in $U$.
For each $t$, closure in $x$ leaves an initial segment of layers.
Consequently the local rank of the enlarged complement is bounded by
$R$ minus the sum of (3) over $\mathcal B$, by telescoping each row.

The stacked rank on the complement is at most the sum of those local
bounds. The selected part of the original finite source contributes at
most its dimension, the sum of $u_{t,h}$ over its monomials counted
once over the whole grid. Adding proves (1). Upward closure is essential
to this proof. Selecting isolated positive summands may let translation
from retained layers reintroduce the deleted coefficients.

## 5. Compatibility with interpolation and quotient cancellation

Write $Z,P,U$ for the number of jet monomials and the sums of $t,h$
over the support. In the [primary test](coupled-incidence.md#1-fields-degrees-and-the-primary-input),
use $Dv_4<L_4$ as before. The dimension requirement becomes
$$
       L_4 Z_4-DP_4-nR_4+\mathcal G_4>L_4.
$$
The remaining primary hypotheses, including the contact inequality,
are unchanged.

For the auxiliary test use $L=mA$, $Dv\le mA$, and $\epsilon=1$.
Here $A$ is the required number of hits. The source dimension is
$S_0=mAZ-DP+U$. We give a kernel proof for the
[quotient chain](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank)
so no intermediate rank estimate is subtracted.

Fix a nonempty primitive product $G$ of jet degrees $(d,w,q)$, where
$q$ is the last degree. Write $\Delta=\Delta_*(G)$ for the degree
with monomial weight $\deg_X+Dt-h$ and $g_a$ for its local orders.
Suppose every retained trajectory has a set of $A$ hits on which the
sum of $g_a$ is at most $\Delta+\gamma$, with common $\gamma\ge0$.
At stage $i$ use caps $(v-id,W-iw,c-iq)$, strict cutoff
$L_i=mA-i(\Delta+\gamma)$ and thresholds $(m-ig_a)_+$.
Write $V_i$ for the finite source, $S_i$ for its dimension and $K_i$
for the kernel of its simultaneous tests. Negative caps give empty
support. Each element of $K_i$ vanishes identically on every retained
trajectory since at its hits the total order is at least $L_i$ and
its specialized degree is strictly smaller if nonzero.

Suppose at each stage every element of $K_i$ is divisible by $G$.
Primitivity and Gauss's lemma allow division in the polynomial ring
even if divisibility was tested over $F(X)$. Additivity of all degrees
puts the quotient in the next caps at strict cutoff
$L_i-\Delta=L_{i+1}+\gamma$. Denote this enlarged source dimension by
$B_{i+1}$. Additivity of local orders puts each quotient in its kernel
at the next thresholds. That enlarged kernel intersects $V_{i+1}$
in precisely $K_{i+1}$. Projecting to the quotient by $V_{i+1}$ gives
$$
 \dim K_i\le\dim K_{i+1}+B_{i+1}-S_{i+1}.
$$
Summing through the first empty support yields
$$
 mAZ-DP+U-nR+\mathcal G
 \le\dim K_0\le\sum_{i\ge1}(B_i-S_i).
$$
Thus a strict excess of the left side over any valid upper bound on
the width loss produces an equation outside the multiples of $G$.
This uses only the initial simultaneous rank estimate. The width
bounds in (17) of coupled incidence and the alternatives of
[shared contact](shared-contact.md#3-incorporating-the-alternative-in-the-telescoping-test)
apply without modification.

## 6. Summing a selected suffix

For $2x\ge W$ and fixed $r$, put $q=W-x-3r$. If $q<0$ the layer is
empty. Otherwise $j+2a\le q$ ensures $j+a+r\le x$, so the number of
monomials is
$$
\sum_{a=0}^{\lfloor q/2\rfloor}(q-2a+1)=\lfloor(q+2)^2/4\rfloor.
$$
This permits grouping the conservative
width $(L-Dt+\epsilon W)_+$ and the basic $\lambda$ by $x,r$.

For $C=c-r$ and $b>0$ the sum of $\lambda(s,c,r)$ over $1\le s\le b$
uses $\lceil s/5\rceil$ through $5C$ and $\lceil(s-C)/4\rceil$ thereafter,
by comparing the unrounded arguments. Extend this sum by zero at
nonpositive $b$. Two prefix values then sum the coefficient constraint
over any interval in $t$ at fixed $x,r$. The width sum is a truncated
arithmetic progression. These formulas compute a chosen upward-closed
set without any assumption that its boundary is optimal.

## 7. Choosing and summing the discarded set

The [verifier](../../../scripts/probes/fourth_order_lists/simultaneous_rank.py)
uses $n=2^{30}$ and $\Lambda=L+\epsilon W\ge Dv$. At fixed $x$ it takes
all $t\in[x,v]$ if $5D\le n$. Otherwise it keeps in the discarded set
just the suffix satisfying
$$
 (5D-n)t>5\Lambda-n(m+x).
$$
This last test compares the width bound with the first unrounded
height. Starting at $\min(v,W)$ and decreasing $x$ through
$\lceil W/2\rceil$, stop before the first empty suffix or nonpositive
contribution. The set so obtained is closed upwards. Increasing $x$
at fixed admissible $t$ only weakens the strict test, and at a larger
$x$ the loop has already accepted the entire corresponding suffix.
We need no optimality of the stopping rule.

Write $S_d(a)=\sum_{i=1}^{a}\lceil i/d\rceil$ with empty sum zero.
For $C=c-r$ the prefix in Section 6 is
$$
 H(a,C)=
 \begin{cases}
 S_5(a)&a\le 5C,\\
 C(C+1)/2+S_4(a-C)&a>5C .
 \end{cases}
$$
Indeed $S_5(5C)-S_4(4C)=C(C+1)/2$. Split the sum over $r$ at
this switch. On each side the product of $H$ with the monomial count
is a polynomial of degree at most four on each residue class modulo
four. For a progression of length $l$ with values $f(0),f(1),\ldots$,
Newton interpolation and the hockey-stick identity give the exact sum
$\sum_{j=0}^4\binom{l}{j+1}\Delta^j f(0)$. Short ranges are summed
directly.

Running `python3 -B scripts/probes/fourth_order_lists/simultaneous_rank.py`
checks both prefix formulas against direct sums, compares (3) including
its optional improvement with 270 Taylor matrix differences modulo
65537 and reproduces 32 finite sums by direct enumeration. Sixteen of
those sums give a strict gain. A positive gain alone does not determine
a list threshold. The [clipped support calculation](clipped-rank.md)
uses the exact complementary rank instead of estimating each difference.

[TaylorLayerRank.lean](../../../ArkLib/Research/ProximityGap/Frontier/TaylorLayerRank.lean)
proves the linear algebra in (3), the simultaneous estimate and a
combined version from the relation constraints at the largest active
layer. The Taylor substitution, translation stability and the specific
coefficient constraints of Sections 2 and 3 still require the arguments
above.
