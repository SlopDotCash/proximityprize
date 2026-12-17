# A triangular bound on order-four local contact rank

The [ring identities](../../../ArkLib/Research/ProximityGap/Frontier/TriangularContact.lean)
and [integer allocation](../../../ArkLib/Research/ProximityGap/Frontier/TriangularAllocation.lean)
bound the rank of one interpolation matrix. The use of a received
ordinate is purely local. It imposes no fibre condition or regularity
assumption on a received word. The separate saturated-contact argument
concerns a separant along a solution of a differential equation.
Here the task is to construct that equation.

The [local matrix theorem](../../../ArkLib/Research/ProximityGap/Frontier/TriangularLocalRank.lean)
specializes this to the actual order-four coordinates at arbitrary
received values, and the [stacked constraints](../../../ArkLib/Research/ProximityGap/Frontier/TriangularStack.lean)
give a lower bound on the kernel dimension at all sites simultaneously.
These two steps have Lean proofs. The global order-four application and
its budget calculations still require separate work.

## Contact bound

Let $R$ be a commutative ring with elements $T,Z_0,\ldots,Z_4$ and
let $f$ be any additive map to a vector space over a field, killing
multiples of $T^m$. In particular one can take $R$ to be the polynomial
ring and read all coefficients in degrees below $m$ in $T$.
Use the translated forward chart
$$
  Y_0=T Z_0,\qquad Y_j=Z_{j-1}+T Z_j\quad(1\le j\le4).
$$
Write $e=(b,i,j,a,r)$ for jet exponents and put
$x=i+j+a+r$, $t=b+x$, $p=i+2j+3a+4r$. Allow
$t\le V,\ p\le W,\ r\le c,\ x\le X(t)$, with any function $X$.
The output is the span of $f(T^\ell Y^e)$ for all such exponents
and **all** $\ell\ge0$.

Set $z=W-p$ and $C=c-r$. For each gain $1\le d\le m-b$ put
$$
 u=\max(\lceil d/4\rceil,\lceil(d-C)/3\rceil),\qquad
 v=\max(0,\lceil(d-i-u)/3\rceil,\lceil(d-i-u-C)/2\rceil),\qquad
 g=(d-i-j-z)_+.
$$
Count this gain if
$$
 u\le b,\quad x+u\le X(t),\quad g\le\min(a,C),\quad u+v+g\le z.
$$
The upper bound is
$$
 \sum_e\big[(m-b)_+-\#\{\text{counted gains at }e\}\big].
$$

## Why the reduction works

The fifteen homogeneous pivot identities of
[Taylor compression](taylor-compression.md) can be used directly in
the forward chart. Write $V_j=\sum_{l=0}^j(-1)^lT^lY_l$.
The substitution telescopes to $(-1)^jT^{j+1}Z_j$.
For example, $V_3^2-V_2V_4$ is divisible by $T^8$. Its expansion has
first term $-T^3Y_0Y_3$. After changing sign and cancelling $T^3$
as a formal polynomial identity we obtain a pivot for $Y_0Y_3$ with
order five, three extra units of weight and one extra last derivative.
These identities are polynomial identities over the integers. Evaluating
them in $R$ requires no cancellation hypothesis on $T$.

Products add the guaranteed orders and the resource requirements.
Every correction term is later in lexicographic order on
$(p,j+3a)$, and retains the total degree. The expansion may shift
the parameter exponent upwards, which is why the unrestricted power
convention is useful. Inducting from the last columns backwards
expresses every column in terms of the first $(m-k)_+$ powers of
each jet with a pivot of order $k$. This is an upper bound, so it
does not require a proof of exact rank or linear independence.

For an accepted $d$, spend $g$ special pivots and put
$u'=u-g$, $v'=v-g$, $N=d-u-v-2g$. The remaining slots are
$u'-v'$ of the first ordinary family and $v'$ of the second family.
Spend $\min(N,v'+\min(v',C-g))$ units of $N$ on the second family
and the balance on the first. The first family consumes that many
copies of $Y_1$. The second can use the available $Y_1,Y_2$ in any
mixture, consuming at most its allocation. The inequalities above
give enough slots and bound the sum of the three resource costs.
This produces order $b+d$. Counting the distinct accepted gains
up to $m-b$ cannot exceed the largest attained gain.

## Numerical interpretation and remaining gaps

For each fixed $u\ge1$, the least-index condition on $d$ has only
seven cases. For $u\le C$ write $d=4u-\eta$ with $0\le\eta\le3$.
For $u>C$ write $d=3u+C-\eta$ with $0\le\eta\le2$.
In all cases write $G=d-i-j-z$ and impose $G\le a,C$.
For both $q=z-u$ and $q=z-u-G$, require
$q\ge0,\ d-i-u\le 3q,\ d-i-u\le2q+C$.
These implement $v+g\le z-u$ exactly. For ordinary and linearly
clipped supports the baseline and seven savings counts are bounded
polytope counts in six integer variables.

The [order-four replay](triangular-count.md) substituted these
counts and source moments in the tangent and separant profile
verifiers. All four charges matched, including the rate-1/8 separant
profile at 312,360,050 agreements with primary contact margin 53.
This reuses the generic rational cone arithmetic and the previous
quotient and incidence checks. The production counts use external arithmetic.

The initial single-site bound does not gain from the finite coefficient
cutoffs in any of those four profiles. After translating to zero,
$t\ge m+W$ gives $b\ge m$, hence automatic vanishing. On all smaller
degrees the least coefficient width exceeds $m$, even with the
early contact allowance. This observation does not rule out savings
from simultaneous constraints at many sites.

The [order-three specialization](triangular-three.md) gives numerical Lean bounds. A fourth-order Lean endpoint still needs verified efficient evaluation
of the large integer counts, the specific global quotient construction
including losses and refunds, and the geometric incidence argument
that charges the remaining solution families. A single fourth-order
interpolation certificate alone has no adequate list-size guarantee
at the sponsor budget. None of these local results identifies an
exact first failure.
