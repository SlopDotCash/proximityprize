# Weighted discriminants and adaptive interpolation at quarter rate

Let $n=2^{30}$, $k=2^{28}$ and $D=k-1$. For every injective grid
over a prime field $p\ge P_{\rm BLS}$ and every positive interleaving
width, at most $\lfloor p/2^{128}\rfloor$ words can agree with one
centre on at least **474,369,421 sites**. Thus **599,372,403 errors**
are safe and the first failure is at least **599,372,404**, up
12,974 from the [tilted quadratic](tilted-quarter.md).
This is a computer-assisted written proof. The exact crossing is open.

The difficult case is the last quadratic. Its largest derivative
weight is twelve, and every monomial at that weight uses at least
four positive slots. A fourth variation would have allowance
$3A-4D+12$, worse than the ordinary allowance $\gamma=A-D+4$.
Instead we extract a bivariate coefficient whose zeros reveal
**where** high contact can occur. A discriminant controls the cost
of increasing interpolation orders at those sites. Factoring first
keeps the estimate valid for repeated factors. Two refinements matter
in the calculation. We only need independence of the highest weight
columns modulo the others, and a zero of a vertical factor can be
charged at a different rank slope.

## Reduction and local estimates

Use [the same primary, Early, Middle and Late supports and tests](tilted-quarter.md#interpolation-and-the-four-deletion-stages)
with $A=474369421$. The primary cutoff is $1089615343410$ with
margin $11798885456169467555894$. The three minimum margins in
order are $5319696161846913823$, $199611214617370947110739$ and
$76441880933938187054867580$. Of the 601 remaining triples only
$(17,12,2)$ dominates that triple. We show it always admits deletion.

Let $G$ be the current primitive squarefree product in that case,
over the packed coefficient field. Write $t,x,w$ for total jet
degree, positive-slot degree and derivative weight of a monomial.
Let $\mu$ be the maximum of $t+4x$ in $G$, and $\Delta$ its
discounted degree with weights one on $X$ and $D-i$ on $Y_i$.
Set $e=\Delta+12-17D\ge0$. Choose a weight-twelve positive-slot
monomial of **minimum length** $r$, and let $B(X,Y)$ be its
coefficient with $Y=Y_0$. Then
$$
 4\le r\le12,\qquad 5r\le\mu\le65,\qquad
 \deg_Y B\le17-r,\qquad H(B)\le(17-r)D+e,
$$
where $H$ uses weights $1,D$. Indeed $w\le3x+2$, $x\le w$
and $t\le17$. The height inequality uses the discount twelve.

At site $(a,y_a)$ write $g_a$ for the forward substitution order
of $G$, and $\nu_\lambda(B)$ for the minimum of $\lambda b+j$
over terms $T^bU^j$ of $B(a+T,y_a+U)$. Weighted initial forms
multiply, so this multiplicity is additive. We will use
$$
                g_a\le\phi+\nu_\lambda(B),\qquad g_a\le29.       \tag{1}
$$

| $r$ | $\lambda$ | $\phi$ | $\beta$ for the global estimate |
|---|---:|---:|---:|
| 4 | 2 | 0 | $3/4$ |
| 5 | $15/7$ | $6/7$ | $3/4$ |
| 6 | 3 | 0 | $7/8$ |
| 7 through 9 | $15/7$ | $r-36/7$ | $3/4$ |
| 10 through 12 | $15/7$ | $r-43/7$ | $3/4$ |

Use the [top-weight lemma](top-jet-contact.md) at weight twelve,
order four and last cap two. Primitivity gives the bound 29.
For a translated term of $B$ take the block of total jet degree
$t=r+j$ and weight minus coefficient exponent $12-b$. Set
$l=12-\max(0,g_a+12-b-t)$. Then $b+l\ge4$ and
$g_a\le r+j+b-l$. When $b=0$ all input monomials in this
block have weight twelve. Their positive lengths are at least $r$,
so the first nonzero order is at most $t-r$. Indeed terms of maximal
length give distinct monomials by lowering every positive slot by
one and retaining the zero-slot powers. The fixed total degree and
maximal length determine how many zero slots were present.
Thus $l\ge r$ in this case.

### Keeping only the necessary columns

In the rescaled $V$ basis of the top-weight lemma the weight-twelve
part is unchanged up to signs. In particular it is nonzero and all
its terms have length at least $r$. The projection onto input
weights below $12-b$ must vanish. In the
[binomial coordinates](all-order-taylor.md#5-from-a-single-band-to-the-full-local-rank)
use columns indexed by positive exponents $\alpha$ of weights
$12-l$ through 12 and last exponent at most two. For the top
weight require length at least $r_0\le r$. Drop the total-degree
constraint, which only enlarges the span of the lower columns and
the set of top columns requiring independence. Rows are indexed
by $\eta$ of weight below $12-b$ and last exponent at most two,
with entries
$$
             \prod_{i=1}^4\binom{\sum_{h=i}^4\alpha_h}{\eta_i}.
$$
This uses the binomial projection after dehomogenization, so the
formula is independent of total degree.

The following tests exclude the indicated $b$ and all $l$ **at
most** the tabulated value when $r\ge r_0$. The determinant is
the absolute value of a nonzero minor containing every top column
and a basis among the lower columns.

| $l$ | $r_0$ | $b$ | Lower columns | Lower rank | Top columns | Determinant |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 6 | 1 | 68 | 68 | 23 | 880 |
| 2 | 7 | 2 | 50 | 50 | 16 | 7750 |
| 1 | 7 | 3 | 27 | 27 | 16 | 40 |
| 0 | 7 | 4 | 0 | 0 | 16 | 1 |
| 4 | 10 | 1 | 83 | 82 | 4 | 23954 |
| 3 | 10 | 2 | 68 | 66 | 4 | 35700 |
| 2 | 10 | 3 | 50 | 48 | 4 | 12600 |
| 1 | 10 | 4 | 27 | 26 | 4 | 1 |
| 0 | 10 | 5 | 0 | 0 | 4 | 1 |

Eliminate lower columns first over the rationals, then the top
ones. The rank of the integer lower matrix cannot increase under
reduction. The displayed minor stays nonzero, so all top columns
are independent modulo the lower span in the required fields.
This contradicts the nonzero top part. The resulting inequalities
give $l+(\lambda-1)b\ge r-\phi$ in every row of (1).
For example at $r\ge10$ and $b>0$ we get $l+b\ge6$, hence
$l+8b/7\ge43/7$. At $r=6$, $l+2b\ge6$ follows from the
first exclusion at $b=1$ and $l+b\ge4$ at $b\ge2$.

## Discriminant budget

Consider a primitive irreducible factor $P$ of $B$ of ordinate
degree $u\ge2$ and height $H$. Its discriminant is nonzero since
$p>u$. The discriminant polynomial has total coefficient degree
$2u-2$ and coefficient-index weight $u(u-1)$, by scaling the
polynomial and its variable. Thus
$$
                   \deg_X\operatorname{disc}_Y P\le(u-1)(2H-uD).
$$
At one site put $M=\nu_\lambda(P)$. Factor $P(a+T,y_a+U)$ over
an algebraic closure of the valued field and let $v_i$ be the
valuations of the roots in $U$. A root identically zero is excluded
by irreducibility. Write $L$ for the valuation of the leading
coefficient. Multiplicativity of the Gauss valuations with $U$
of weight zero and $1/\lambda$ gives
$$
  L+\sum_i\min(0,v_i)=0,\qquad
  M=\sum_i w_i,\qquad w_i=\min(1,\lambda\max(0,v_i)).
$$
The first equality uses primitivity at $a$. By the ultrametric
inequality each difference has valuation at least
$\min(0,v_i)+\min(0,v_j)+\min(w_i,w_j)/\lambda$.
In the discriminant the first two terms cancel the leading
coefficient contribution. The ordered sum of pair minima is
at least $2sM-s(s+1)$ for every nonnegative integer $s$.
For example sort the weights decreasingly and use
$2\sum_{i=1}^u(i-1)w_i$, bounding the first $s$ deficits from
$2sM$ with $w_i\le1$. With $s=\lfloor M\rfloor$ the resulting
order bound is
$$
         c(M)=\left\lceil (2sM-s(s+1))/\lambda\right\rceil .
$$

For $\lambda=2,3$ use integer $M$ and
$M(M-1)\ge(u-1)(2M-u)$. Summing over the $n$ sites yields
$$
 \sum_a M_a\le\lambda H+u(n-\lambda D)/2
             \le \beta nH/D,                                \tag{2}
$$
since $uD\le H$ and $4D\le n$.
For $\lambda=15/7$ and $2\le u\le12$ use, in order of $u$,
$$
 \alpha_u=1,\ 1/2,\ 1/3,\ 1/3,\ 2/7,\ 3/14,\ 1/6,\ 1/6,\
           1/7,\ 1/7,\ 3/22 .
$$
The verifier enumerates all $M=15i/7+j\le u$ for nonnegative
integers $i,j$ and checks
$$
 M+\alpha_u(u(u-1)/4-c(M))\le3u/4,\qquad
 \alpha_u(u-1)/2\le3/4 .
$$
Since $D\le n/4$, the summed excess of the discriminant budget
above $nu(u-1)/4$ is at most $2(u-1)(H-uD)$. These inequalities
therefore give (2) also in this case.

Count every factor with its multiplicity. Vertical factors of total
degree $V$ contribute $\lambda v_a$ at each site with $\sum v_a\le V$.
Primitive linear factors have multiplicity at most one. Those of
height above $2D$ satisfy (2) trivially. For those of height at most
$2D$ sum only on the selected hits. Each positive multiplicity
then gives a root of $P(X,f(X))$, of degree at most $H(P)$.
Exclude the at most thirteen words on which one of these polynomials
is identically zero. This exception set is fixed by $G$.

Write $h$ for the total height of these low linear factors, $x_a$
for the local contribution from the factors governed by (2) and
$u_0=17-r$. Then $0\le x_a\le u_0$ and
$$
       \sum_a x_a\le(\beta n/D)(u_0D+e-h-V).
$$
With $c_0=\lceil\phi A\rceil$ and $w_a=\min(29,x_a+\lambda v_a)$
each nonexceptional word satisfies on any $A$ hits $I$
$$
        \sum_{a\in I}g_a\le c_0+h+\sum_{a\in I}w_a .
$$
Truncation is valid by (1). The ordinary separant bound
$\sum_{a\in I}g_a\le\Delta+\gamma$ remains available.

## Comparing the local and global costs

Use the new Final support
$$
 (m,W,v,c,C)=(151800000,148198740,268410960,24913510,732430460)
$$
with caps $W,v,c,C$ on weight, total degree, last degree and
$t+4x$. Write $Z,P,U,R(m)$ for jet count, total moment, weight
moment and the [triangular rank bound](triangular-count.md).
Use $S=mAZ-DP+U-nR(m)$, a signed lower bound even when some
coefficient widths are negative.

Let $\mathcal L(\mu_0,e,O)$ denote the
[upper loss sum](tilted-quarter.md#summing-the-final-loss) with
$C_j=C-j\mu_0$ and
$$
 u_j=(mA+W+\gamma+O-j(17D+\gamma+e))/D.
$$
Keep $\tau_j=\lfloor(C_j-v+18j)/4\rfloor$. This threshold can be
used even for $Dv>mA$. The subtracted term
$(4x-C_j+u_j)\mathbf1_{x>\tau_j}$ never exceeds the positive
part of $4x-C_j+u_j$. The other needed inequalities
$u_j\ge W_j$, $2C_j\ge5W_j$ and $2(C_j-v+18j)\ge4W_j$
hold by affine endpoint checks. The expression is affine in $e,O$
because the indicator and all summation indices are independent of
them.

For $e\ge E=116000000$, use ordinary deletion since
$$
 S-\mathcal L(20,E,0)=
 \frac{1470170813437855746714037893468764238107798800441399852466}{53687091}>0 .
$$
Here a larger excess can only reduce the actual positive loss.

### The smaller excesses

For $0\le e\le E$ put $L=42000$. Start with local orders $m+Lw_a$,
integers because $7\mid L$. Use local orders $(m+Lw_a-i g_a)_+$
at step $i$ and strict cutoffs
$$
 L_i=mA-i(\Delta+\gamma)+\min(i,L)(\Delta+\gamma-c_0-h).
$$
The two hit inequalities cover $L_i$ by using the marked one
$\min(i,L)$ times and the ordinary one for the remaining steps.
The resulting [signed quotient comparison](adaptive-order.md#changing-the-starting-orders)
cancels intermediate local ranks.

During the first $L$ steps the width difference before taking
positive parts is $c_0+h-\Delta\le0$ since $c_0+E\le rD-12$.
In fact $c_0+h\le17D$. Put $v_0=\min(v,\lfloor (mA-E)/D\rfloor)$.
At step $j\le L$ every jet with caps
$$
          (W-12j,\ v_0-17j,\ c-2j,\ C-65j)
$$
belongs to the quotient support. Its discounted degree is at most
$$
 Dv_0-17Dj\le mA-E-17Dj\le mA-(j-1)(c_0+h)-\Delta
                       =L_j+c_0+h-\Delta.
$$
Here $\Delta\le17D+E$. This last cutoff is the smaller of the
two cutoffs, so the entire negative difference is saved at each
such jet, including the first step.

Write $\bar Z$ for the average count in the displayed caps.
The verifier counts the five
exponents and $j$ as six lattice coordinates.
For $\mu_0=\min(5r,25)$ set $O=L(17D+\gamma+e-c_0)$.
The loss $\mathcal L(\mu_0,e,O)$ bounds the actual positive tail
since $\mu\ge\mu_0$ and the omitted shift $-L(12+h)$ can only
lower its cutoffs. It also includes all first $L$ steps at cost
at least $\gamma L\bar Z$ since their heights are at least
$(mA-jc_0)/D$ and $C_j\ge C-65j$. We can subtract those costs
and add the guaranteed savings.

For $R$ on the same support at variable order, let
$$
 \rho=\frac{R(m+Lu_0)-R(m)}{Lu_0},\qquad
 \sigma=\frac{R(m+29L)-R(m+Lu_0)}{L(29-u_0)},\qquad
 P_*=\rho\beta n/D.
$$
The rank bound is a sum of positive parts and hence convex.
The two secants give
$$
     (R(m+Lw_a)-R(m))/L\le\rho x_a+\sigma\lambda v_a .
$$
Indeed up to $u_0$ use the first slope, and beyond it use
$x_a\le u_0$ and the larger second slope. The verifier checks
$P_*\ge\max(\bar Z,\lambda\sigma)$. Thus the total normalized
extra cost, including the debit $h\bar Z$ for low linear factors,
is at most $P_*(u_0D+e)$. It suffices to check
$$
 S-\mathcal L(\mu_0,e,O)+
 L\big[(17D-12+\gamma+e-c_0)\bar Z-P_*(u_0D+e)\big]>0 .      \tag{3}
$$
This is affine in $e$ at fixed $r$, so only the two endpoints
are needed.

The common lower average $\bar Z$ is
$5076932664323424795142158616442185011451/30$.
The minimum of all eighteen margins in (3) occurs at $r=5,e=0$
and equals
$$
       \frac{261469629800177263750419244835991476057548593609278417966}
            {53687091}.
$$
This covers the entire quadratic case, including reducible products.

## Counting the remaining words

Use the [previous charges](tilted-quarter.md) for all 600 ordinary
terminal triples, with the current Final support. After a Final
deletion the last degree decreases from two, so this stage is used at
most once. The thirteen exceptional words are charged once even in
histories where the exceptional set is empty. We obtain the following
maxima including the outside, singular and deletion contributions.

| Terminal last degree | Triple | Rounded population |
|---:|---|---:|
| 0 | $(0,0,0)$ | 65903736564255700141826277002579567337 |
| 1 | $(47,10,1)$ | 150821133741147388516387633376386586755 |
| 2 | $(16,12,2)$ | 152950485083786684965354151724679748302 |
| 3 | $(14,12,3)$ | 148182368928873952584300889276377343546 |

All 84,660 cofactor tests pass. The maximum leaves
$1144702538171971463468002802221776183$ below the smallest budget.
The largest raw starting cap is $268410960<k-2600$.
The [verifier](../../../scripts/probes/fourth_order_lists/weighted_quarter.py)
also checks the characteristic and rate requirements inherited
from the earlier proof. Run with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/weighted_quarter.py
~~~

At $A-1$ the Late comparison for $(15,12,3)$ has margin
$-19094346388686998446122619$. This only limits the fixed schedule.

[WeightedRootContact.lean](../../../ArkLib/Research/ProximityGap/Frontier/WeightedRootContact.lean)
proves the pair estimate, the correction for negative valuations and
the summed bounds from the stated valuation and discriminant inputs.
[AdaptiveRankPrice.lean](../../../ArkLib/Research/ProximityGap/Frontier/AdaptiveRankPrice.lean)
checks the aggregation given the secant bounds and the two-endpoint
argument for affine margins. The polynomial identities leading to
those inputs, the matrix and lattice computations and the final
list-size theorem remain outside Lean.
