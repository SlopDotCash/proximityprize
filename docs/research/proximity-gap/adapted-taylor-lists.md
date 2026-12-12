# Keeping the last derivative cap in both interpolation bases

At length $n=2^{30}$, for each prime $p\ge P_{\rm BLS}$, on **any injective grid**
in $\mathbf F_p$, every positive interleaving width satisfies the following
bounds for the budget $\lfloor p/2^{128}\rfloor$. The second pair of columns
uses $p\ge 2^{255}$. The gains are over the corresponding
[previous safety certificates](fourth-order-list-bounds.md#3-capped-and-truncated-supports).

| Rate | Safe through | Gain | Safe through, larger primes | Gain |
|---|---:|---:|---:|---:|
| 1/2 | 344,725,495 | 400,859 | 344,773,165 | 389,924 |
| 1/4 | 591,082,622 | 555,765 | 591,165,709 | 558,181 |
| 1/8 | 753,976,405 | 627,288 | 754,045,848 | 631,834 |
| 1/16 | 860,874,830 | 919,461 | 860,954,647 | 943,920 |

**Evidence.** The list bounds are written proofs plus [integer verification](../../../scripts/probes/fourth_order_lists/adapted_taylor.py).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/CappedTaylorBlock.lean)
checks the basic spanning lemma in a truncated ring and the four polynomial
identities used below. The two counts, rank assembly and new numerical instances
still require formalization. The first failure is at least one more than each
safe count. A gap to the known failing lists remains.

## Why a change of variables helps

In [order-three interpolation](third-order-list-bounds.md), the polynomial
equation has small degree in its last derivative so that few steps of
differentiation pay the expensive order-three list charge. The previous rank
bound used this fact when counting the input monomials. It charged the entire
space of possible output monomials on the other side of the matrix.
The three successive errors in a backward Taylor expansion give coordinates
in which the **output** retains the cap. A different use of these same
coordinates finds cancellations among **input** columns. We use the smaller
bound separately in each block. This does not change the list charge.

Use the [capped support](../../../ArkLib/Research/ProximityGap/Frontier/CappedPartitionSupport.lean)
with parameters $A,m,W,v,c$, degree bound $k=n/\mathrm{den}$,
and $D=k-1$. A column is a monomial $X^xY_0^aY_1^bY_2^dY_3^e$ with
$$
 t=a+b+d+e\le v,\quad w=b+2d+3e\le W,\quad e\le c,\quad x+Dt<mA .
$$
The value translations lower only $x,a$. Thus the rank at every site is at
most the rank at the origin. By the [local substitution](../../../ArkLib/Data/CodingTheory/HiddenDerivative/Substitution.lean)
the origin image uses $X=T$ and
$Y_0=TY_1-T^2Y_2+T^3Y_3+TE_{\rm old}$, truncated at contact order $m$,
where $T$ has order 1 and $E_{\rm old}$ has order 3. Replace
$E_{\rm old}$ by $T^3E$. This preserves rank after truncation since distinct
surviving monomials remain distinct, with the exponent of $E$ still visible.

Group by $(t,y)$ with $y=w-x$. Put
$$
 U_0=TY_1-T^2Y_2+T^3Y_3+T^4E,\qquad U_j=T^jY_j\quad(1\le j\le3).
$$
A column is $T^{-y}U_0^aU_1^bU_2^dU_3^e$. We may enlarge a block by
dropping the upper cutoff on $x$, retaining $y\le w\le W$ and $e\le c$.
There is no negative power in an actual column since $w\ge y$. The common
factor $T^{-y}$ is only bookkeeping in the Laurent polynomial ring before
truncation. No block with $y\le-m$ survives.

## A bound by counting output coordinates

Use the successive remainders
$$
 V_0=U_0,\qquad V_1=V_0-U_1,\qquad V_2=V_1+U_2,\qquad V_3=V_2-U_3 .
$$
Each $V_j$ has order at least $j+1$. Expand an eligible degree-$t$ column
in the abstract $V$ variables. A monomial with exponent vector
$\alpha=(\alpha_0,\alpha_1,\alpha_2,\alpha_3)$ has weight
$u=\alpha_1+2\alpha_2+3\alpha_3\le w$ and $\alpha_3\le e$.
Indeed $U_j$ for $j>0$ is a signed difference of $V_j,V_{j-1}$.
It vanishes after truncation if $t+u-y\ge m$. This proves that counting the
remaining formal $V$ coefficients gives an upper bound on rank. It also
explains the weaker spanning result in Lean, which tracks $t+u-y\ge\alpha_3$
and $t+u-y+c\ge\alpha_2+2\alpha_3$ term by term.

There is a further saving. Make the substitution $V_i=R_i+R_3$ for $i<3$,
$V_3=R_3$. Keep just coefficients with
$$
 |\alpha|=t,\qquad \alpha_3\le c,\qquad u\le W,\qquad t+u-y<m.
$$
On this set of indices the change of coefficients is unitriangular in
weight. The diagonal is 1, and every other substitution strictly increases
weight. Terms discarded before the change for having too much weight
cannot return. All original terms obey the cap. Therefore the selected
$R$ coefficients still determine the entire surviving $V$ vector.
This is a statement about coefficients before evaluating the $V$ variables.

Now $U_0=R_0+R_3$, $U_1=R_0-R_1$, $U_2=R_2-R_1$ and $U_3=R_2$.
A factor $R_3$ comes only from $U_0$. The highest possible source weights
for $R_0,R_1,R_2$ are $1,2,3$, with at most $c$ copies of the last
coming from $U_3$. Thus a surviving coefficient requires
$$
 y\le w\le t+u-4\alpha_3-\max(0,\alpha_2-c).
$$
Write $H(t,y)$ for the count of quadruples satisfying the preceding two
displays, using only the upper bound on $y$ in the last display.
This is our first bound on the block rank.

## A second bound by changing the input columns

In the following table use $u,v',w',z$ for $U_0,U_1,U_2,U_3$ and
$A',B',C',D'$ for $V_0,V_1,V_2,V_3$. The first term of each polynomial
is its unique lowest **source** weight monomial, with coefficient one.
Cost is the largest increase in source weight. Cap use is the largest
extra exponent of $U_3$. Gain is the increase in guaranteed contact order
over the first term.

| Polynomial | Cost | Cap use | Gain |
|---|---:|---:|---:|
| $V_j$ with initial term $u$, $1\le j\le3$ | $j$ | $\mathbf1_{j=3}$ | $j$ |
| $uv'-(v')^2+uw'$ | 1 | 0 | 2 |
| $uv'-(v')^2+v'w'-uz$ | 2 | 1 | 3 |
| $uw'-v'w'+(w')^2+uz-v'z$ | 2 | 1 | 3 |
| $u(v')^3-(v')^4+u(v')^2w'+u^2(w')^2-u^2v'z$ | 1 | 1 | 3 |

For the middle three rows the identities give $A'C'-(B')^2$,
$A'D'-B'C'$ and $(C')^2-B'D'$. For the last row the expansion is
$$
  2A'(B')^3-3(A')^2B'C'+(A')^3D'-(B')^4+
  A'(B')^2C'+(A')^2(C')^2-(A')^2B'D'.
$$
The weights in this expression are all at least 3. The initial monomial
has contact order 4 and the replacement has order at least 7. These are
ring identities, so cancellation in the field can only help.

For each $(a,b,d,e)$ independently, form a product using any of these
replacements on disjoint factors, respecting spare weight $h=W-w$ and
spare cap $l=c-e$. This replaces its column by itself plus a combination
of strictly higher weight columns of the same enlarged block. Thus the
simultaneous operation is triangular with diagonal 1, preserving the span.
It is important here that the enlarged block admits every $x=w-y\ge0$.

Here is one explicit choice. Put $L=\min(a,h)$,
$P=\min(L,l,\lfloor b/3\rfloor)$ and
$$
 M=\min\left(L+P,\left\lfloor\frac{b+d+L}2\right\rfloor,
 \left\lfloor\frac{b+l+2L}3\right\rfloor,
 \left\lfloor\frac{h+b}2\right\rfloor,b+d,b+l\right).
$$
Use $p=\max(0,M-L)$ copies of the last row, then
$r=\min(L-p,b-3p)$ copies of the cost-one quadratic, then
$s=\min(d,a-p-r,l-p,\lfloor(h-p-r)/2\rfloor)$ copies of the
quadratic starting with $uw'$. These choices fit since $0\le p\le P$.
The gain exceeds their cost $p+r+2s$ by
$$
  2p+r+s=\min(L+p,b+d-p,l+L,l+b-2p,\lfloor(h+b)/2\rfloor)\ge M.
$$
The equality follows by substituting the two minima. For the inequality,
if $p=0$ use $M\le L,b+d,b+l$. Otherwise substitute $p=M-L$ and
use $2M\le b+d+L$ and $3M\le b+l+2L$.

There remain $a-p-r-s$ unused copies of $u$. Spend up to two extra units
on each via $V_1,V_2$, and up to one more per unused copy or cost-one
quadratic via $V_3$ or upgrading to the quadratic starting with $uv'$
of cost two. The latter steps take at most $l-p-s$ extra cap units.
Each additional unit buys one more contact order. Before imposing the
weight cutoff the resulting gain can reach
$3p+2r+3s+2(a-p-r-s)+\min(a-p-s,l-p-s)=2a+\min(a,l)$.
Stopping when weight runs out gives at least
$$
                        G=\min(2a+\min(a,l),h+M).
$$
Thus we may count only the inputs with $y\le w\le W$, $e\le c$
and $w+a+G-y<m$. Call their number $J(t,y)$. All other adapted
columns vanish after truncation.

## Numerical certificates and the list bound

Let $N_t$ count $(a,b,d,e)$ of total degree $t$ with $w\le W,e\le c$.
The origin rank is at most $\mathcal R$ and the support has size $\mathcal N$,
where
$$
 \mathcal R=\sum_{t=0}^v\sum_{y=1-m}^W \min(H(t,y),J(t,y)),\qquad
 \mathcal N=\sum_{t=0}^v N_t(mA-(k-1)t).
$$
For all rows $(k-1)v<mA$ and $\mathcal N>n\mathcal R$. Thus there
is a nonzero equation in the support satisfying the contact conditions
at all $n$ points. At $A$ agreements the substituted univariate polynomial
has at least $mA$ roots counted with multiplicities and degree below $mA$,
so it vanishes identically. The [capped interpolation theorem](../../../ArkLib/Research/ProximityGap/Frontier/CappedPartitionSupport.lean)
and [separant chain estimate](../../../ArkLib/Research/ProximityGap/Frontier/TieredSeparantLists.lean)
now apply exactly as in the previous proof. In detail, for
$$
 C_r(j)=j(1+2k\max(j-1,0))^r
             \prod_{i=1}^r\frac{n-k+i}{A-k+i}
$$
the list has at most $\sum_{i=0}^{c-1} C_3(v-i)+\sum_{j=0}^v C_2(j)$
members. The characteristic condition $p\ge n$ holds. Packing the rows over a
rational function field as in [the all-width result](../../../ArkLib/Research/ProximityGap/Frontier/ThirdOrderAllWidthLists.lean)
preserves distinct words and agreements and does not change this bound.

The verifier compares this rational number exactly with the budget in each
row. BLS means $\lfloor P_{\rm BLS}/2^{128}\rfloor$ and 255 means $2^{127}$.

| Budget | Rate | $A$ | $m$ | $W$ | $v$ | $c$ | $\mathcal R$ | $\mathcal N-n\mathcal R$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| BLS | 1/2 | 729016329 | 111 | 62 | 149 | 14 | 28596302 | 455494 |
| BLS | 1/4 | 482659202 | 104 | 82 | 186 | 19 | 47676895 | 147344665 |
| BLS | 1/8 | 319765419 | 101 | 99 | 238 | 23 | 69986874 | 5237665 |
| BLS | 1/16 | 212866994 | 99 | 117 | 309 | 25 | 98950106 | 741501964 |
| 255 | 1/2 | 728968659 | 113 | 63 | 152 | 14 | 30924492 | 92397775 |
| 255 | 1/4 | 482576115 | 107 | 84 | 191 | 19 | 53902382 | 224759032 |
| 255 | 1/8 | 319695976 | 103 | 101 | 244 | 23 | 76759997 | 616461491 |
| 255 | 1/16 | 212787177 | 99 | 118 | 311 | 27 | 102643983 | 206664471 |

These are sufficient profiles. The comparison only uses the displayed
construction and makes no optimality assertion about possible rank bounds.
