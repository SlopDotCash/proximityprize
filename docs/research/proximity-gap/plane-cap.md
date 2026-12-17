# Three degree bounds for the surviving interpolation planes

Two changes improve the [plane-margin bounds](plane-margin.md). A
weighted-degree constraint already excludes the monomials previously
removed by a separate total-degree test. It also limits how many
independent columns remain after restricting to a plane. We use all
three available bounds on that number and choose which planes to keep
by their actual populations.

Let $n=2^{30}$, $k=n/r$ and
$$
 P_{\rm BLS}=52435875175126190479447740508185965837690552500527637822603658699938581184513.
$$
For every injective length-$n$ grid over $\mathbb F_p$ with prime
$p\ge P_{\rm BLS}$ and every positive interleaving width, at most
$\lfloor p/2^{128}\rfloor$ distinct messages have at least $A$ joint
agreements with one received word at the following thresholds.

| Rate | Agreements $A$ | Safe errors | First failure at least | Additional safe errors |
|---|---:|---:|---:|---:|
| $1/2$ | 724,493,494 | 349,248,330 | **349,248,331** | 44 |
| $1/4$ | 476,146,007 | 597,595,817 | **597,595,818** | 13 |
| $1/8$ | 313,667,699 | 760,074,125 | **760,074,126** | 29 |
| $1/16$ | 207,650,793 | 866,091,031 | **866,091,032** | 1,868 |

The final column compares with [plane margins](plane-margin.md).
At sixteenth rate we also apply the plane calculation to more blocks.
This computer-assisted bound uses the earlier interpolation and
geometric estimates.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PlaneCap.lean)
checks the terminal arithmetic on the stated inputs. The exact
first failures remain open.

## Dropping a redundant penalty

Consider a Taylor block of degree $t$, cutoff $y$, weight cap $W$ and
last-coordinate cap $c$. Write $M=m+y-t$ with $m\ge1$ and
$1\le y,M\le W$, $z=W+1-M$, $Q=\min(z,c+1)$ and $D_R=z+c$.
The [band reduction](coupled-incidence.md#2-a-full-tail-rank-bound)
bounds the rank by evaluation on integer points
$$
 t\ge x_1\ge x_2\ge x_3\ge x_4\ge0,\qquad
 M\le \sum x_i\le W,\qquad x_4\le c.
$$
For the retained monomial $x_1^i x_2^j x_3^a x_4^u$ the constraints are
$$
 i+2j+3a+4u<y,\qquad 4i+3j+2a+u\le4t-M,\qquad i+j+a+u\le t,
 \qquad u<Q,\quad a+2u<D_R.
$$
Adding the first two bounds gives
$$
 5(i+j+a+u)\le y-1+4t-M=5t-m-1.
$$
Thus $i+j+a+u\le t-e$ for $e=\lceil(m+1)/5\rceil$. In particular,
every total-degree violation is already a reversed-weight violation.

Use $K_{\lambda}(L)$ to count nonnegative tuples of weighted sum
strictly below $L$ with $u<Q$ and $a+2u<D_R$. The
[four-term counting identity](coupled-incidence.md#2-a-full-tail-rank-bound)
applies to all the weights below since $2\lambda_a-\lambda_u>0$.
For a tail $i\ge s$ put $R=y-s$. Before the reversed-weight test
there are $K_{1234}(R)$ columns. If the test fails, set
$\ell=y-1-i-2j-3a-4u$. This gives an injection into the tuples with
$4\ell+5j+10a+15u<4y-4-4t+M$ and unchanged rectangle restrictions.
Consequently the retained tail has at least
$$
 H=K_{1234}(R)-K_{4,5,10,15}(4y-4-4t+M)                         \tag{1}
$$
columns. The removed penalty was $K_{1123}(y-t-1)$.

On a fixed plane $x_1=x$, each triple $(j,a,u)$ contributes at most
one dimension. Taking $i\ge s$ in the three degree inequalities,
including the stronger total-degree bound, shows that the restriction
rank is at most
$$
 T=\min\left\{
 K_{234}(R),\
 K_{111}(t-s-e+1),\
 K_{321}(4t-M-4s+1)
 \right\}.                                                       \tag{2}
$$
The verifier omits either of the last two bounds when its argument
exceeds the counting table limit $4W+8$. This can only increase the
charge. All three arguments depend on the block only through $R,M$
for fixed $m$, since $t-s=m-M+R$.

## Choosing the planes

Set $a_0=\max(\lceil M/4\rceil,\lceil(M-c)/3\rceil)$, $B=\min(t,W)$,
$S=\max(0,B-a_0+1)$. All points have $a_0\le x_1\le B$.
For any $s$ of these planes, replace each tail power $x_1^i$ by
$x_1^{i-s}\prod_b(x_1-b)$ over the selected coordinates $b$.
Decreasing $i$ preserves all constraints, so this basis change is
unit triangular. All changed columns vanish on the chosen planes.
If $N_x$ counts
points on plane $x$, each surviving plane costs at most $\min(N_x,T)$
by (2). This costs least on the $S-s$ smallest populations. Writing
the populations in increasing order gives a valid saving of
$$
                  \left(H-\sum_{j=1}^{S-s}\min(N_{(j)},T)\right)_+.       \tag{3}
$$
Indeed, the unchanged head has at most the number of retained columns
minus $H$ dimensions. Add to that the restriction ranks of the tail
on the surviving planes. We take a maximum across candidate savings
within a block. Even the columns $1,x,x^2$ on $0,1$ show the danger
of adding them. Removing one plane saves one dimension. Removing both
also saves one dimension. The full evaluation map has nullity one.

### A direct bound for the implementation

The [verifier](../../../scripts/probes/fourth_order_lists/plane_cap.py)
uses cumulative plane populations, computed by the
[Gaussian-binomial formula](plane-margin.md#computing-the-populations-independently).
Include planes $0,\ldots,B$ in the computation. Those below $a_0$
have population zero, so the same sum is obtained by retaining
$h=B+1-s$ of these planes. Write $P(j)=\sum_{0\le x<j}N_x$.
For **any** $a,b\ge0$ with $a+b\le h$, the cost in (3) is at most
$$
             P(a)+P(B+1)-P(B+1-b)+(h-a-b)T.                            \tag{4}
$$
Keep the first $a$ and the last $b$ planes at population cost and
charge any remaining $h-a-b$ at $T$. This is a disjoint selection.
Thus validity only needs the displayed range of $a,b$.

Here is how the verifier selects these lengths efficiently. For each
fixed $M$ it computes all populations from $0$ through $W$ before
truncating at $B$. It checks that the sequence is weakly increasing
up to its first maximum and weakly decreasing thereafter. This is
a finite check on these inputs. Call the planes through the peak the
left side and the rest the right side. Sort by increasing population
with ties favoring the left side. Let $L(j)$ count left planes among
the first $j$ in that order.

Truncating at $B$ removes $d=W-B$ smallest members of the right
side if it has at least $d$ members. For ties on that side we may
delete rightmost coordinates first. The number of left planes in
the cheapest $h$ survivors is therefore
$$
                        l=\min(h,L(h+d)).
$$
If the first $h+d$ include at least $d$ right planes, the deletion
leaves $h$ of them with $L(h+d)$ from the left. Otherwise the first
$h$ surviving planes all come from the left. This last case also
covers truncation within the increasing side. If $u,v$ are the
numbers on the two full sides with population at most $T$, use
$$
       a=\min(l,u),\qquad b=\min(h-l,\max(0,v-d)).
$$
All other retained planes can pay $T$. These formulas give (3)
using (4), with $0\le a+b\le h$ even independently of the ordering
check.

## Finite search and rank totals

For each row interval $[a,b)$ from the original auxiliary calculation,
the [sparse selection](plane-margin.md#which-blocks-change) uses
$y=b-1-32j\ge a$ for $j=0,1,2,4,8,16,32,64$. It uses every $t$ at
half rate and only multiples of eight elsewhere. All these blocks
use (1)–(3).

At sixteenth rate, also use $j=0,\ldots,64$ on **every** row. On
this larger selection use (3) with the older column lower bound
$H-K_{1123}(y-t-1)$ and triple bound $K_{234}(R)$. On overlapping
blocks take the better of the two savings. All other block bounds
are unchanged. Both calculations include the
[earlier adaptive bound](filtered-incidence.md) in their maxima.

The deterministic search starts at that adaptive saving. Put
$d_0=\max(1,y-S)$. Test the following choices of $R$ in increasing
order, skipping values outside $[d_0,y]$.
$$
 \min(y,jd_0)\quad(j=1,2,3,4,5,6,8,12),\qquad
 \lfloor jy/32\rfloor\quad(1\le j\le32).
$$
Keep only strict improvements. If a grid value improves the starting
bound, try steps starting at $\max(1,\lfloor y/16\rfloor)$ and
halving with downward rounding until zero. At each step try the
current value minus the step and then that same starting value plus
the step. Repeat at most eight times per step size, stopping when
neither direction improves the bound. No optimality in $R$ is needed.

| Rate | Blocks checked | Strict gains | Rank reduction per site | New auxiliary rank bound |
|---|---:|---:|---:|---:|
| $1/2$ | 59,192 | 15,083 | 3354525781046 | 22062862200325073220 |
| $1/4$ | 12,300 | 8,903 | 5361806941808 | 81529956447361130160 |
| $1/8$ | 14,773 | 11,496 | 31622641310408 | 142578021388890532924 |
| $1/16$ | 1,006,815 | 635,503 | 5488462706738186 | 251396107935830997475 |

The first three rows compare with plane margins. The last compares
with the original [coupled-incidence rank](coupled-incidence.md#7-exact-production-inputs-and-numerical-conclusions)
of 251401596398537735661 because the larger selection already
contains every earlier refined block. The larger selection alone
saves 5412413345784962 per site. Applying the stronger caps on its
sparse subset adds 76049360953224. Relative to the earlier plane
margins the net improvement there is 5459854959952404. This accounting
uses each block only once.

## Complete list charge

Use $D=k-1$. The auxiliary source degree is
$\min(v,\lfloor mA/D\rfloor)$, giving 10,187, 14,190, 18,696 and
24,753. At the last rate this drops by one from the previous profile.
Its jet count, degree moment and weight moment become
$$
 Z=410282568162816533,\quad P=5976740221692301652644,\quad
 U=3409029004240264632052.
$$
The same truncated degree is used in the deletion charge.
The rank bound on the larger support remains valid. For each rate,
subtract every required [quotient loss](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank)
from $mAZ-DP+U-nR_{\rm aux}$, and test primary contact as before.
Keep the earlier residual profiles and the
[graded primary bound](graded-primary.md#numerical-certificate)
at sixteenth rate.

| Rate | Critical $(d,w,q)$ | Smallest quotient margin | Primary margin | Ceiling of total charge |
|---|---|---:|---:|---:|
| $1/2$ | $(9,7,1)$ | 63624520480655974165 | 169452363 | 141643442812062859807338537885295005930 |
| $1/4$ | $(5,9,2)$ | 161016944529483864579 | 128635126 | 147844626909705722474491479733342458034 |
| $1/8$ | $(12,8,2)$ | 15831640263804716958 | 139503928 | 98944041452581824394726227854892667594 |
| $1/16$ | $(16,9,2)$ | 2194431628956415710779 | 53572314 | 152371497066784085174948569761496539901 |

All ceilings are below
$\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
The bound extends to larger primes by budget monotonicity and to
joint agreements by packing the rows with an indeterminate. One
fewer agreement gives a negative quotient margin for each fixed
profile. This leaves open the corresponding existence question.

## Reproduction

Use Python 3.10 or later with NumPy and assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/plane_cap.py
~~~

The default run uses the eight original primary and auxiliary ranks
from coupled incidence. To regenerate those as well, pass **--counter**
with an executable built from **full_planes.cpp**. The verifier
recomputes both sides of the block comparisons and uses no saved
search output. Its controls include 6,288 small blocks and 100 direct
enumerations of the retained tails. As in the earlier verifier, the
signed 64-bit population calculations are bounded by
$32\binom{4W+12}{4}<2^{63}$ and the capped costs by
$(W+1)\binom{W+3}{3}$. The sums across blocks and all subsequent
computations use Python integers and rational arithmetic.
