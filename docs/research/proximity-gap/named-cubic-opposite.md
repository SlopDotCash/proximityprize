# A partial opposite fibre for cubic lists on the named prime fields

Fix length $n=2^{30}$ and list budget $B=\lfloor p/2^{128}\rfloor$.
For each of the [two designated prime fields](full-prize-review.md),
every smooth multiplicative coset of length $n$ and every positive
interleaving width, there exists a single received word with more than
$B$ codewords in the closed ball at the error count below.

| Rate | Field | Budget | List size at least | Errors at most | Improvement |
|---|---|---:|---:|---:|---:|
| $1/2$ | First | 1,073,741,824 | 1,073,822,274 | **494,925,580** | 2,293 |
| $1/2$ | Second | 2,147,483,648 | 2,147,620,522 | **494,927,055** | 818 |
| $1/8$ | First | 1,073,741,824 | 1,073,742,155 | **918,552,552** | 25 |
| $1/8$ | Second | 2,147,483,648 | 2,147,485,429 | **918,552,569** | 8 |

The comparison is with the [cubic construction](new-quotient.md#the-two-named-prime-fields)
at 494,927,873 and 918,552,577 errors. We combine its negative-doubling
tree with the [partial opposite fibre](pole-palette.md). Tracking the phase
modulo 16, 64 or 4, together with the sign of the opposite value, lets
us assign extra sites only to populous classes.
The result is a written upper bound on first failure with an
[exact integer verifier](../../../scripts/probes/probe_named_cubic_opposite.py).
[Lean verifies the allocation and budget arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/NamedCubicOppositeBudget.lean)
for all four rows. Given the tabulated counts, the proof selects a
large phase and fits disjoint allocations into the reserved fibre.
The support recurrence and polynomial construction remain written.
There is no matching safety result here.

## Two trees on the same support

Normalize the domain to $\mu_n$, let $k$ be the dimension, choose $N$
from the table below and put $h=n/N$, $t=k/h+4$. Write $\zeta$ for a
primitive $N$th root. Exponents are read modulo $N$.

| Rate | $N$ | $h$ | $t$ | Path target $u$ | Cost cutoff |
|---|---:|---:|---:|---:|---:|
| $1/2$ | 128 | 8,388,608 | 68 | 3 | 4 |
| $1/8$ | 256 | 4,194,304 | 36 | 1 | 6 |

For a support $T$ of size $t$ excluding exponents $0,N/2$, put
$L_T(Y)=\prod_{j\in T}(Y-\zeta^j)$. In the usual negative-doubling
tree, a node $j$ has parent $-2j$, and the odd nodes are the leaves.
The root $N/2$ is unselected. Require exactly $u$ selected nodes on
each path to a leaf. Replacing an even node $j$ by the two children
$b,b+N/2$ with $-2b=j$ gives the identity
$$
 Y-\zeta^j\equiv -Y\zeta^j(Y-\zeta^b)(Y-\zeta^{b+N/2})
 \pmod{Y^3-1}.
$$
Let $S$ be the sum modulo $N$ of all expanded node exponents,
counting each occurrence. There are $D=uN/2-t$ expansions. The
expanded leaves give
$$
 L_T(Y)\equiv(-Y)^D\zeta^S(Y^{N/2}+1)^u\pmod{Y^3-1},
 \qquad L_T(0)=\zeta^{2S}.
$$
Indeed each expansion increases the exponent sum by $N/2-2j$,
the final sum is $u(N/2)^2\equiv0\bmod N$, and $t+D$ is even.
Thus fixed $S$ determines the remainder modulo $D_0(Y)=Y(Y^3-1)$.

Now pair each exponent $j$ with its inverse exponent $-j$. There
are $d=\log_2 N-1$ levels of pairs. Start with $(N/4,-N/4)$, and
for every oriented internal pair $(j,-j)$ choose an order of the
two children of $j$. These give two ordered child pairs with the
chosen children first and their inverses second. In particular the
first entries descend from the first component of the parent, and
likewise for the second. Each oriented component has path sum $u$.

For each pair $v$ write $a_v,b_v$ for the two selection bits and
$x_v=a_v+b_v$ for their occupancy. At every internal pair record the
signed difference $\Delta_v=x_{\rm left}-x_{\rm right}$ of child
occupancies. The cost is $\sum_v|\Delta_v|$. Also record the single bit
$$
 \sigma=\sum_{\text{all pairs }v} b_v+
          \sum_{\text{internal }v} x_{\rm left(v)}\pmod 2.
$$

## The sign at the opposite site

Set $c_j=(1+\zeta^j)/(1-\zeta^j)$ for the exponents used here. These
quantities are nonzero. Directly in the finite field,
$$
 c_{-j}=-c_j,\quad c_{j+N/2}=1/c_j,\quad c_{N/4}^2=-1.
$$
If $\ell(v)$ is the first exponent of the left child pair, the
first exponent of the right child pair is $\ell(v)+N/2$.
Multiplying the factors in $L_T(-1)/L_T(1)$ thus gives the sign
$(-1)^{t+\sum b_v}$, the root factor $c_{N/4}^{x_{\rm root}}$ and
one factor $c_{\ell(v)}^{\Delta_v}$ at each internal pair.
Since
$$
 x_{\rm root}=t-\sum_v(x_{\rm left(v)}+x_{\rm right(v)})
             =t+\sum_v\Delta_v-2\sum_v x_{\rm left(v)},
$$
we obtain
$$
 \frac{L_T(-1)}{L_T(1)}
   =(-1)^{t+\sigma} c_{N/4}^{t+\sum_v\Delta_v}
       \prod_v c_{\ell(v)}^{\Delta_v}.
$$
Here the sums and product over child pairs are indexed by internal
parents. At fixed phase $S$, the value $L_T(1)$ is fixed and nonzero.
Consequently each signed label $(\Delta,\sigma)$ needs at most
**one** value over $-1$. This argument uses no lift to characteristic
zero.

## Keeping a small part of the phase

All expanded exponents are even. Write $e=S/2\bmod m$. At half rate
use $m=8$ for the first field and $m=32$ for the second. At eighth
rate use $m=2$. Restricting $e$ to one residue leaves at most
$J=N/(2m)$ possible phases. At eighth rate this
restriction has a simple description. Number heights from 1 at the
leaves. Only exponents of valuation one contribute to $S$ modulo four,
and any such exponents produced by expansion occur in pairs.
Therefore $e$ modulo two is the sum modulo two of $\Delta_v$ over
the pairs of height 3.

For the full recursion, the phase weight $W_j$ from completely
expanding one selected exponent $j$ is zero at a leaf and otherwise
$j$ plus the weights of the two children. At height $i>1$ this gives
$W_j=j$ for even $i$ and $W_j=N/2$ for odd $i$, modulo $N$.
Indeed two children coming from height 2 have weight zero, and the
exponents of two children always sum to $N/2-j$ modulo $N$.
The odd-height weight is zero modulo $2m$ since $4m$ divides $N$.

Represent an oriented subtree at height $i$ by first exponent
$c2^{i-1}$ with $c$ odd. Start with $c=1$ at the top and propagate
the two odd multipliers
$$
 c_{\rm left}=-c,\qquad c_{\rm right}=(2^{d+2-i}-1)c.
$$
Their corresponding exponents are the two required children.
Changing the multiplier scales the whole subtree's phase by the
same factor. Use normalized phases $e$ with this odd factor removed.
If $e_L,e_R$ are the two normalized child phases, the phase including
root selection bits $a,b$ is
$$
 e\equiv (a-b)w_i-e_L+(2^{d+2-i}-1)e_R\pmod m,
 \qquad
 w_i=\begin{cases}2^{i-2}&i\text{ even},\\0&i\text{ odd}.\end{cases}
$$
The right multiplier is $3$ at the top. Below the top it reduces to
$-1$ for $m=2,8$. For $m=32$ use the full multiplier as detailed in
[the refined count](#one-more-site-at-half-rate-in-the-second-field).

## Counting whole signed labels

For each difference vector on a subtree tabulate counts
$C(v,w,i,r,e,\sigma)$ for the two oriented path targets $v,w$,
size $i$, root occupancy $r$, normalized phase $e$ and sign bit
$\sigma$. A leaf contributes one at $(a,b,a+b,a+b,0,b)$ for each of
its four choices of bits. Match each row of the left table
$(v,w,i,r,e_L,s_L)$ to every row of the right table
$(v,w,j,s,e_R,s_R)$ with the same two path counts. For each choice
of parent bits $a,b$, add the product of the two counts to the table
with new difference $r-s$ at
$$
 (v+a,w+b,i+j+a+b,a+b,e,s_L+s_R+b+r\bmod 2),
$$
using the phase equation above. The decomposition is unique.
Discard path counts above $u$, sizes above $t$ and costs above the
cutoff, since these quantities never decrease on extending a subtree.

The verifier groups identical tables of the same cost, retaining
the number of vectors in each group. The two child positions are
ordered. At the top, impose both targets $u$, size $t$ and the
phase residue in the table. Sum over root occupancies, keeping
the two signs separate. In decreasing order of population take
whole signed labels until their total $M$ strictly exceeds $JB$.
The cutoff just describes a sufficient family.

| Rate | Field | $S\bmod 2m$ | Labels $K$ | Total $M$ | Phases at most $J$ | Extra sites $g=\lfloor h/K\rfloor$ |
|---|---|---:|---:|---:|---:|---:|
| $1/2$ | First | 8 | 3,658 | 8,590,578,192 | 8 | 2,293 |
| $1/2$ | Second | 0 | 10,246 | 4,295,241,044 | 2 | 818 |
| $1/8$ | First | 0 | 167,182 | 68,719,497,910 | 64 | 25 |
| $1/8$ | Second | 0 | 523,468 | 137,439,067,406 | 64 | 8 |

Some single phase among the selected supports has at least
$\lceil M/J\rceil>B$ members. Their opposite values number at
most $K$ in total.

## One centre for all these messages

Fix a representative support $R$ of this phase class. Let $H(X)$
be the monic polynomial of degree $h-1$ with roots at $h-1$ distinct
sites over $X^h=1$. Take
$$
 Q_T(Y)=\frac{L_R(Y)-L_T(Y)}{D_0(Y)},\qquad
 P_T(X)=H(X)Q_T(X^h).
$$
These are polynomials by the common remainder. Monicity cancels
the degree-$t$ term, giving $\deg Q_T\le t-5$ and $\deg P_T\le k-1$.
Distinct supports yield distinct locators, hence distinct messages
and distinct evaluation vectors since $k<n$.

For $y=x^h$ different from $1,-1$, receive $H(x)L_R(y)/D_0(y)$.
The only zero of $D_0$ among $N$th roots is $1$. At $y=1$ receive
zero. At $y=-1$ give each distinct opposite value $v$ a disjoint
set of $g$ sites and receive $H(x)(L_R(-1)-v)/D_0(-1)$ on those
sites. This fits because $Kg\le h$. Set unused values to zero.
Each message matches on the $th$ sites selected by $T$, on the
$h-1$ common zeros and on the $g$ sites assigned to $L_T(-1)$.
These are disjoint because the two special exponents were excluded.
The claimed error count is therefore $n-(t+1)h+1-g$.
Scaling the input back to the coset preserves degrees and distances.
Repeating each scalar message and the centre across the rows preserves
the count for all positive widths.

## Reproduction

Run the following from the project root.

~~~sh
python3 -B scripts/probes/probe_named_cubic_opposite.py
python3 -B scripts/probes/probe_named_cubic_opposite.py --phase32
~~~

The second command runs only the refined count. The first reproduces
the original four counts, including the $m=8$ control for the second
field at half rate. At $N=32$ it also generates all 3,853 nonempty
uniform-path supports omitting the two reserved sites, compares the grouped counts for each occupied
size, target and phase residue with direct enumeration, and verifies
the cubic remainder and signed opposite-value formulas over both
named fields.

## Why the same allocation runs short at sponsor quarter rate

Use $N=512$, $h=2^{21}$, $t=132$ in the
[quarter-rate construction](new-quotient.md). Retain the two reserved
sites $1,-1$. Prescribe *any* path target at each oriented leaf,
allowing different targets from one leaf to the next. For any one
difference vector $\Delta$, even before fixing the sign or the phase,
the number of size-132 supports is at most
$$
 C=4\,327\,359\,019\,989\,829\,924\,225\,116\,582.
$$
Thus an allocation that separately serves at most one difference
vector per site over $-1$ cannot gain even one extra agreement for an
over-budget list at the BLS scalar prime. More precisely, if all the
listed supports have the prescribed paths and each gains an agreement
somewhere over $-1$, then **some single physical site must serve at
least 16,980 distinct $\Delta$ vectors**. Indeed if each site serves
at most $m$ vectors, the union of their supports has size at most
$hmC$. The floor of the BLS scalar budget divided by $hC$ is 16,979.
This leaves open actual finite-field coincidences across many vectors,
pooling different path profiles and using other fibres.

### A sharp weighted bound before taking a coefficient

For $z>0$, give a support weight $z^{|T|}$. On a depth-$i$ subtree of
pairs, let $F_i(v,w,r)$ be the sum of weights when the two oriented
path counts are constant $v,w$, every difference is zero and the root
occupancy is $r$. Start with $F_0(0,0,0)=1$ and all other entries
zero. Then
$$
 F_i(v,w,r)=z^r
 \sum_{\substack{a,b\in\{0,1\}\\a+b=r}}
 \sum_{s=0}^2 F_{i-1}(v-a,w-b,s)^2.
$$
For prescribed targets $(v_\ell,w_\ell)$ at the $L=2^{i-1}$ leaf pairs
and any fixed differences, the weight at root occupancy $r$ is at most
$$
 \prod_\ell F_i(v_\ell,w_\ell,r)^{1/L}.
$$

At a leaf this is equality. For the induction step, write the weight
divided by $z^r$ as the sum, over root bits $a+b=r$ and child
occupancies $s_L-s_R=\Delta_{\rm root}$, of the product of the left
and right weights with the corresponding reduced targets. Apply
Cauchy–Schwarz. On either side, for each choice of $a,b$ and its own
occupancy, at most one other occupancy was allowed. Extend the
resulting sum of squares to all three choices of that side's occupancy.
By induction each squared weight is bounded by the geometric mean
of the corresponding $F_{i-1}^2$ over that side's $L/2$ leaves.
Hölder bounds the sum of these geometric means by the geometric mean
of the sums over $a,b,s$. Those sums are precisely $z^{-r}F_i$
for the respective leaves. Taking the square roots of the two bounds
and restoring $z^r$ proves the claim.

One more application of Hölder over $r$ gives the upper bound
$\max_{v,w}\sum_r F_i(v,w,r)$ on the total weight. This maximum
is attained by the constant oriented targets realizing the maximum
and zero differences. In particular the bound on total weight is
sharp, though extracting a size bound can lose information.

For $z=A/B=699/986$, compute $B^{2(2^i-1)}F_i$ by the recurrence
above with $z^r$ replaced by $A^rB^{2-r}$. At depth 8 there are
510 ordinary sites. Divide the scaled maximum by $A^{132}B^{378}$
and round down to obtain $C$. The verifier checks this integer and
the pooling threshold. It also compares the weighted maximum with
all $2^{14}$ subsets at depth 3, including nonconstant path targets.

## One more site at half rate in the second field

At $N=128$ the original choice $m=8$, $e=0$ yields 10,259 signed
labels of total mass 17,180,366,814. The eight possible full phases
give at least 2,147,545,852 words and 817 extra sites per label.
Using $m=32$ instead leaves just the phases $S=0,64\pmod{128}$.
This changes which labels are most populous, so we sort again after
imposing the finer residue.

Here $d=6$. The right child multiplier $2^{8-i}-1$ modulo 32 is
$3,7,15,31,31$ at heights $i=6,5,4,3,2$ respectively. The left
multiplier stays $-1$. Odd internal heights contribute $N/4=32$
to $S/2$, hence zero modulo 32. A subtree of height $i$ has only
$6-i$ ancestors remaining in the paired tree. Thus the verifier
can also discard a row if either path target plus $6-i$ falls
short of three.

At size 68 and cost at most four, the first 10,246 labels of
residue zero have mass 4,295,241,044. One of the two phases has at
least 2,147,620,522 supports, exceeding the second budget by 136,874.
The new allocation fits since
$$
  10246\cdot818=8381228\le8388608=h.
$$
The same single centre therefore gives at least
$68h+(h-1)+818=578814769$ agreements, leaving 494,927,055 errors.
The Lean theorem `halfSecondPhase32` checks this budget implication
given the census. The earlier theorem `half` retains the coarser
calculation.
