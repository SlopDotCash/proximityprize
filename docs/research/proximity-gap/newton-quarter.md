# Newton edges and projected coefficients at quarter rate

Consider the regular trajectories of a fixed fourth-order equation $G$
of total jet degree 23, derivative weight 11 and last degree two in
the [packed scalar setting](graded-hit-orders.md). Suppose **every
weight-eleven monomial has positive-slot length between four and seven**.
Length counts the factors in $Y_1,\ldots,Y_4$ with repetitions. Write
$\Delta$ for discounted degree with weights $1,D,D-1,\ldots,D-4$.
Assume characteristic at least $2^{254}$, an injective grid and
$$
 n=2^{30},\quad D=2^{28}-1,\quad 474300000\le A\le474345000,
 \quad U=405000,\quad 0\le e=\Delta+11-23D\le E=33000000 .
$$

For each polynomial solution $f$ of degree at most $D$ with nonzero
separant, choose a set $I_f$ of $A$ hits against one centre satisfying
$$
             \sum_{a\in I_f}g_a\ge\Delta+A-D+4-U,              \tag{1}
$$
when one exists. Here $g_a$ is forward contact at the received point.
After excluding at most **19** words, every probability distribution
on the remaining words with such a choice satisfies
$$
           \sum_a p_a^2>0.1953\,n,\qquad p_a=\Pr(a\in I_f).
$$
On the overlap of the hypotheses this supplies the concentrated
sublist for [graded hit orders](graded-hit-orders.md#conditional-population-result).
The proof is computer-assisted. It does not require a grading cap.

## Choosing a projection before counting words

At each length $r$ write the weight-eleven coefficient vector in
increasing lexicographic order of the four positive-slot exponents.
Its entries are polynomials in $X,Y$ with $Y=Y_0$. Read the following
tests from top to bottom and choose **one** nonzero scalar projection
$B$ in the first successful row. Earlier rows vanish identically.
Here $v^\perp$ means a basis of linear forms killing the displayed
vector. The table $L$ starts at index zero and is extended by zeros.

| Length | Projections | $L$ |
|---:|---|---|
| 4 | Sum | 4,2,2,2,1,1,1,1 |
| 4 | $(1,-1,-1,1)^\perp$ | 4,3,2,1,1 |
| 5 | Rows of $P_5$ below | 5,3,2,1,1,1 |
| 6 | Rows of $P_6$ below | 6,3,2,1,1,1,1 |
| 4 | All coordinates | 4,3,2,2 |
| 6 | All coordinates | 6,4,3,2,1 |
| 5 | $(1,-1,-2,-1,4,-1)^\perp$ | 5,3,2,1,1,1 |
| 7 | All coordinates | 7,4,3,2,1,1,1 |
| 5 | All coordinates | 5,3,2,2,2 |

$$
 P_5=\begin{pmatrix}-1&0&-1&1&0&0\\4&2&3&0&1&0\\-2&-1&-1&0&0&1\end{pmatrix},
 \qquad
 P_6=\begin{pmatrix}1&1&1&0&0\\2&1&0&1&0\\-2&-1&0&0&1\end{pmatrix}.
$$

Every length is exhausted. The order of these tests matters. For
example, when the first two rows vanish the length-four coefficients
can still be proportional to $(1,-1,-1,1)$. Testing the two longer
lengths before returning to this vector improves the contact bound
at coefficient exponent three.

For each nonzero term $T^b Z^j$ of $B(a+T,y_a+Z)$ we claim
$$
                         g_a\le r+j+b-L(b).                   \tag{2}
$$
Use the [translated block argument](top-jet-contact.md) with total
degree $t=r+j$ and weight minus coefficient exponent $11-b$.
In this block set $H_i=(-1)^iT^iY_i$, with $Y_0$ translated,
and $V_i=\sum_{q=0}^i H_q$. After extracting $T^{b-11}$,
the $H$-weights are at least $11-b$ and the $V$-weights at least
$g_a+11-b-t$ since $V_i$ substitutes to $(-1)^iT^{i+1}U_i$.
Both have weight at most 11 and last exponent at most two. Thus
(2) holds when $L(b)=0$.

Otherwise a violation permits only $V$-weights strictly above
$11-L(b)$. Set $H_0=V_0=1$ and relax the length cap $t$.
In the expansion of these $V$-monomials into $H$-monomials, the
following coefficient rows vanish on the block.

* All weights below $11-b$.
* Weight eleven at lengths outside four through seven.
* All earlier projections at weight eleven. Each corresponds to
  the translated coefficient at the same $b$ and ordinate exponent
  $t$ minus the projection length, with common sign $(-1)^{11}$.
  A negative exponent gives zero.

The verifier reduces every required projection against these rows
and obtains zero, contradicting the chosen term. All divisions use
pivots with nonzero numerator and denominator of absolute value
below $2^{200}$. The row operations therefore hold in sponsor
characteristic.

## Factoring one coefficient

Write $m=\deg_Y B\le23-r$. Exclude only the at most $m$ polynomial
roots of $B$ over the rational function field. By (1) and the
[separant bound](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree)
the remaining hit probabilities satisfy
$$
 \sum p_a=A,\qquad \sum p_ag_a\ge22D+A+e-7-U,\qquad
                 \sum_{g_a<5}p_a\le U.                        \tag{3}
$$
Indeed the separant has degree at most $\Delta-D+4$ along a
trajectory. Its order at a hit is at least
$g_a-\mathbf1_{g_a\ge5}$ by the first derivative argument alone,
which is independent of the weight bound.

Over the algebraic closure of the constants group the primitive
ordinate factors by multiplicity,
$$
 B=c(X)\prod_i F_i^{\lambda_i},\qquad
 d_i=\deg_Y F_i,\quad \sum_i\lambda_i d_i=m,\quad
 E_i=\deg_{(1,D)} F_i-d_iD .
$$
The $F_i$ are squarefree and pairwise coprime. Put $h_a=\operatorname{ord}_a c$.
Additivity of weighted height and the discount eleven give
$$
            \sum_a h_a+\sum_i\lambda_i E_i\le(23-r-m)D+e.       \tag{4}
$$

At each site take the roots in the translated ordinate over a
valued algebraic closure of the Laurent series field. As in the
[discriminant argument](weighted-quarter.md#discriminant-budget),
one can make all leading coefficients units locally by the same
change $Z=Z'/(1+\xi Z')$ and clearing the binary denominators.
Primitivity allows generic $\xi$ since each fibre is nonzero.
The binary resultant and discriminant valuations are unchanged.
For every positive weight on the translated ordinate and weight
one on $T$, the initial form is unchanged as well, since the
change and the clearing units preserve each leading monomial.

Keep the positive root valuations clipped at one. Encode $t$
copies of $u/t$ by a pair $(u,t)$ in lowest terms. Below one
the multiplicity is divisible by $t$ because the two Newton
edge endpoints have integral exponents. At one use individual
$(1,1)$ pairs. Thus each group gives a multiset $P_i$ with
$\sum t\le d_i$. Let $a_i=\sum_{P_i}u$ at this site. This is
the ordinary translated multiplicity by the Gauss valuation
formula, so specialization on hits gives
$$
                     \sum_a p_a a_i\le d_iD+E_i .              \tag{5}
$$

For (2), form the union of profiles repeating group $i$ exactly
$\lambda_i$ times. Begin at $(b,j)=(0,\sum_i\lambda_i\sum_{P_i} t)$
after stripping the content. In increasing order of distinct slopes
$u/t<1$, with combined pair count $q$, move by $(qu,-qt)$.
The starting point is the special-fibre multiplicity and these
successive vertices are actual terms. There is one useful extra
test. If $u=1$ and exactly one pair of this slope occurs **before**
repeating the groups, also take every intermediate step $(1,-t)$.
Indeed this single primitive edge has no interior lattice point.
At its weight the initial form of the product is a monomial times
a binomial to the power $\lambda_i=q$. All binomial coefficients
are nonzero since $q\le19$. No assertion about interior terms is
needed for other edges. At all retained points (2) gives the ceiling
$$
        g_a\le r+h_a+\min_{(b,j)}(b+j-L(b+h_a)).               \tag{6}
$$

For $i\le j$ let $\delta=\mathbf1_{i=j}$ and write
$$
 P_{ij}=\sum_{(u,t)\in P_i,(v,s)\in P_j}\min(us,vt)-\delta a_i.
$$
The root differences have valuation at least the minimum of the
two clipped valuations. The subtraction removes the diagonal in
the ordered discriminant sum. Consequently
$$
 \sum_a P_{ij}\le d_i(d_j-\delta)D
                 +(d_j-\delta)E_i+(d_i-\delta)E_j .           \tag{7}
$$
For distinct groups this uses the resultant of bidegree $(d_j,d_i)$
and ordinate-index weight $d_i d_j$. For one group the discriminant
has degree $2(d_i-1)$ and index weight $d_i(d_i-1)$. These
homogeneities give (7) from the coefficient heights. The forms
are nonzero by coprimality and separability in large characteristic.

## Exact dual replay

Suppose $\sum p_a^2\le Qn$ with $Q=0.1953$. For each partition
of $m$ recording the geometric root multiplicities, the
[data file](../../../scripts/probes/fourth_order_lists/newton_quarter.json)
supplies a quadratic inequality. Put $M=10^8$. Each record consists
of a table identifier, the partition, and integers
$(c,s,0,q,w,l,(u_{ij}),(v_i))$. Group in increasing multiplicity
order and take pairs in lexicographic order, omitting the trivial
diagonal for $d_i=1$. Only $s$ may be negative. These numbers are
witnesses, and the search for them is unnecessary for verification.

At each site the [verifier](../../../scripts/probes/fourth_order_lists/newton_quarter.py)
checks
$$
 c+(M+w)h_a+\sum u_{ij}P_{ij}
   +\left(s+\sum v_i a_i+l\mathbf1_{g_a<5}-Mg_a\right)p+qp^2
                 \ge0\qquad(0\le p\le1).
$$
It uses the upper endpoint (6), since decreasing contact only
improves the left side. It enumerates every multiset for each
group and every $h_a$ from zero through the number of displayed
entries of $L$. Thereafter (6) increases by one per step and is
already at least five. The resulting increment $M(1-p)+w$ is
nonnegative. The quadratic checks use the two endpoints and any
interior minimum, after clearing denominators.

In the sum at $p=p_a$, the combined coefficients of each $E_i$
from (5) and (7) are checked to be at most $(M+w)\lambda_i$.
Using (4) to pay these terms and the content, then (3) to cancel
$Me$, would imply
$$
\begin{aligned}
 M((r+m-1)D+A-7-U)
 &\le cn+sA+qQn+w((23-r-m)D+E)+lU\\
 &\quad+\sum v_i d_iD+\sum u_{ij}d_i(d_j-\delta)D .
\end{aligned}
$$
The strict reverse holds at both endpoints in $A$ and hence
throughout the interval. The verifier enumerates even the empty
partition. It uses a common weaker table where possible, checking
the componentwise comparison after padding with zeros. Otherwise it
replays each distinct table for that length.

| Length | Partitions | Checks | Minimum strict margin divided by $M$, rounded down |
|---:|---:|---:|---:|
| 4 | 2087 | 2133 | 47047741 |
| 5 | 1597 | 1599 | 65146219 |
| 6 | 1212 | 1228 | 691880 |
| 7 | 915 | 915 | 75339342 |

[NewtonHitMoment.lean](../../../ArkLib/Research/ProximityGap/Frontier/NewtonHitMoment.lean)
proves the quadratic test, truncation in the content order, endpoint
comparison, weighted budget summation and strict moment conclusion.
The local row projections, Newton profiles, geometric degree and
multiplicity estimates and the particular numerical certificates
are inputs to this arithmetic argument.

Run with assertions enabled. Only the Python standard library is needed.

~~~sh
python3 -B scripts/probes/fourth_order_lists/newton_quarter.py
~~~

The support hypothesis is essential to the row reductions. If a
longer term occurs, first control that branch independently or
recompute the projections with the extra rows allowed. For example
a cap $\mu$ on total jet degree plus four times positive length
limits the other top rows in the block of (2) to lengths at most
$\min(t,\lfloor(\mu-t)/4\rfloor)$ with $t=j+r$. This only
justifies the cutoff at length seven in blocks where that bound
is at most seven. A minimum length of three also requires its
own comparison.
