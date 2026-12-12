# A second grading for the quarter-rate quadratic

Let $n=2^{30}$ and $k=2^{28}$. On every injective grid over a prime
field of size $p\ge P_{\rm BLS}$, at every positive interleaving width
and every centre, **474,382,395 agreements** suffice for list size at
most $\lfloor p/2^{128}\rfloor$. Thus the first failure is at least
**599,359,430**, a gain of 125,742 over
[the quarter-rate differential cuts](quarter-cuts.md). This is a
computer-assisted written result. The exact crossing remains open.

Write $t$ for a monomial's total jet degree, $x$ for its number of
positive-order factors and $w$ for its derivative weight. The
interpolation supports bound $t+4x$. We use that same degree to
decide what to do with the last quadratic of total degree 17 and
weight 12. High degree in $t+4x$ makes the quotient test cheaper.
Low degree lets us count regular trajectories in a smaller space,
using $t+x$ in place of $t$.

## Interpolation and the four deletion stages

Use the [quarter-rate setup](quarter-cuts.md#interpolation-and-deletion-tests)
with $A=474382395$, $D=k-1$, $\gamma=A-D+4$ and $\ell=31$.
At multiplicity $m$ impose caps $W,v,c,C$ on $w,t$, last degree
and $t+4x$, respectively.

| Stage | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2310 | 2264 | 4058 | 416 | 11180 |
| Early | 500 | 487 | 884 | 80 | 2415 |
| Middle | 2800 | 2727 | 4950 | 451 | 13524 |
| Late | 60000 | 58440 | 106080 | 9660 | 289800 |
| Final | 151800000 | 147898740 | 268260960 | 24963510 | 731630460 |

Write $Z,P,U,R$ for the jet count, the total and weight moments
and the local rank bound. The [triangular count](triangular-count.md)
computes these four quantities directly for every support.
The primary cutoff $L_0=mA-30\gamma=1089644924130>Dv$ has margin
$$
 L_0(Z-1)-DP+U-nR=16015970927198568604454 .
$$
This gives the two independent equations of multiplicity at least 31.
Form the initial squarefree product of all common factors involving
$Y_4$ with minimum exponent at least 31. Its caps on total degree,
derivative weight and last degree are $(130,73,13)$.

For each current product write $(d,w,q)$ for its three degrees
and $\mu$ for its degree in $t+4x$. Use the earliest applicable
[graded quotient test](graded-tilt.md#the-quotient-test), delete a
factor missed by the resulting auxiliary and repeat. At the first
three stages use $\mu\ge d$, the ordinary allowance $\gamma$ and
the [positive-width correction](joint-quarter.md#a-correction-for-negative-coefficient-widths).
A test applies to every coordinatewise larger triple by monotonicity.

* Early tests $(65,4,1)$ and $(6,24,1)$, leaving caps $(64,23,5)$.
* Middle tests $(48,4,1)$ and $(4,16,1)$, leaving $(47,15,3)$.
* Late tests the following pairs $(d,w)$ at each indicated $q$.

| $q$ | Pairs |
|---:|---|
| 1 | $(31,11),(22,12),(17,13),(14,14),(12,15)$ |
| 2 | $(34,10),(23,11),(18,12),(12,13),(10,14),(9,15)$ |
| 3 | $(15,12),(9,13),(8,14),(8,15)$ |

The minimum margins are $5755642072808613113$,
$212559441783613255442670$ and $1239585143993330074050792180297$
in stage order. Among the 601 triples left, including the empty
product, the only triple dominating $(17,12,2)$ is that triple
itself. There we use Final if $\mu\ge33$. One deletion strictly
decreases last degree, so Final can be used at most once.
The other branch retains this triple with $\mu\le32$.

## Summing the final loss

The final support has $Dv\le mA$, so the signed surplus
$mAZ-DP+U-nR$ needs no correction. For the $j$th quotient put
$$
 W_j=W-12j,\quad c_j=c-2j,\quad C_j=C-33j,\qquad
 u_j=\frac{mA+W+\gamma-j(17D+\gamma)}D .
$$
Here $1\le j\le\min(\lfloor v/17\rfloor,\lfloor W/12\rfloor,
\lfloor c/2\rfloor)=12324895$. For each positive-slot monomial
of length $x$ respecting $W_j,c_j$, a nonzero width difference
requires $x\le t<u_j$ and $t\le C_j-4x$. Each difference costs at
most $\gamma$. Dropping $t\le v-17j$ bounds the cost by
$$
 \gamma\,[\min(u_j,C_j-4x)-x+1]_+ .
$$
We have $u_j\ge W_j\ge x$. Write $\tau_j=\lfloor(C_j-v+18j)/4\rfloor$.
The bracket is at most
$$
 u_j+1-x+(5x-C_j)_+-
 (4x-C_j+u_j)\mathbf1_{x>\tau_j}.                       \tag{1}
$$
Indeed subtracting the full positive part in the last term gives
the untruncated minimum plus $(5x-C_j)_+$, enough to cover a negative
width. Replacing that positive part by the indicated product can
only increase the result.

Sum the first two terms using unrestricted partition counts and
length sums with weights $1,2,3,4$, subtracting the shift by $c_j+1$
copies of the last slot. For each remaining term write $x=x_0+l$,
where $x_0$ is one above the threshold $\lfloor C_j/5\rfloor$ or
$\tau_j$. In both cases $2x_0>W_j$ by the endpoint checks on the
affine bounds. For exponents $b,a,r$ in slots two through four the
only remaining constraint besides $r\le c_j$ is
$$
                l+b+2a+3r<W_j+1-x_0 .
$$
Indeed $b+a+r\le W_j-x<x$, so the slot-one exponent is nonnegative.
Subtract the shift by $c_j+1$ in $r$ as before. The needed count
and first moment in $l$ use weights $1,1,2,3$. The moment is the
strict prefix of the count, by counting each unit up to $l$.

The verifier uses the [decreasing-cap sums](decreasing-cap.md).
Split the thresholds into residue classes modulo five and four
respectively, so their arguments are affine. Restrict each count
to positive arguments. Counts have degree at most four and first
moments at most five on residues modulo twelve, by the generating
series with denominators $1-z^i$ for the four weights and a prefix
factor $1-z$. A first moment introduces at most one more factor.
After multiplication of counts by affine coefficients, seven
values per residue suffice to sum the degree-five polynomials by
finite differences. This gives the exact rational upper bound
$\gamma$ times the sum of (1).

The final surplus minus this upper bound is
$$
 \frac{1881875875417875594269246833508135072862839971107791096}
 {268435455}>0 .
$$
The verifier gets a negative margin with the same estimate at
$A-1$. This limits the fixed estimate only.

## The retained quadratic

Consider first an irreducible $H$ of the special triple with
$\mu\le32$. We have $4(t+x)\le32+3\cdot17=83$ on every monomial,
hence $t+x\le20$. Use caps on $(t+x,w)$. The first slot has
degree pair $(1,0)$ and positive slots have pairs $(2,i)$.
Use the notation and formal differentiation of the
[finite Taylor graph](finite-taylor-graph.md#differentiation-and-vanishing).
The raising operator adds at most $(1,1)$ and the last partial
saves $(2,4)$. Thus the word symbols have the following caps.

| Symbol | Pair |
|---|---|
| $H$ | $(20,12)$ |
| $S=H_z$ | $(18,8)$ |
| $R=\mathcal P H$ | $(21,13)$ |
| $B=H_{zz}$ | $(16,4)$ |
| $U=\mathcal P S,\ W_1=R_z$ | $(19,9)$ |
| $Z=\mathcal P R$ | $(22,14)$ |

Set $E=(19,9)$. The operator $\mathcal V=S\mathcal P-R\partial_z$
adds at most $E$. The only ladder fraction $t_1=BR/S$ fits level
one by $(16,4)+(21,13)=(18,8)+E$. The
[ladder recurrence](separant-ladder.md#why-adjoin-several-fractions)
for $\mathcal Vt_1$ fits $2E$ since both $(\mathcal PB)R$ and
$BZ$ have those caps. Thus $N_j$ fits $(2,4)+jE$.
The local filtration and numerator vanishing use only the formal
identities, so remain unchanged. Take $L=k+1000$, $h=k+396$.
Clearing by $S^h$ puts all coordinates in level $L$, including
the powers of $Y_0$ through $2401$, with local weight at least $h$.

### The covered degree calculation

Use the [twelfth-power cover](separant-ladder.md#a-finite-free-cover).
In the chamber $s>2t$ the ambient count for caps $(s,t)$ sums
$s+1-2x$ over positive-slot monomials of weight at most $t$.
Thus its degree-five part is
$$
             \frac{5st^4-(25/6)t^5}{24\cdot5!},
$$
since the length correction doubles. As before the residue period
divides twelve. The corresponding fivefold derivative is
$$
 \Psi((s_i,t_i)_{i=1}^5)=
 \frac{\prod_i t_i}{24}\left(\sum_i s_i/t_i-25/6\right).
$$

One boundary check changes in the
[base-point count](finite-taylor-graph.md#counting-the-base-points).
Give the homogenizing variables $a,b$ degrees $(1,0),(0,1)$.
Where one of $a,V_0$ and one of $b,V_1,\ldots,V_4$ are nonzero,
all the generic symbol values are independently available except
possibly at $b=V_2=V_3=V_4=0$. Indeed an index at least two can
supply the required weight using the twelvefold scaling and at most
one unit of the first degree per unit of weight. On the exceptional
locus the caps force $H,R,Z$ to vanish. The five equations
$$
                  H=S=R=W_1-U=BZ-U^2=0
$$
then force $S=U=W_1=0$. These three values are still independent
since $18\ge2\cdot8$ and $19\ge2\cdot9$. The locus has dimension
at most three, so the generic intersection cannot contain a
two-dimensional scaling orbit. Elsewhere the original argument
excludes the boundary and $B=0$ and gives simple affine points.

For the ladder coefficient quotients only $H$ and the pair $H,S$
are needed. The exceptional locus has codimension four, so cannot
cause an excess-dimensional component for either system. The
Koszul arguments therefore still apply. In high diagonal bidegrees
$12lE$ the irrelevant contributions vanish since $19>2\cdot9$.
In fact at least $12l(19-2\cdot9)$ factors come from $a,V_0$ and
at least $12l\cdot9/4$ from the other group, up to fixed shifts.
The generic $H$ has full ordinary degree $12\cdot20$ thanks to
the zero slot, so the constant-rank specialization argument still
works with that degree bound.

Writing symbols also for their cap pairs gives
$$
 T=\Psi(H,E,E,E,E)+\Psi(H,S,E,E,E)=78003/4+17739=148959/4,
 \qquad J=\Psi(H,S,R,E,2E)=47070 .
$$
The four local parameters $S,T_0,Q_0,BF_0$ fit levels bounded by
their weights $3,1,1,2$ as before. In particular $BZ$ fits $2E$.
Thus [simultaneous jet subtraction](finite-taylor-graph.md#subtracting-simultaneous-weighted-jets)
bounds the regular charge by
$$
                 L^4T-h^4J/6=152628909021003544616824261521598154496 .
$$
A reducible product at this triple has two last-linear constituents.
The largest sum over all such partitions rounds up to
12892523049147706713320039454089196288.

## Accounting for all trajectories

Follow [the quarter-rate charges](quarter-cuts.md#charging-all-trajectories)
with the following choices. For terminal triple $(d,w,q)$ retain
the small-component charge at full primary caps and the singular
charge for the entire initial product at $(130,73)$. For the
outside charge subtract $(31d,31w)$ from the primary caps before
compression, as the terminal product divides the initial one.
This gives compressed caps $(261-2d,146-2w)$. In both threefold
charges enlarge the lower-dimensional leading term to $V_2(s,t+1)K_2$.

The coordinatewise caps at the first use of each auxiliary are
$(130,73,13),(64,23,5),(47,15,3),(17,12,2)$, respectively.
For caps $(i,j,r)$ subtract the terminal triple. If $q\ge r$,
$i-d\le0$ or $j-w<4$, no deletion can have used this stage, since
each removed factor consumes at least $(1,4,1)$. Otherwise use
aggregate caps $(\max(i-d,j-w+1),j-w)$ for the deletion charge.
This is valid even if the stage uses multiple auxiliaries, since
the product at entry contains every factor removed there and the
terminal product.

For the 600 ordinary triples maximize over all partitions into
constituents satisfying $4q\le w\le4d$ with positive last degree.
Keep the earlier four-dimensional estimate for each constituent,
taking the minimum with the [finite Taylor graph bound](finite-taylor-graph.md)
when its last degree is two or three. Use the special bound above
for the remaining triple. The rate assumptions follow from
$6(A-k)\ge n$ and $6A\ge n$. The largest starting cap is
$268260960<k-2600$, and every charge is below $10^{44}$ with
$7^4\cdot10^{44}<p$.

| Last degree | Maximizing triple | Total ceiling |
|---:|---|---:|
| 0 | $(0,0,0)$ | 65807955293868663618315132598875452486 |
| 1 | $(47,10,1)$ | 150821132364091052275205613936063579166 |
| 2 | $(17,12,2)$ | 153523661315023557558066416067598204348 |
| 3 | $(14,12,3)$ | 148182367551817412800594489810761083201 |

The slack is 571526306935098870755738459303320137.
Run `python3 -B scripts/probes/fourth_order_lists/tilted_quarter.py`
from the repository root with assertions enabled. The
[verifier](../../../scripts/probes/fourth_order_lists/tilted_quarter.py)
checks the five ranks, 20 tests, 84,660 cofactor inequalities and
601 terminal triples. It compares the accelerated loss with six
direct controls and checks the three mixed degrees by covered
finite differences. The geometry and arithmetic remain outside Lean.
