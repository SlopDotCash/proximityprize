# Weight eleven and degree 26 at 722,350,000 agreements

Take the [packed scalar setting](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
with one centre, any positive interleaving width and any injective
grid over a prime field of size at least the BLS scalar prime. Put
$$
 n=2^{30},\quad k=2^{29},\quad D=k-1,\quad
 A=722350000,\quad \gamma=A-D+4=185479093.
$$
Let $H$ be one primitive fourth-order equation irreducible over
$F(X)$, of derivative weight 11, total jet degree 26 and degree
$q\in\{1,2\}$ in the last slot. At most
$$
 P=41585717430359245963748439981424640000
$$
distinct degree-at-most-$D$ trajectories with at least $A$ hits
can satisfy $H$ with nonzero evaluated last partial. This is below
the [residual population](residual-synthesis.md) of
$146759943553630590310599705471681762236$. The argument applies
without an assumed grade or discounted degree bound.

## Excluding large grade and excess together

Suppose the population exceeds $P$ and fix $A$ marks per trajectory.
Write $t,x,p,s$ for total jet degree, positive-slot length, derivative
weight and last exponent on a monomial. Let $\mu=\max_H(3t+2x)$ and
write the discounted degree as $\Delta=26D-11+e$. A degree-26
monomial gives $e\ge0$ and $\mu\ge78$.

Apply the [maximizing cofactor comparison](focused-grades.md#six-degrees-and-four-grades)
with support
$$
 (m,W,v,c,h)=(20000000,14798000,26910000,2772000,94032000).
$$
The support imposes $t\le v$, $p\le W$, $s\le c$ and $3t+2x\le h$.
Write $Z,T,U,\rho$ for its count, sums of degree and weight, and
triangular rank at order $m$. The surplus is
$$
 S=mAZ-DT+U-n\rho=62798539504580617918507135751075167587315476905.
$$
The [regular section bound](primary-w-half.md#regular-proper-sections)
is $\lceil Q_3\phi(26,11;v,W)\rceil=P$ with $Q_3=8(k+80)^3/3$.
Consequently some regular trajectory escapes the cofactor section.
The resulting dimension comparison forces $S\le\gamma L$, where
$L$ sums the shifted monomial counts below.

Test $\mu\ge a$ and $3e\ge bD$ together. At positive deficit $j$
each polynomial generator of the deficit space is divisible by $H^l$ with
$l=\lceil j/\gamma\rceil$,
so each $l$ occurs at most $\gamma$ times. For $L$ count nonnegative
jet exponents and $l\ge1$ satisfying
$$
\begin{gathered}
 t+26l\le v,\quad p+11l\le W,\quad s+l\le c,\quad 3t+2x+al\le h,\\
 3t+(79+b)l\le\lfloor 3(mA+W+\gamma)/D\rfloor.
\end{gathered}
$$
The first four bounds follow by additivity of the maximum gradings,
using $q\ge1$. The last follows from
$Dt\le mA+W-j-l(\Delta+11)$, $j>(l-1)\gamma$,
$3\gamma\ge D$ and $3e\ge bD$.
Primitivity gives polynomial quotients, so their coefficients have
nonnegative degree in $X$ whenever nonzero. Apply the degree estimate
to each generator before taking the $F(X)$-span. Multiplication by a
rational function may change coefficient degrees, but the allowed
jet monomials still span all the quotients. Division by $H^l$ is
injective, so their count bounds the dimension at this deficit.

| $a$ | $b$ | $L$ | $\lceil S/L\rceil-\gamma$ |
|---:|---:|---:|---:|
| 98 | 0 | 338368596011907347817073102735833958292 | 113011 |
| 96 | 5 | 337651994547559260783807649353075814765 | 506895 |

Both margins are positive. Thus $\mu\le97$, and whenever $\mu\ge96$
we have **$3e<5D$**. These constraints apply to $H$ itself, so the
whole population remains available for the comparisons that follow.

## Actual degree in interpolation and retained degree in contact

Choose a shortest weight-eleven positive-slot monomial of length
$r$ with nonzero coefficient $B(X,Y_0)$. We have $3\le r\le11$
and $11\le3r+q$. Enumerating $r=3$ for both last degrees is safe.
Group the primitive factors of $B$ by exact multiplicity. In the full
partition $\pi'$ repeat each multiplicity by its group's ordinate
degree. Delete the parts occurring exactly once to obtain $\pi$.
The leading ordinate term of $B$ gives
$$
 d_0=r+\sum\pi\le t_0=r+\sum\pi'\le26,\qquad
 \max(78,3t_0+2r)\le\mu\le97.
$$

When $d_0\le21$, mark only 722 million hits and apply the
[four-section comparison](higher-weights.md#accounting-for-contact-and-width).
Its Newton budgets use $d_0$, its shifts are lower bounds, and the
section charge here uses degree 26. The replay includes these 981
partitions and 190959 compressed states.

For $d_0\ge22$, enumerating full partitions and deleting singleton
groups gives the same 1751 retained patterns as direct enumeration.
The [signed data](../../../scripts/probes/fourth_order_lists/degree_26_half.json)
select 53 retained patterns by this deletion. For the other 1698
use the [two ranges](extended-higher.md#two-intervals) with shifts
$(26,11,1,a)$ in degree, weight, last exponent and grade. Interpolation
still divides by $H$ of actual degree 26 even when $d_0<26$.
Use $a=78$ except at $(r,\pi)=(10,1^{14})$, where
$3d_0+2r=92$ guarantees $a=92$. Count $L$ as above with the new
support and omit the final height inequality.

The [eight-interval curvature bounds](nine-ranges.md#occupied-orders-in-eight-intervals)
still apply since the largest positive displacement decreases.
The parameters are
$$
\begin{aligned}
 (m,W,v,c,h)&=(320000,235968,429120,43904,1510720),\\
 Z&=1744965331320349848948844,\\
 S&=1037730983552911646371057620097078892,\\
 J&=48212266267941704879/8,\quad K=12202524895087203112,\quad \ell=289547.
\end{aligned}
$$

| $a$ | $L$ | Cutoff $U_0$ | $10^6V_0$ | Uniform floor | Variance floor |
|---:|---:|---:|---:|---:|---:|
| 78 | 5806869682817175331476478942 | 6800000 | 152 | 295 | 594 |
| 92 | 5720706155355743103308448513 | 4100000 | 93 | 205 | 554 |

Divide the following quantities by $mZ$ and round down to obtain
the two floors.
$$
\begin{aligned}
 &S-(\gamma-U_0)L,\\
 &S+(\lfloor n\ell V_0\rfloor-A)Z-n(J\ell^2V_0/2+K\ell/12)-\gamma L.
\end{aligned}
$$
The first covers trajectories with deficit
$u_f=\Delta+\gamma-\sum_{a\in I_f}g_a\ge U_0$ by uniform orders.
On the remaining trajectories the adjusted Newton estimate gives
$\mathbb E u_f\ge B_\pi-2-QnV$ for every distribution, where $V$ is
the marking-frequency variance and $Q$ includes division by $10^9$.
The correction $2=11-9$ comes from the weight. The verifier checks
$B_\pi-2-QnV_0>U_0$ on each pattern, using the prices of
[signed 7225](../../../scripts/probes/fourth_order_lists/signed_7225.json)
with [higher-weight overrides](../../../scripts/probes/fourth_order_lists/higher_7224.json)
or the default discriminant prices. The minimum floor over 871635
compressed local checks is 220947 at the grade-92 pattern.
Thus every distribution on this range has $V>V_0$. The
[minimum-norm construction](nine-ranges.md#successive-deficit-ranges)
and second floor yield a section for this range as well.

## Paying for height with a bound on excess

The 53 signed patterns give 57 full patterns after restoring every
possible singleton group. Check both $q$ and every integer grade
from $\max(78,3t_0+2r)$ through 97. The 55 ordinary patterns use
[the signed comparisons](signed-7225.md#signed-rows-and-population)
with weight-eleven bands and the new marking. Testing both centred
alternatives when applicable gives 578 comparisons and minimum
floor 1026648.

The two remaining patterns have $r=9$ and $\pi'=1^{17}$ or
$1^{15}2$. Then $t_0=26$ and $\mu\ge96$, so $e<5D/3$.
Use $(100000,84026,135988,16964,480000)$ and subtract exactly
$(26,11,q,\mu)$ from the multiplier caps. Let primes denote
multiplier data, $Y=Z'$ and $z=\rho'(m)-\rho'(m-1)$. Put
$$
 F_0=mA(Z-Y)-D(T-T')+U-U'+(26D-11)Y-n(\rho-\rho').
$$
The signed quotient and convexity give a proper section if
$F_0+eY>z\sum_a g_a$. With $M=10^9$ take the following height
prices $H_*$ and vectors $v_*$ in order of upper triangular pair
charges followed by full-fibre indicators. Neither uses a centred term.

| $\pi'$ | $v_*$ | $H_*$ |
|---|---|---:|
| $1^{17}$ | $(29439881,0)$ | 1471994120 |
| $1^{15}2$ | $(0,129535481,0,518141928,0)$ | 2849780616 |

For local charges $c_a$ and content order $h_a$, choose the smallest
nonnegative integer $b$ satisfying
$$
 Mzg_a/Y\le b+H_*h_a+v_*\cdot c_a .
$$
The verifier enumerates the Newton states with packet edges. It
suffices to check the first content order on each constant-loss run
because $H_*\ge Mz/Y$. For each group $i$ the height coefficient
in the [group budgets](signed-7225.md#groupwise-charges) is at most
$H_*$ times its multiplicity. Write $C$ for the priced constant part
of those budgets. With ordinate degrees $d_i$, a diagonal pair
contributes $d_i(d_i-1)D$, a distinct pair $d_i d_jD$ and a full
indicator $n-A+D$, each times its price. Since $t_0=26$, the
content and multiplicity-weighted height excesses sum to at most $e$.
Thus $Mz\sum_a g_a/Y\le nb+C+H_*e$. Both prices have $H_*>M$.
Subtracting $Me$ and using $3e<5D$ shows that it suffices to check
$$
 3MF_0>Y\big(3nb+3C+5D(H_*-M)\big).
$$
The floors after subtracting the right side and dividing by $3MY$
are all strictly positive.

| $\pi'$ | $q=1,\mu=96$ | $q=1,\mu=97$ | $q=2,\mu=96$ | $q=2,\mu=97$ |
|---|---:|---:|---:|---:|
| $1^{17}$ | 74179605 | 73040480 | 74336448 | 73197460 |
| $1^{15}2$ | 163961952 | 162822827 | 164118668 | 162979807 |

## Population and replay

For fixed $H$ only one coefficient and partition need be used.
At most four sections of caps $(429120,235968)$ suffice, including
the small retained degrees. With filtration $(26,12)$ and up to 52
coefficient roots and group means, the population is at most
$$
 \lceil Q_3\phi(26,11;4\cdot429120,4\cdot235968)\rceil+52
 =2652512529845211356183108136625766452<P.
$$
All levels are below $k-2600$, $6A\ge n$ and $10(A-k)\ge n$.
This contradicts the starting assumption. The unconditional bound
is the larger cofactor charge $P$.

The [verifier](../../../scripts/probes/fourth_order_lists/degree_26_half.py)
checks both population charges by default. Run from the repository
root with the following option to include all arithmetic comparisons.

    python3 -B scripts/probes/fourth_order_lists/degree_26_half.py --full
