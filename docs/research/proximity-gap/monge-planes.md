# Counting every positive Taylor band

## Why try a new count?

At a fixed interpolation site, the same system of conditions has two
descriptions. One counts allowable powers of a coordinate. The other
counts the planes on which those powers can be tested. In the
[previous estimate](plane-cap.md) we discarded a set of planes and
counted what remained. That gave good bounds on some blocks. It also
left two sources of loss. We sampled blocks because optimizing each
one separately was expensive, and we chose the same planes to discard
for many different monomials.

The first idea here is to group the blocks differently. Grouping by
the lower weight of the band makes the cost of the next power
independent of the moving degree cutoff. The best cut then moves in
only one direction. This makes a full search practical. The second
idea is to examine **which planes can support a given monomial**.
Two triangular changes of basis, one from each end of the band,
confine the surviving planes to a short interval. This gives a second
rank bound with no search. We use the smaller bound separately on
each block. Adding the two savings could count the same dependence
twice.

These arguments refine the initial local rank in
[coupled incidence](coupled-incidence.md). They use its interpolation,
quotient and geometric results. I make no claim of priority for the
search algorithm or for the underlying polynomial reductions.

## 1. A single formula for the entire board

Write $(m,W,v,c)$ for a board. Let $C(t,h)$ count nonnegative
$(i,j,a,r)$ with sum at most $t$, $i+2j+3a+4r<h$ and $r\le c$.
For each $0\le t\le v$ take $t-m<y\le W$, set $M=m+y-t$ and start
with the sum of
$$
                     C(t,\min(M,W+1))-C(t,y).                       \tag{1}
$$
For $M>W$ this is the column bound. For $y\le0$ and $M\le W$ it is
the row bound. For $1\le y,M\le W$ we must **add** an upper bound
on the dimension of an evaluation space. This follows from the two
projections in the [Taylor-band argument](telescoping-quotient.md#initial-rank-in-the-auxiliary-space).
In particular (1) by itself may be negative. We use no previously
computed plane savings.

The points for the evaluation are
$$
 t\ge x\ge b\ge h\ge k'\ge0,\quad k'\le c,\qquad
 M\le x+b+h+k'\le W.
$$
Put $Q=\min(W+1-M,c+1)$ and $D=W+1-M+c$.
By [the rectangle reduction](separate-degrees.md#the-rectangle-in-two-coordinates)
the evaluation space is spanned by $x^ib^jh^a(k')^r$ with
$$
 i+2j+3a+4r<y,\quad 4i+3j+2a+r\le4t-M,\quad r<Q,\quad a+2r<D.       \tag{2}
$$
The first two inequalities imply $5(i+j+a+r)\le5t-m-1$, so there
is no further total-degree test.

For an independent check of the summation of (1), let
$P(t,s)=\sum_{h<s}C(t,h)$. At fixed $t<m+W$ the contribution is
$$
 P(t,\min(m+W-t,W)+1)+(m-t)_+ C(t,W+1)
                   -P(t,W+1)+P(t,t-m+1).
$$
Indeed $M$ runs from $1$ through $m+W-t$. Larger $t$ give no terms.
The verifier computes $C,P$ by the Gaussian binomial numerator with
the shifted term for $r>c$ removed.

## 2. Exact tails of (2)

At fixed $M$ let $T_M(R)$ count the triples in (2) at $i=y-R$,
for $1\le R\le y$. Set $U=4m-5M+4R+1$. The tests on the triple are
$$
         2j+3a+4r<R,\qquad 3j+2a+r<U,\qquad r<Q,\quad a+2r<D.
$$
In particular $T_M(R)$ is independent of $y$. Write $K_{pqs}(L,Q,D)$
for the count using just $pj+qa+sr<L$ and the last two tests.
At fixed $a,r$, the first upper bound on $j$ is at most the
second before rounding precisely when $5(a+2r)\ge3R-2U-1$.
With $d=\max(0,\min(D,\lfloor(3R-2U+3)/5\rfloor))$, we get
$$
 T_M(R)=K_{234}(R,Q,D)-K_{234}(R,Q,d)+K_{321}(U,Q,d).
$$
For $d=0$ the last two counts vanish. For a cap $d>0$ we may
replace $Q$ by $\min(Q,\lceil d/2\rceil)$. The
[four-term identity](coupled-incidence.md#2-a-full-tail-rank-bound)
now applies to both weights. When $d>0$, $U<2W+2$, so even the
reversed-weight table stays small.

Let $H(R)=\sum_{j=1}^R T_M(j)$, with $H(0)=0$. Exactly $H(R)$ columns
have $i\ge y-R$. This counts a spanning family, without assuming it is
independent.

## 3. A monotone search for the best plane cut

Write $B=\min(t,W)$ and let $N_x$ be the population of the plane $x$
for $0\le x\le B$, including empty planes. For $h$ between $0$ and
$B+1$ write $C_B(h)$ for the sum of the $h$ smallest populations.
The first rank bound is
$$
 H(y)-\max\left(0,\max_{\max(0,y-B-1)\le R\le y}
             \{H(R)-C_B(B+1-y+R)\}\right).                           \tag{3}
$$
To see this, choose $s=y-R$ planes to discard, leaving the cheapest
$B+1-s$ planes. In every column with $i\ge s$, replace $x^i$ by
$x^{i-s}$ times the monic polynomial vanishing on those $s$ plane
coordinates. All correction terms lie in (2) with smaller $i$.
This triangular change preserves the span. The changed tail is
supported on the retained planes, giving (3). Choosing $R=y$ pays
for the whole point set. Keeping the zero option matters, since even
the cheapest surviving planes may cost more than the tail.

Fix $M$. As $y$ increases, $t=m+y-M$ increases and hence $B$ grows
by one or stays fixed. For fixed $R$, the number $h=B+1-y+R$ stays
fixed or decreases. Thus the $h$-th smallest plane population cannot
increase. For consecutive legal $R-1,R$ the difference of the raw
scores in (3) is $T_M(R)$ minus this order statistic, so the
difference is nondecreasing in $y$.

Both endpoints of the legal $R$ interval are nondecreasing. If the
smallest maximizing $R$ moved left between two rows, both competing
indices would be legal on both rows. The larger index strictly beat
the smaller one on the earlier row, and summing the consecutive
differences shows it still beats it on the later row. This proves
monotonicity. Find the optimum on the middle row by scanning the
allowed interval. Recurse on either side with the appropriate new
endpoint. Apply the zero option only **after** finding the raw
maximizer. The work is $O(W\log(W+1))$ per $M$.

### Computing populations and prefix costs

Let $F_\lambda(L)$ count nonnegative tuples of weights $\lambda$
with weighted sum strictly below $L$, zero when $L\le0$.
The number with first coordinate at least $x$, sum below $L$ and no
last-coordinate cap is
$$
 U(x,L)=\sum_{S\subseteq\{1,2,3\}}(-1)^{|S|}
  F_{1,2,3,1+|S|}\left(L-(1+|S|)x-\sum_{i\in S}i\right).
$$
Indeed for first coordinate $b_0$ the remaining three form a
partition in a $3$ by $b_0$ rectangle. Expand the Gaussian binomial
numerator and sum the geometric series over $b_0\ge x$.
Remove the case where all four coordinates exceed $c$ by subtracting
$U(\max(0,x-c-1),L-4(c+1))$. Take the difference at $L=W+1,M$,
then the difference at $x,x+1$, to obtain $N_x$ for the full range
$0,\ldots,W$.

The counter repeatedly takes the cheaper of the two endpoints of
this full array and **checks** that the entire resulting order is
nondecreasing. No hypothesis of unimodality is required. If $l_j$
entries came from the left in the first $j$ steps, the cheapest $h$
entries of $[0,B]$ can be taken as a prefix of length
$\min(h,l_{h+W-B})$ and a suffix containing the rest. Indeed, if
the chosen right suffix included all $W-B$ discarded entries,
remove them. Otherwise at least $h$ entries came from the left
before the first right entry in $[0,B]$ was reached. Two prefix
differences give the cost. Even a suboptimal choice of disjoint
prefix and suffix would still give a valid rank bound.

## 4. Different intervals for different triples

For this second bound, relax the reversed inequality in (2). Write
$z=j+2a+3r$, $d=j+a+r$, $u=W-y+1$. For a fixed triple there are
$I=(y-z-d)_+$ powers of $x$. On an individual plane consider
$$
 (x-b)_j(x-j-h)_a\big(\min(c,x-j-a)-k'\big)_r,
$$
where $(v)_e=v(v-1)\cdots(v-e+1)$. At a point where this is nonzero,
successive factors force $b\le x-j$, $h\le x-j-a$ and
$k'\le\min(c,x-j-a)-r$. Using the lower sum constraint gives
$$
 x\ge d+\ell,\qquad
 \ell=\max\left(0,\left\lceil\frac{M-z}{4}\right\rceil,
                         \left\lceil\frac{M-c-z+r}{3}\right\rceil\right).
$$
At the other end use $(k')_r(h-r)_a(b-r-a)_j$. Nonvanishing forces
$k'\ge r$, $h\ge r+a$, $b\ge d$, hence $x\le W-z$.
Both products have leading monomial $\pm b^jh^a(k')^r$ and all
other terms are componentwise smaller. Thus for a downward closed
family of triples we can eliminate that monomial on every plane
outside the interval $[d+\ell,W-z]$. This assertion is about the
span **on each plane separately**. It does not assert a single
global elimination with coefficients independent of the plane.

The first attempt used the raw cutoffs $M-4u$ and $M-c-3u$.
At the edges they need not ensure that all the claimed powers are
available. Instead define
$$
 X=\min(M-4u,\lfloor y/2\rfloor,\lfloor3D/2\rfloor),\qquad
 Y=\min(M-c-3u,\lfloor y/2\rfloor,D).
$$
Take the downward closed family with $r<Q$ and $z<X$ or $z-r<Y$,
where $r<Q$ is required in both cases. For each such triple let
$E$ count the integers $e\ge0$ with
$$
                  4e+z<X\quad\text{or}\quad3e+z-r<Y.                \tag{4}
$$
These integers form an initial interval and $E\le\ell-u$.
In the first case $2j+3a+4r+e\le2z+e<2X\le y$ and
$3(a+2r)\le2z<2X\le3D$. In the second case
$2j+3a+4r+e\le2(z-r)+e<2Y\le y$ and $a+2r\le z-r<Y\le D$.
Thus $I\ge E$ and all triples counted obey the rectangle caps.

Take all $I$ columns for each triple in the family. The sum over
planes of the individual restriction ranks is at most the sum over
these triples of
$$
             (W-z-d-\ell+1)_+=(I-(\ell-u))_+\le I-E .
$$
Charge all other columns individually. The second rank bound is
therefore $K_{1234}(y,Q,D)-\sum E$, with the four-variable version
of the same rectangle count. We compare this directly with (3).
In particular the two estimates need not exclude the same columns.

### Computing the sum in (4)

Let $F_{\alpha,\beta}(L,q)$ count nonnegative $(e,j,a,r)$ with
$\alpha e+j+2a+\beta r<L$ and $r<q$. Compute it as the difference
of the unrestricted counts at $L$ and $L-\beta q$. Put
$B'=X-Y$, $K=\max(0,\min(Q,B'))$, $V=X-4B'+K-1$. Then
$$
 \sum E= F_{3,2}(Y,Q)+F_{4,3}(X,K)-F_{3,2}(Y,K)
                      +F_{3,1}(V,K)-F_{4,1}(V,K).
$$
Start with the second test of (4). At fixed $e,r$ the first test
has a larger cutoff on $j+2a$ precisely for $e+r<B'$. For $r<K$
swap the two counts on the entire range and undo the swap on
$e\ge B'-r$. In this last part put $e=e'+B'-r$ and replace $r$
by $K-1-r$. Both translated cutoffs become $V$ since
$X-4B'=Y-3B'$. This also shows why the two cutoffs can be truncated
separately. Using the original crossover $c-u$ after truncation
would be unjustified.

## 5. Consequences for lists

Let $n=2^{30}$, $k=n/r$ and
$$
 P_{\rm BLS}=52435875175126190479447740508185965837690552500527637822603658699938581184513.
$$
For prime $p\ge P_{\rm BLS}$, every injective grid of length $n$
over $\mathbb F_p$ and every positive interleaving width, at most
$\lfloor p/2^{128}\rfloor$ messages have $A$ or more joint
agreements with one received word at these inputs.

| Rate | $A$ | Safe errors | First failure at least | Gain over [plane caps](plane-cap.md) |
|---|---:|---:|---:|---:|
| $1/2$ | 724,378,508 | 349,363,316 | 349,363,317 | 114,986 |
| $1/4$ | 475,931,503 | 597,810,321 | 597,810,322 | 214,504 |
| $1/8$ | 313,291,913 | 760,449,911 | 760,449,912 | 375,786 |
| $1/16$ | 207,197,844 | 866,543,980 | 866,543,981 | 452,949 |

Here are the full per-site upper bounds from (1) and the smaller of
the two evaluation estimates. All eight rank supports are unchanged
from [coupled incidence](coupled-incidence.md).

| $r$ | Primary rank | Auxiliary rank | Primary bands | Auxiliary bands |
|---:|---:|---:|---:|---:|
| 2 | 17679039245730782 | 22054134568995978591 | 2226591 | 24569122 |
| 4 | 52580618458619829 | 81437201300125835516 | 4755276 | 55667944 |
| 8 | 333600801561258723 | 142154856184571671587 | 10476600 | 81181320 |
| 16 | 539376255454685121 | 249984614315132270532 | 13552470 | 108981300 |

Use $D_0=k-1$ and the notation $Z_4,P_4,R_4$ of that proof. Start at
the primary support degree $v_4$. Set
$$
 L_4=\left\lfloor(D_0 P_4+nR_4)/(Z_4-1)\right\rfloor+1.
$$
The first attempt to use the lowered rank without changing $v_4$
failed the strict condition $D_0v_4<L_4$. Whenever it fails, replace
$v_4$ by $\lfloor(L_4-1)/D_0\rfloor$ and recompute both moments and
$L_4$. Each such step decreases $v_4$. The old rank bound remains
valid on the smaller support. Analogously use auxiliary source
degree $\min(v,\lfloor mA/D_0\rfloor)$ with its own moments.
The verifier checks the strict inequalities on the final supports.

| $r$ | $v_4$ | $L_4$ | $l$ | Auxiliary source degree | Primary contact margin | Critical $(d,w,q)$ | Quotient margin |
|---:|---:|---:|---:|---:|---:|---|---:|
| 2 | 3110 | 1680509508888 | 39 | 10187 | 167126066 | (9,7,1) | 58662962335534799840 |
| 4 | 4097 | 1099882109254 | 44 | 14183 | 115962672 | (5,9,2) | 55159534879974425052 |
| 8 | 6569 | 881779886640 | 62 | 18673 | 178540064 | (12,8,2) | 326662257623307402982 |
| 16 | 8642 | 581682595535 | 64 | 24699 | 5654062 | (15,9,2) | 448334081433724426544 |

Use the ordinary primary charge throughout. The residual degree
limits start at weights four and eight respectively. A zero in
the second column of limits uses the previous frequency test
through degree eleven and the ordinary test from degree twelve.

| $r$ | Linear limits | Quadratic limits | Charge ceiling |
|---:|---|---|---:|
| 2 | 20,18,14,8 | empty | 141710905878254272713349160832106581538 |
| 4 | 26,24,22,18,14,8 | 0,4 | 148033794350050773262024014874762761068 |
| 8 | 33,31,28,25,22,17,10 | 0,5 | 101695793738016142232797533723323304249 |
| 16 | 41,39,36,32,29,24,17,9 | 21,14,7 | 150101255693113944368549952359615648844 |

All four ceilings are strictly below
$\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
Apply the coupled-incidence bound and pack the interleaving coordinates
over the rational function field as in that proof. This establishes
the claimed list bounds, leaving the exact first failures open.

## 6. Verification

Run from the repository root with a C++17 compiler supporting 128-bit
integers and Python 3 with assertions enabled.

```sh
python3 -B scripts/probes/fourth_order_lists/test_monge_planes.py
python3 -B scripts/probes/fourth_order_lists/monge_planes.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/MongePlanes.lean
```

The [counter](../../../scripts/probes/fourth_order_lists/monge_planes.cpp)
uses signed 64-bit counts for individual blocks. At $W\le10600$
even $32\binom{2W+8}{4}<2^{63}$, which dominates the intermediate
table sums, differences and costs. Per-$M$ sums use signed 128-bit
integers and are range checked before output. The
[verifier](../../../scripts/probes/fourth_order_lists/monge_planes.py)
sums them using Python integers, regenerates the moments, checks
each cut and maximizes over all residual cases.
The [small checks](../../../scripts/probes/fourth_order_lists/test_monge_planes.py)
compare the tails, populations, optimizing choices and projected counts
against enumeration on 1,027 bands. They compare 156 homogeneous
layers against direct elimination modulo 65537.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/MongePlanes.lean)
checks the terminal arithmetic given the supplied ranks, moments,
worst loss and maximizing charge. The rank bounds, maximizations
and geometric list argument are external to that formal check.
