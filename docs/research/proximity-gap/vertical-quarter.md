# Counting words close to exhausting their contact at quarter rate

Let $n=2^{30}$, $k=2^{28}$ and $D=k-1$. For every injective
evaluation grid over a prime field $p\ge P_{\rm BLS}$ and every
positive interleaving width, at most $\lfloor p/2^{128}\rfloor$
words agree with a given centre at **474,344,556 sites** or more.
This proves safety through **599,397,268 errors** and a first
failure floor of **599,397,269**, a gain of 585 errors over
[shifted quarter](shifted-quarter.md). This is a computer-assisted
written proof. The exact crossing remains open.

## Why single out the words with high contact?

The earlier calculation needs an inequality on every word that
solves the same differential equation. In the limiting case the
inequality is almost an equality. A coefficient of the equation
then vanishes frequently even where a word misses. The resulting
loss depends on how the agreement sets of different words overlap.
It is possible to arrange favorable overlaps for one word, but if
every word avoids the loss, their agreement sets have to concentrate
on the same sites.

One way to make that statement useful is to allow **any probability
distribution** on the words. The estimates below show that even the
least concentrated distribution has a large second moment. A
[lower-order interpolation](third-moment-orders.md) can then
choose common site orders that work for all these words. Its
intersection with the equation already available has dimension at
most three. We can afford to count the whole exceptional population
and use a smaller contact allowance for every other word.

## The weight-eleven comparison

Use [the packed scalar setup](tilted-quarter.md) with $A=474344556$,
$\gamma=A-D+4$ and $U=405000$. Write $t,x$ for total jet degree
and degree in the positive slots, and $\mu$ for the maximum of
$t+4x$. Let $G$ be the current primitive squarefree product of
factors of positive last degree. Let $(d,w,q)$ be its total,
derivative weight and last degrees. Let $\Delta$ be its degree
with weights one on $X$ and $D-i$ on $Y_i$, and $g_a$ the order
of the forward substitution at the received point $(a,y_a)$.

Consider the actual triple $(23,11,2)$ with $\mu\le28$. Write
$e=\Delta+11-23D\ge0$. At most $10^{34}+13$ regular solutions
can admit any set $I_f$ of $A$ hits on which
$$
          \sum_{a\in I_f}g_a\ge\Delta+\gamma-U
                         =22D+A-7-U+e.                         \tag{1}
$$
Indeed choose a nonzero coefficient $B(X,Y_0)$ of a positive-slot
monomial of weight eleven and minimum length $r$. Its ordinate
degree $b$ satisfies
$$
      3\le r\le5,\qquad b\le28-5r,\qquad
      \deg_{1,D}B\le(23-r)D+e .
$$
Discard up to $b\le13$ polynomial roots of $B$ over the function
field. Fix one qualifying set for each remaining solution satisfying
(1). Suppose some probability distribution on these solutions
has hit marginals $p_a$ with $\sum p_a^2\le Qn$, $Q=0.200461$.
We always have $\sum p_a=A$.

### Length three

Here $B=[Y_3Y_4^2]G$ is the unique top coefficient of its length.
On $H=\{a:g_a\ge14\}$, maximal-weight divisibility forces
$B(a,Y)=0$ identically, since $b\le13$. On hits the
[cubic variation](cubic-variation.md#a-general-coefficient-lemma)
with $K_3=B$ gives evaluation order at least
$g_a-2-\mathbf1_H(a)$. On misses in $H$ the order is at least one.
Summing for each word and then averaging gives
$$
 \sum_a p_ag_a\le20D+e+2A+\sum_{a\in H}(2p_a-1).
$$
Thus the last sum must be at least $2D-A-U-7=62121347$.
But applying Cauchy–Schwarz to $p_a-1/2$ against signs positive
on $H$ and negative elsewhere gives
$$
 \sum_{a\in H}(2p_a-1)
 \le A-n/2+\sqrt{n(Qn-A+n/4)}<62121347 .
$$

### Lengths four and five

Let $h_a$ be the order of the content of $B$ in $X$ at $a$.
In $B(a+T,y_a+V)$ some monomial $T^{h_a}V^j$ has $j\le b$.
For every nonzero translated monomial $T^iV^j$ the unchanged
jet output of its [homogeneous group](top-jet-contact.md#why-two-units-of-contact-cost-one-power-of-the-site-parameter)
gives $g_a\le r+i+j$. Indeed its positive-slot weight is already
maximal, so no higher weight can contribute to that output.
Thus $g_a\le r+\nu_1(B)$ and, using the top-weight bound with
minimum length three, $g_a\le r-3+\nu_2(B)$. In particular
$$
 g_a\le34,\quad b+r\le12,\qquad
 h_a\ge\max(0,g_a-12,(g_a-9)/2).
$$
The first bound uses primitivity of $G$. On hits the evaluation
order of $B$ is at least $g_a-r$, and on misses at least $h_a$.
Hence
$$
      \sum_a[p_a(g_a-r)+(1-p_a)h_a]\le(23-r)D+e .              \tag{2}
$$
For each site use the quadratic majorant
$$
 pg\le32/5-26p+40p^2+\tfrac35[p(g-4)+(1-p)h] .
$$
To check it, move the last term to the left, minimize $h$ as
above and maximize the resulting piecewise linear expression in
$g$. Its candidates $(g,h)$ are $(9,0),(15,3),(34,22)$. Completing
the square gives the inequality for each one. By (2),
$$
 \sum p_ag_a\le32n/5-26A+40Qn+
              \tfrac35[(23-r)D+e+(r-4)A].
$$
The right side falls short of (1) by at least
$147144695517/3125$, using $e\ge0$.

[VerticalHitMoment.lean](../../../ArkLib/Research/ProximityGap/Frontier/VerticalHitMoment.lean)
proves the subset and quadratic inequalities, including the numerical
contradictions given the displayed budgets. Thus every distribution
has moment above $Qn$. The second row of
[the third-order bound](third-moment-orders.md#conditional-result)
applies to this one $G$, since regularity implies nonzero last-slot
specialization. This proves the exceptional count. The polynomial
and dimension arguments are written.

## Interpolation schedule

Use [shifted quarter](shifted-quarter.md#deletion-before-the-quadratic)
through Middle with the new $A$. The primary, Early and Middle minima
are $3716734212363501965294$, $4484198747531692568$ and
$174796935868580751507260$. In Late, use the following ordinary
comparisons in descending last degree, before the special comparison
above. The entries are minima in total degree and weight.

| Last degree | Pairs |
|---:|---|
| 3 | $(15,12),(9,13),(8,14),(8,15)$ |
| 2 | $(34,10),(24,11),(19,12),(13,13),(10,14),(9,15)$ |
| 1 | $(31,11),(22,12),(17,13),(14,14),(12,15)$ |

Use the earlier cubic and general supports, graded lower bound
$d$ and slope $3/4$. The least margin is
$5126176557037355860480378914724309564513661595$ at $(9,13,3)$.
The only remaining triple dominating $(23,11,2)$ is this triple
itself. Use
$$
 (m,W,v,c,C)=(24000000,23453232,42409728,3913104,115689048).
$$
If $\mu\ge29$ use graded reduction 29 and slope $23/30$.
Otherwise set aside the population in (1). Use graded reduction 23,
allowance $\gamma-U$ and slope $3/4$ for all remaining regular
solutions. Replace $\gamma$ by the reduced allowance both in the
strict degree inequality and in the loss per jet. The margins are
respectively
$$
 220862954827050158721432775055572172237477,\qquad
 1990911111202075764010555151337296898601985582.
$$
At $A-1$ the comparison with reduction 29 gives
$-174448654947552434480178476963927556895698$. This constrains
the fixed test alone.

## The three remaining deletions

At $(17,12,2)$ and $(18,12,2)$ use [the shifted comparison](shifted-quarter.md#the-net-price-of-the-shift)
with unchanged Final support, taking $(L,E)=(65000,350000000)$
and $(50400,75000000)$ respectively. All large-excess comparisons
and 36 adaptive endpoints pass. The minima in the two adaptive
comparisons occur at $(r,e)=(4,0)$ and $(6,0)$.

At $(12,13,2)$ use
$$
 (m,W,v,c,C)=(24000000,23347128,42409728,3990288,115753104),
 \qquad L=2400,\quad E=60000000.
$$
Here $e=\Delta+13-12D$. Use the ordinary affine loss at $e=E$
for every $e\ge E$. The graded lower bound is 20 since the
positive length at weight thirteen is at least four. Below $E$
choose $B$ of minimum top length $4\le r\le12$. We claim
$$
 g_a\le\phi_r+\nu_2(B),\qquad
 \phi_r=\begin{cases}r-4&r\le8,\\ r-6&r\ge9.\end{cases}
$$
The first case is the general top-weight estimate. For the second,
a translated term $T^iV^j$ with $i+\ell\le5$ in the notation of
[the reciprocal series](reciprocal-top.md#the-top-relation-space)
would give a nonzero relation supported in lengths at least nine.
Enlarge the band to $\ell=5-i$ and drop the total degree cap.
For $i=0,\ldots,5$ elimination gives maximum minimum lengths
$5,7,8,8,7,5$. The verifier checks the pivots over the rationals
and their preservation in sponsor characteristic. Thus
$i+\ell\ge6$, giving $g_a\le r+j+2i-6$.

Use the [weighted discriminant sum](weighted-quarter.md#discriminant-budget)
at scale two. Let $h$ be the total height of the primitive linear
factors, including repetitions. Discard up to eight polynomial roots.
Their ordinary multiplicity costs at most $h$ on the hits. The
other factors give nonnegative marks $w_a$, clipped at 25 by
primitivity, with
$$
 \sum w_a\le\frac{3n}{4D}((12-r)D+e-h),\qquad
 \sum_{a\in I}g_a\le K+\sum_{a\in I}w_a,\quad K=\phi_r A+h .
$$
Here $K\le\Delta$ and $K\le12D$ since $\phi_r A+E\le rD-13$.
Start at $m+Lw_a$. Use (4) of shifted quarter with weight
thirteen and $\mu_0=20$ and take $\bar Z$ over early caps
$(v_0-12j,W-13j,c-2j,C-64j)$ in total, weight, last and graded
degrees, with $v_0=\min(v,\lfloor(mA-E)/D\rfloor)$.
Let $\eta$ be the effective average there and
$\sigma=(R(m+25L)-R(m))/(25L)$. The checks give
$0<\eta\le\bar Z$ and $\eta\le3\sigma$. The cost $L\eta h$
is covered by the reduction in the mark bound. Dropping this
saving and using $13\eta\le13\bar Z$, it suffices to have
$$
 S-\mathcal L(20,e,0)+L\left[
 \eta(12D+\gamma+e-\phi_r A)-13\bar Z
 -\frac{3n\sigma}{4D}((12-r)D+e)\right]>0 .
$$
Both endpoints suffice by affinity. The minimum of the 18 checks
is at $r=8,e=0$, with margin
$207985636141769393796682592905157664003141195477710468/53687091$.

## Counting all trajectories

Use [the aggregate accounting](tilted-quarter.md#accounting-for-all-trajectories)
with entry caps $(130,73,13),(64,23,5),(47,15,3),(18,13,2)$.
For Late take the componentwise maximum $(v,W)=(42410400,23453232)$.
For Final take $(268280960,148398740)$ which also covers weight
thirteen. Every special comparison has last degree two. After
deleting a factor the last degree drops, so each exceptional
population can be charged at most once. Reserve
$10^{34}+13+8+14$ uniformly. All raw caps satisfy the earlier
characteristic and starting-level requirements. The 600 terminal
triples and 84,660 cofactor checks give these rounded bounds.

| Terminal last degree | Maximizer | Ceiling |
|---:|---|---:|
| 0 | Empty | 140917377041405576860000838371257378680 |
| 1 | $(47,10,1)$ | 150831136380626577396271602477714684779 |
| 2 | $(16,12,2)$ | 152960487723266234055745179012909826374 |
| 3 | $(14,12,3)$ | 148192371568353531605272781928099123212 |

The minimum budget leaves $1134699898692422373076975513991698111$.
Run the [exact verifier](../../../scripts/probes/fourth_order_lists/vertical_quarter.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/vertical_quarter.py
~~~
