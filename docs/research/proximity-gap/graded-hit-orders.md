# Common site orders on a graded quarter-rate support

The [minimum-norm method](third-moment-orders.md) can use the fourth
slot too. This gives a smaller required hit moment, **0.1953**, at
the price of a quotient comparison. The grading $t+4x$ introduces
a complication. Increasing the ordinate exponent can lose a promotion
of several orders, so the contact orders need no longer increase
with that exponent. An injection controls how often any one order
can occur.

## Conditional population result

Work in the packed scalar setting on any injective grid in sponsor
characteristic. Put
$$
 n=2^{30},\quad k=2^{28},\quad D=k-1,\qquad
 A_0=474340000\le A\le474345000=A_1,\qquad \gamma=A-D+4.
$$
Fix one primitive polynomial $G(X,Y_0,\ldots,Y_4)$ irreducible in
the jet variables over the function field. Its total jet degree,
derivative weight and last degree are $(d,w,2)$ in the table below.
Use discounted degree $\Delta$ with weights $1,D,D-1,\ldots,D-4$.
Count distinct polynomials $f$ of degree at most $D$ solving $G$
on their Hasse jets with nonzero separant along the trajectory.

For each word of a finite sublist choose $A$ hits $I_f$ against one
centre. Assume that **every probability distribution** on this
sublist satisfies
$$
      \frac1n\sum_a p_a^2\ge Q=0.1953,\qquad p_a=\Pr(a\in I_f).   \tag{1}
$$
Then one auxiliary of the indicated weighted support vanishes on the
entire sublist and cuts $G$ properly. Thus if (1) holds on all the
regular words with at least $A$ hits, the weighted charge alone suffices.

There is also a two-part version. Let $g_a$ be the forward order of
$G$ at the received mark, as in [the cubic comparison](cubic-hit-moment.md#statement).
Take as sublist the regular words admitting $A$ hits with
$$
                  \sum_{a\in I_f}g_a\ge\Delta+\gamma-U.          \tag{2}
$$
Assume (1) just for one choice of such sets on this sublist. The
remaining regular words with at least $A$ hits satisfy the strict
reverse of (2) on every choice of hits. The uniform support in the
table gives a second proper auxiliary on that complement. A smaller
$U$ would require a new comparison unless the stronger hypothesis
on (1) is supplied separately. Empty populations cost zero.

| $d$ | $w$ | Weighted | Uniform | $U$ |
|---:|---:|---|---|---:|
| 23 | 11 | Small | First | 405000 |
| 12 | 13 | Small | Second | 405000 |
| 19 through 21 | 12 | Small | Second | 405000 |
| 18 | 12 | Small | Second | 800000 |
| 17 | 12 | Large | Second | 3300000 |
| 16 | 12 | Large | Second | 6000000 |

The supports have local order parameter $m$, weight cap $W$, total
degree cap $v$, last cap $c$, and cap $C$ on $t+4x$ where $t$ counts
all jet factors and $x$ counts those of positive order.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ | Scale $L$ |
|---|---:|---:|---:|---:|---:|---:|
| Small | 10000 | 9773 | 17667 | 1631 | 48207 | 13425 |
| Large | 40000 | 39092 | 70668 | 6526 | 192828 | 53715 |
| First | 1000000 | 977300 | 1766700 | 163150 | 4820700 | 0 |
| Second | 1000000 | 972830 | 1766700 | 166310 | 4821100 | 0 |

## The injection

For $Y_0^bY_1^iY_2^jY_3^aY_4^r$ put
$x=i+j+a+r$, $t=b+x$, $w'=i+2j+3a+4r$, $z=W-w'$,
$c'=c-r$. In the [triangular basis](triangular-contact.md#formula)
let $\delta_0$ be the largest promotion before imposing the grade
cap. Set
$$
 h=\left\lfloor(C-5x-b)/4\right\rfloor,\qquad
 F(u)=3u+\min(u,c').
$$
The grade cap adds exactly the constraint $u\le h$ on the number
of promoted ordinate factors. Indeed the allocation for a gain
$\delta$ uses the smallest $u$ with $F(u)\ge\delta$, and needs
$t+4(x+u)\le C$. Hence the triangular order is
$\lambda=b+\min(\delta_0,F(h))$.

Let $M$ count all quadruples $(i,j,a,r)$ with $w'\le W$, $r\le c$,
and $M_3$ count those with $i=0$. For each fixed $\lambda,j,a,r$
assign an index to each preimage.

* If $\delta_0\le F(h)$, assign $i'=i$. At fixed positive tuple
  the ungraded promotion is nondecreasing in $b$, so the order
  increases strictly on this class. Also $5x\le C-\lambda$
  since $F(h)\le4h$.
* Otherwise assign $i'=i+h+1$. Now $b=\lambda-F(h)$ and
  $5(x+h)=C-\lambda+h+F(h)-\epsilon$ for some
  $0\le\epsilon\le3$. Thus $5(x+h+1)>C-\lambda$, separating
  the classes. At fixed $h$ this interval determines at most one
  integer $x+h$. Increasing $h$ increases $h+F(h)$ by at least
  four per step while $\epsilon$ can change by at most three.
  Therefore $x+h$ increases strictly across feasible $h$.

The second class has $h\le z$ by triangular feasibility of the
promotion $F(h)$, including $h=0$. Thus in both classes
$0\le i'\le W-2j-3a-4r+1$. The extra index per triple proves
that each $\lambda$ has at most $J=M+M_3$ preimages.

Write $R(y)=\sum(y-\lambda)_+$ on this support. It bounds the
local rank at integer orders and is linear between integers.
The slope jumps by at most $J$ at each integer. With
$\ell=(R(m+1)-R(m-1))/2$ this gives
$$
           R(m+u)\le R(m)+\ell u+\tfrac J2(u^2+1/4).            \tag{3}
$$
Indeed for integer displacement of absolute value $l$ sum at most
$J(1/2+3/2+\cdots+l-1/2)=Jl^2/2$ above the central slope.
Linear interpolation of a square costs at most $1/4$.

## Choosing one order at each site

For a nonempty weighted sublist take the minimum-norm point $p$ of
the convex hull of its hit indicators. Put $s=A/n$,
$V=\sum(p_a-s)^2/n$, $V_0=Q-(A_1/n)^2>0$. By (1), $V\ge V_0$.
Projection onto the hull gives $\sum_{I_f}(p_a-s)\ge nV$ for
every word by differentiating squared norm on the segment to its
indicator. Use
$$
 m_a=\lfloor m+L\sqrt{V_0/V}(p_a-s)\rfloor,\qquad
 B=(m-1)A_0+\lfloor nLV_0\rfloor .
$$
These orders are nonnegative since $m>LA_1/n$. The contact sum
on each selected word is at least $(m-1)A+nL\sqrt{V_0V}\ge B$.
By monotonicity drop the floors in (3). The displacements sum to
zero and their squares sum to $nL^2V_0$. Thus
$$
 \sum_a R(m_a)\le nR(m)+J(n/8+nL^2V_0/2).
$$
The exact pairs $(J,B)$ are $(15685713240176,4744956033385)$ and
$(4007680095566796,18981249422113)$ for Small and Large.
For the uniform supports use $m_a=m$, $B=mA_0$ and no rank penalty.

## Quotient comparison on the selected sublist

Use $\eta=A_1-D+4$ for the weighted comparison. On regular
solutions, differentiating the forward substitution in the last
free variable gives $T G_{Y_4}$, so
$\sum_{I_f}g_a\le\Delta-D+4+A\le\Delta+\eta$.
For the uniform complement use $\eta=A_1-D+4-U$ by failure of (2).

Here is the [graded quotient argument](graded-tilt.md#the-quotient-test)
with the same site orders used for every member of the chosen
sublist. Let $\mu$ be the actual $t+4x$ degree of $G$. At step
$j\ge0$ take caps
$$
 (v-jd,W-jw,c-2j,C-j\mu),\quad
 B_j=B-j(\Delta+\eta),\qquad m_{ja}=(m_a-jg_a)_+ .
$$
Use the strict discounted cutoff $B_j$ globally, and all coefficient
powers locally up to order $m_{ja}$. The sum of the local orders
on each chosen hit set is at least $B_j$.

Let $R_j$ be the sum of actual enlarged local ranks. Multiplication
by the forward substitution of $G$ injects the next local image into
the current one at every site, since orders add before truncation
and the caps fit. This includes a zero next space when the remaining
order is at most $g_a$. Requiring each global local image to land
in these subspaces costs at most $R_j-R_{j+1}$ conditions.
At a hit, substitute the Hasse jets of $(f(X)-y_a)/(X-a)$ into
the free variables. The multiple of $G$ vanishes along the word,
so the evaluation has order at least $m_{ja}$. Its degree is below
$B_j$, hence the evaluation is identically zero.

If every resulting equation were a multiple of $G$, its quotient
would have the next caps and cutoff $B_{j+1}+\eta$ by additivity
of the four degrees and $\Delta$. Primitivity makes this division
valid in the polynomial ring. Summing the dimension comparisons
to empty caps cancels the intermediate local ranks. The initial
dimension is at least $BZ-DP+U_w$, where $Z,P,U_w$ count jets
and sum their total degrees and derivative weights. Subtract the
initial rank bound above. The only remaining cost is the sum of
width differences from $B_j$ to $B_j+\eta$ for $j\ge1$.

Each positive difference costs at most $\eta$ and requires
$Dt\le B+W+\eta-1-jdD-j\eta$, since $w'\le W-jw$ and
$\Delta+w\ge dD$. Also $\mu\ge\mu_0=\max(d,5\lfloor w/3\rfloor)$
because $w\le3x+2$ on a highest-weight monomial. Thus count the
nonnegative jet exponents and positive integers $j$ satisfying
$$
\begin{aligned}
 t+dj&\le v,\quad w'+wj\le W,\quad r+2j\le c,\quad
 t+4x+\mu_0j\le C,\\
 \beta t+(\beta d+\alpha)j
 &\le\lfloor \beta(B+W+\eta-1)/D\rfloor .
\end{aligned}
$$
Use $\alpha/\beta\le\eta/D$, specifically $23/30$ for weighted
orders and $3/4$ for uniform orders except $7/10$ at $U=6000000$.
The [integer verifier](../../../scripts/probes/fourth_order_lists/graded_hit_orders.py)
uses the [triangular ranks](triangular-count.md) and
[six-dimensional count](brion-bands.md). Its positive margins
below contradict divisibility, giving a proper auxiliary at some
step. Both comparisons at degrees 20 and 21 follow from degree
19 since increasing $d$ shrinks the loss support.

| $(d,w)$ | Weighted margin rounded down | Uniform margin |
|---|---:|---:|
| $(23,11)$ | 17245653478681365326456132 | 3781422791162370918112814465206310 |
| $(12,13)$ | 11438432801166692366993293 | 228539559575437488067557296620246927 |
| $(19,12)$ | 78867224705598923755849306 | 60416371163253579833281828509921293920 |
| $(18,12)$ | 7434910871006573772461136 | 2653207945789128307338060193880938430 |
| $(17,12)$ | 313445864986661660744819210177 | 7618224348595205064484777940327790733 |
| $(16,12)$ | 21597787970825028285923673567 | 16902277169285729390176381212265427178 |

## Regular charges and retained factors

Use the [three-dimensional differential chart](differential-cuts.md#a-three-dimensional-component).
With $T=w+1$ and $S=\max(d,T)$ the proper intersection costs at most
$$
 \mathcal C(v,W)=4(k+80)^3\frac{T^2}{24}
 \left[T(dW+vw)+(3S-25T/12)wW\right].
$$
This uses the [cylinder calculation](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
with the actual degrees before increasing the auxiliary caps. Here
$n/A<6$, $n/(A-k)<10$, the initial equations are below level
$k-2600$, and every listed charge is below $2^{254}$. In the
two-part version, multiply the proper auxiliaries for the two
sublists. Irreducibility keeps their product coprime to $G$. This
gives one equation on all these words, with additive caps and
additive charge.

| $(d,w)$ | Weighted charge alone | Weighted plus uniform |
|---|---:|---:|
| $(23,11)$ | 4530643622196120528348206153465856 | 457595005841808173363168821500051456 |
| $(12,13)$ | 4099368449929220098147689409499136 | 413090496750664781566000187244589056 |
| $(21,12)$ | 5250047909090898756458525308379136 | 528540346038197207415140099897942016 |
| $(20,12)$ | 4989144678271741175579856272590848 | 502308452319523647971353869408565248 |
| $(19,12)$ | 4728241447452583594701187236802560 | 476076558600850088527567638919188480 |
| $(18,12)$ | 4467338216633426013822518201014272 | 449844664882176529083781408429811712 |
| $(17,12)$ | 16825739943257073731775396660903936 | 436232076120945774938826725436112896 |
| $(16,12)$ | 15782127019980443408260720517750784 | 409217472709814742752404487839371264 |

At $(23,11,2)$ one can instead combine Small with **any earlier
proper auxiliary** of caps $(42410400,23457299)$ on the same
irreducible $G$, provided their target sets together cover the
population being charged. For example the earlier auxiliary may
cover the complement of a population satisfying (1). The earlier
charge is 10874873517866019845966049265035509760. With Small the
caps are $(42428067,23467072)$ and the charge is
**10879404161488215966494397471188975616**. These are bounds on
the union, so a word meeting both criteria needs only one charge.

If the retained squarefree product of positive last-degree factors
at that triple splits, both factors are last-linear. At a regular
solution exactly one vanishes, with nonzero last partial. Use the
[retained split calculation](graph-quarter.md#population) on both
factors directly. Maximizing the sum of the two graph charges over
additive splits of $(23,11)$, with each weight at least four and
at most four times its degree, gives **8554197985433182725425093077175640384**
after rounding up. This alternative needs no distribution hypothesis.
Singular solutions remain a separate charge in every case.

~~~sh
python3 -B scripts/probes/fourth_order_lists/graded_hit_orders.py
~~~

The verifier also tests the injection on 99,250 small monomials.
The argument does not establish (1) for arbitrary centres or a new
unconditional decoding threshold.
