# Hermite interpolation and degree-dependent shifts at rate one sixteenth

For $n=2^{30}$, $k=2^{26}$, every injective grid over a prime field
$p\ge P_{\rm BLS}$, every received word and every positive interleaving
width, at most $\lfloor p/2^{128}\rfloor$ messages have **204,297,460
agreements** or more. This makes **869,444,364 errors** safe and puts
first failure at or above **869,444,365**, gaining 111 errors over
[the dual contact test](dual-sixteenth.md). This is a written proof
with [exact arithmetic checks](../../../scripts/probes/fourth_order_lists/hermite_sixteenth.py).
The exact crossing remains open.

## Primary equations

Use the [scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
over $F$ with $A=204297460$, $D=k-1$ and $\gamma=A-D+4=137188601$.
On jet monomials let $W,v,c,X$ cap derivative weight, total degree,
degree in $Y_4$ and degree in all positive slots together. Use
local order $m$ and the following supports.

| Stage | $m$ | $W$ | $v$ | $c$ | $X$ |
|---|---:|---:|---:|---:|---:|
| Primary | 1950 | 2800 | 5906 | 400 | unrestricted |
| Early | 1100 | 1590 | 3355 | 235 | unrestricted |
| Middle | 16207 | 23161 | 49749 | 3202 | unrestricted |
| Late | 6000000 | 8773200 | 18270000 | 1286748 | 7459932 |

Primary is a down-set. Its jet count $Z$, total degree sum $P$,
weight sum $U$ and enlarged local rank $R$ are
$$
 (491683472928528,\ 1733460091147283007,\
 1083579755226022279,\ 73187978889977430).
$$
Take $\ell=18$, $C=DP-U+nR$ and
$$
 L_0=1+\left\lfloor C/(Z-1)\right\rfloor=396424812648,\qquad
 L=mA-\tfrac56(\ell-1)\gamma.
$$
The old test gives $mA-L_0-17\gamma=-376971865$, whereas
$6(L-L_0)=70375027>0$. By the
[Hermite complementary-minor bound](hermite-trajectory-rank.md#recovering-small-polynomial-coefficients)
there are at least $Z-\lfloor C/L_0\rfloor\ge2$ equations independent
over the rational function field, with discounted degree strictly
below $L_0$, free-chart contact at least $m$ at every site and order
at least 18 on every listed jet. The same bound at $L$ gives
14547195898 equations, but use only the smaller cutoff for the proof.

The [primitive factor argument](hermite-trajectory-rank.md#primitive-factors-and-the-cost-of-division)
gives caps $(328,155,22)$ on the total degree, weight and last degree
of the squarefree product of common last-slot factors with minimum
exponent at least 18. Outside this product, removing the actual common
powers preserves the required order on the listed jets. On a solved
regular factor $H$ with hit contact sum at most $\Delta_*(H)+4$,
the original equations with content would give a coprime cofactor of
order at least $1+\lfloor(mA-L_0-4v)/\gamma\rfloor=15$.
The population calculation below uses no such contact restriction
or cofactor order on the solved factors.

## Deletion

Follow the [previous schedule](dual-sixteenth.md#schedule) on the
remaining squarefree product. A triple $(d,w,q)$ records total jet
degree, weight and last degree. Apply the earliest comparison whose
boundary triple is at most the current triple coordinatewise.
Delete a factor missed by the resulting equation and restart.
The complete quotient losses decrease weakly on passing to a larger
triple, since the reductions increase and the upper widths decrease.

* Early tests $(169,4,1)$ and $(11,44,1)$ leave caps $(168,43)$.
  The smaller surplus is $99714571730619786972$.
* Use the same 145 [Middle boundaries](finite-sixteenth.md#interpolation-and-deletion).
  The weakest is $(112,16,2)$ with surplus $1764402734147966550271808244$.
  The 9798 remaining triples have caps $(139,35,7)$.
* Double all five Late parameters from the dual test, retaining its
  [28 boundaries](../../../scripts/probes/fourth_order_lists/dual_sixteenth.py)
  and positive-degree drop $\lceil w/4\rceil$. Apply the
  [integrated comparison](retained-sixteenth.md#deletion-and-accounting).
  The weakest margin at $(48,29,4)$ divided by $mZ$ exceeds 33.
  The verifier recomputes this loss using the quotient step as a
  lattice coordinate. There are 9516 surviving triples including
  the empty product.

All three stages can refund the negative signed widths beyond
$(mA+W)/D$. This threshold exceeds $W$, so every positive tuple fits
at each refunded total degree. The refund uses only the lower bound
$Dt-mA-W$ at degree $t$.

## Choosing the shift after factoring

As in [the previous population calculation](dual-sixteenth.md#population),
only four irreducible terminal triples require new cuts.
Take $q=4$, $w=28$ with $d_0=53$ or $w=27$ with $d_0=59$,
and $d=d_0,d_0+1$. Let $\mu$ be the actual degree of the factor
in all positive slots together. Then $8=\lceil(w-4)/3\rceil\le\mu\le w$
because a monomial of weight $w$ has at most four last factors.
The whole regular population on this factor shares $\mu$ and
the excess $e=\Delta_*(H)+w-dD\ge0$. Thus one support chosen by
these parameters suffices.

For $e\ge E=(d_0+2-d)D$ use the complete Late comparison on
$(d,w,4)$ with excess lower bound $E$ and positive drop eight.
Its normalized floors are 3324 at weight 28 and 4736 at weight 27.
For $0\le e\le E$ use the following rows.

| $w$ | $\mu$ | $s$ | $J_0$ | $W_0$ | $c_0$ | $X_0$ | $h$ | $\alpha_0$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 27 | 8–27 | 1 | 60000 | 29740000 | 4346000 | 25400000 | 20 | 178500 |
| 28 | 8–18 | 1 | 60000 | 28820000 | 4250000 | 25200000 | 18 | 174465 |
| 28 | 19 | 1 | 20000 | 28785000 | 4252000 | 25200000 | 18 | 196982 |
| 28 | 20 | 12 | 7000 | 28770000 | 4253000 | 25065000 | 18 | 204556 |
| 28 | 21 | 36 | 7000 | 28770000 | 4253000 | 24955000 | 18 | 204538 |
| 28 | 22 | 1 | 20000 | 28785000 | 4252000 | 24800000 | 18 | 196982 |
| 28 | 23–28 | 1 | 60000 | 28820000 | 4250000 | 24500000 | 18 | 174465 |

Set $(J,W,c,X)=s(J_0,W_0,c_0,X_0)$, $v=62000000s$ and
$\alpha=s\alpha_0-38\mathbf1_{(w,\mu)=(28,21)}$.
Put $b=19957000s+h\alpha$. For example, the tight row has
$J=252000$, $\alpha=7363330$ and $b=850991940$.

Use the [dual comparison](dual-sixteenth.md#the-dual-comparison)
with one shift. With forward contact $g_a$, the step orders and
strict cutoffs are
$$
 m_{ja}=(b-(\alpha+j)g_a)_+,\qquad
 L_j=bA-(\alpha+j)(dD-w+\gamma+e).
$$
The separant bounds the sum of contacts on any $A$ hits of a regular
word by $dD-w+\gamma+e$. Hence their orders sum to at least $L_j$.
Multiplication by $H$ gives the local injection since
$m_{j+1,a}=(m_{ja}-g_a)_+$, and the global loss uses
$L_j-\Delta_*(H)=L_{j+1}+\gamma$.

At step $j$ subtract $j(w,d,4,\mu)$ from $(W,v,c,X)$.
Write $S_0^-,S_J^+$ for the
[global lower and upper bounds](dual-sixteenth.md#global-dimensions-and-losses),
$\mathcal L$ for the integrated loss and $R_j$ for the exact
enlarged rank at these caps. The strict comparison is
$$
 S_0^-(L_0(e))-S_J^+(L_J(e))-\mathcal L(e)>
 n\max_g\{R_0(b-\alpha g)-R_J(b-(\alpha+J)g)\}.
$$
Here $L_0(e)$ is the starting auxiliary cutoff. For each row the
verifier checks the following hypotheses of the comparison.

* At both endpoints in $j$ and $e$, $DW_j\le L_j$ and
  $L_j+W_j+\gamma\le Dv_j$. These bounds extend by separate
  affinity. The dimension formulas use reference cap $v$ at both
  steps, while the contributing widths fit the actual caps.
  At the two step endpoints $W_j\ge4(c_j+1)$,
  $0<W_j-X_j<3(c_j+1)$ and $2X_j\ge W_j$. These linear conditions
  ensure the same omitted-corner formulas apply throughout the loss.
* With $Z_j^+$ the positive tuple count, the quadratic coefficient
  on the left is
  $(\alpha^2Z_0^+-(\alpha+J)^2Z_J^+)/(2D)<0$.
  The right side is independent of $e$, so it suffices to test
  zero and $E$.
* By primitivity $0\le g\le d+w$. Use the
  [exact rank subtraction](dual-sixteenth.md#exact-contact-costs)
  through the larger of the two degree bounds on $g$.
  At both steps the physical total cap is at least $W_j+b$, and
  $5(2X_j-W_j)\ge4m_{ja}$. The enlarged ranks are therefore
  independent of the excess total cap and the omitted promotions
  have the stated corner count. In particular the subtracted
  terminal rank uses equality. At both ends of each $\mu$ interval
  for $d=d_0$ the verifier independently computes both ranks at
  the maximizing contact by direct triangular enumeration.

These 82 tests give the following lower bounds on the margins
divided by $20000000sZ$ with $Z$ the initial shifted jet count.

| $(d,w,4)$ | Lower bound | Minimizing $(\mu,g,e)$ |
|---|---:|---|
| (53,28,4) | 0.01588 | (21,18,0) |
| (54,28,4) | 219 | (21,18,0) |
| (59,27,4) | 1361 | (27,20,0) |
| (60,27,4) | 3280 | (27,20,0) |

At $A-1$ the first row with $\mu=21$ gives a negative margin.
This is a limitation of the selected comparison.

## Population

Use the [three-dimensional charges](sixteenth-cuts.md#the-charts-and-their-costs)
with the new parameters. For a terminal triple $(d,w,q)$ take
residual primary caps $(5906-18d,2800-18w)$, hence compressed pair
$(656-2d,311-2w)$. The [primary cylinder](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
checks 253812 cofactor inequalities at both total-degree endpoints
0 and 139 and every residual weight subtraction through 35.
Include the singular charge on $(328,155)$ for the whole original
product. The Early, Middle and Late deletion charges have aggregate
pairs
$$
 (328-d,155-w),\qquad (168-d,43-w),\qquad(139-d,35-w),
$$
since the terminal product divides the product entering each stage.
Allow zero cost for remaining weight below four in such a difference,
and enlarge the degree cap to at least one above weight otherwise.

The [partition recursion](finite-sixteenth.md#charging-the-trajectories)
still applies on the original terminal set. Among the 22 additional
triples use proper partitions for reducible products and the same
[eighteen retained graphs](dual-sixteenth.md#population) when
irreducible and outside the four shifted triples. These graph
bounds depend on $k$ and the terminal degrees. Their hypotheses
$8(A-k)\ge n$, $700(d-1)\ge4096$ on the eighteen graphs and
$4096\cdot10^{44}<2^{250}<p$ still hold.

For the four remaining irreducible cases each comparison gives a
proper cut on the regular open set. The raw degree can reach
$2232000000>k$. Use the [ordinary ladder](graph-sixteenth.md#charging-the-final-intersection)
of direction $(d-1,w-3)$ on that open set. On either excess branch
the auxiliary fits level
$$
 b_*=\max\left(\left\lceil v/(d-1)\right\rceil,
               \left\lceil W/(w-3)\right\rceil\right)
 \le\left\lceil2232000000/(d-1)\right\rceil
 \le42923077<k-2600.
$$
Here $v,W$ are the caps of the chosen auxiliary, and the verifier
checks the first inequality row by row. The equation of the factor
fits level two. The [differential cuts](differential-cuts.md#the-count)
therefore charge at most $b_*T_{\rm ladder}(d,w,4)(k+80)^3$,
including generic lengths. Indeed $6A\ge n$, $8(A-k)\ge n$ and
the cycle charge is below $p$. Use the uniform upper level above
and the empty terminal pair for preceding charges since this cut
removes the final factor. The largest total ceiling on these four
branches is $132704645735414515241567641832132100424$.

The maximum over all branches is at $(60,27,3)$ with ceiling
$152564672330949548806319671704189486956$, leaving
$1530515291009107622502482822712037529$ below the minimum budget.
Run the full check with assertions enabled from the repository root.

    python3 -B scripts/probes/fourth_order_lists/hermite_sixteenth.py
