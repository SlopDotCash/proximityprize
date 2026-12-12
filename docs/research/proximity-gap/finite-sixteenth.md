# A finite Taylor graph at rate one sixteenth

Take $n=2^{30}$, $k=2^{26}$ and any injective grid over a prime
field of size $p\ge P_{\rm BLS}$. At every positive interleaving
width and for every received word, **204,311,002 agreements** suffice
for list size at most $\lfloor p/2^{128}\rfloor$. The first failure
is therefore at least **869,430,823**, a gain of 36,881 over
[the differential cut bound](sixteenth-cuts.md). This is a
computer-assisted written proof. The exact first failure remains open.

The largest charge now occurs on a cubic of total jet degree 60 and
weight 27. The [separant ladder](separant-ladder.md) gives degree
$8{,}838{,}594$, which costs more than the entire list budget after
multiplication by $(k+260)^4$. On the
[finite Taylor graph](finite-taylor-graph.md) the common base locus
contributes a subtraction with coefficient $8{,}148{,}960/6$. This
leaves room for the other charges and permits primary multiplicity 15.

## Interpolation and deletion

Follow the [three deletion stages](sixteenth-cuts.md#the-interpolation-tests)
with $A=204311002$, $D=k-1$ and $\gamma=A-D+4$. Keep the primary,
early and middle supports. In the order multiplicity, derivative
weight, total jet degree and degree in $Y_4$, the four supports are

| Stage | $(m,W,v,c)$ | Local rank |
|---|---|---:|
| Primary | $(1962,2813,5943,414)$ | 75963640644040231 |
| Early | $(1100,1590,3355,235)$ | 2448144235475058 |
| Middle | $(10805,15441,33166,2135)$ | 2051934153526218794439 |
| Late | $(240000,351120,730658,51480)$ | 269950910154143303334924854928 |

For $\ell=15$ the [primary cutoff](primary-cylinder.md#the-two-supports)
is $398861940503$, leaving $mA-398861940503-14\gamma=75415419$.
The squarefree product of all common last-slot factors of minimum
multiplicity at least 15 has caps $(396,187,27)$. Here and below a
triple records total jet degree, weight and last degree.

At each step use the earliest applicable test below. A positive
margin supplies an auxiliary that misses a factor of the current
product. Delete that factor and restart. The ordinary loss decreases
weakly when any coordinate of the triple increases. In particular
the quotient caps shrink and the positive-part width difference
with fixed gap $\gamma$ cannot increase.

1. Test $(169,4,1)$ and $(11,44,1)$ on the early support. This
   leaves caps $(168,43)$ on the first two coordinates since
   weight is at most four times total jet degree.
2. In the [verifier](../../../scripts/probes/fourth_order_lists/finite_sixteenth.py)
   row $q$ of `CAPS` starts at weight $4q$. Test one degree beyond
   each entry, the first weight beyond each row and $(8,32,8)$.
   These 145 middle tests leave caps $(139,35,7)$. Both this stage
   and the preceding one refund negative widths starting at the
   first layer above $(mA+W)/D$.
3. Test each of the 25 triples in `CUTS` and exclude all triples
   at least as large in each coordinate. Use the
   [triangular rank](triangular-count.md) with at most 300960
   positive-order factors, counted with multiplicity. The
   [clipped quotient](clipped-rank.md#quotients) retains this cap
   unchanged since the removed product has nonnegative positive-order
   degree. The signed initial widths suffice since $Dv\le m(A-1)$.

The weakest late margin is $1679691653575758396158652195532$
at $(52,28,4)$. At $A-1$ it becomes
$-1839284692054880414191919080050$. This checks the boundary of
this particular auxiliary test.

## Charging the trajectories

Use [the same accounting](sixteenth-cuts.md#the-charts-and-their-costs)
through the deleted factors. In that notation, let $(d,w,q)$ be the
terminal triple, including $(0,0,0)$ for the empty product. The
residual primary caps are $(5943-15d,2813-15w)$ and their compressed
pair is $(V,T)=(792-2d,375-2w)$. Charge
$$
 V_4(5943,2813)K_2+J(V,T)+P(V,T)C
    +J(396,187)+P(396,187)C .
$$
The last two terms cover singular points of the entire initial
product, including intersections with deleted factors. For the
three deletion charges use aggregate pairs
$$
 (396-d,187-w),\qquad (168-d,43-w),\qquad (139-d,35-w).
$$
These follow by subtracting the terminal pair from the caps at
entry to each stage. The starting equations have levels at most
$730658<k-2600$, and $6A\ge n$ and $10(A-k)\ge n$ hold as required
for [differential cuts](differential-cuts.md).

For a retained factor of actual triple $(i,j,a)$ keep the previous
four-dimensional charge if $a=1$. Otherwise put $b=\max(i,j)$.
Let $T_a$ denote the ladder degree at $(b,j,a)$ and $J_*$ the
fivefold mixed degree in the [finite graph bound](finite-taylor-graph.md)
at $(b,j)$. Charge the smaller of
$$
 (k+260)^4\min(5i^5,T_a),\qquad
 (k+1300)^4 T_a-(k+600)^4 J_*/6 .
$$
For $a=6,7$ the [fixed offset](separant-ladder.md#arbitrary-base-varieties)
eliminates ladder terms of index above four. It increases only the
ambient coefficient spaces by bounded levels and leaves the jet
subtraction unchanged.

Indeed $8(A-k)\ge n$. Retain the Taylor functions through $c_{k+604}$
and powers of $Y_0$ through $8^4=4096$. The extra derivative order
after the first cut is at most
$(8^3-1)+(8^2-1)+(8-1)=581$. With $L=k+1300$ and $h=k+600$
the cleared Taylor sections fit level $L$, and
$(L-h)(b-1)\ge700\cdot7\ge4096$ since $b\ge j\ge8$.
The verifier checks every finite graph degree bound is positive
and below $10^{44}$, with $4096\cdot10^{44}<2^{250}<p$.

Maximize the sum of retained charges over all partitions of
$(d,w,q)$ into triples with $1\le a$ and $4a\le j\le4i$.
For a partition with at least two factors some factor has
$a\le q/2$, so the recursion may choose that factor first.
The verifier checks 238,396 cofactor inequalities and 9,494
terminal triples. The maximum at $(60,27,3)$ rounds up to
**153783351953064403262407919138683672215**, leaving slack
311835668894253166414235388217852270.

Run `python3 -B scripts/probes/fourth_order_lists/finite_sixteenth.py`
from the repository root with assertions enabled. It recomputes
all four ranks, 172 auxiliary tests, the adjacent test and the
list charge. The geometry and numerical verification remain outside Lean.
