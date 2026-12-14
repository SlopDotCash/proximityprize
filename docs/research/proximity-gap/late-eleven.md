# Keeping the height information at weight eleven

In the [half-rate setting](outer-722350.md), let $H$ be a primitive
irreducible fourth-order equation of derivative weight eleven, last
degree $q=1$ or 2 and actual degree $d=27$ or 28. For degree bound
$D=2^{29}-1$ and length $n=2^{30}$, the following population bounds
hold at every positive width after packing. Regularity requires a
nonzero evaluated last partial.

| $d$ | Marked agreements $A$ | Upper bound on regular population |
|---:|---:|---:|
|27|722346876|43297655869568184513286316379495464960|
|28|722350000|58291022578424257196234280294023168000|

A population exceeding a row's bound would force two different
kinds of information. The interpolation space restricts how high
the coefficients of $H$ can be at each grade. The coefficient
chosen for the local contact argument need not attain the actual
degree. Its missing degree costs height. Carrying the grade
restriction into the height calculation resolves two exceptions
at degree 27. At degree 28 even the large contact patterns pass
once we pay for the actual degree in the shifted interpolation count.

## Three tests

Suppose the row's population bound fails. Put $\gamma=A-D+4$,
$\mu=\max_H(3t+2x)$ in total degree $t$ and positive length $x$,
and write the discounted degree as $\Delta=dD-11+e$, $e\ge0$.
Use the [separate cofactor comparisons](focused-grades.md#six-degrees-and-four-grades).
Every cofactor section has regular charge at most the stated row
bound by $\lceil Q_3\phi(d,11;v,W)\rceil$. A witness outside each
such section forces the corresponding comparison for $H$.

For grade lower bound $g$ and slope $a/b$ with $aD\le b(\gamma+e)$
use at each shift $l$ the caps
$$
 t+dl\le v,\quad p+11l\le W,\quad s+l\le c,\quad
 3t+2x+gl\le h,\qquad
 bt+(bd+a)l\le\lfloor b(mA+W+\gamma)/D\rfloor
$$
where $p$ denotes derivative weight and $s$ the last exponent.
Indeed at positive deficit $j$ and $l=\lceil j/\gamma\rceil$
divide each polynomial generator by $H^l$. By primitivity the
quotient is polynomial and each jet monomial in it satisfies
$Dt+j+l(dD+e)\le mA+W$. Since $j+\gamma>l\gamma$, the last
bound follows. Taking the $F(X)$-span preserves this restriction on
jet support, which suffices to bound dimension even though the
coefficient degrees can change. With surplus $S$
and shifted mass $M$, the margin is $\lceil S/M\rceil-\gamma$.

| $d$ | $g$ | $a/b$ | $(m,W,v,c,h)$ | Margin |
|---:|---:|---:|---|---:|
| 27 | 97 | $1/3$ | $(20000000,14825864,26905030,2775888,93866784)$ | 91 |
| 27 | 96 | $6/7$ | $(20000000,14821504,26909072,2774990,93902034)$ | 18363 |
| 28 | 93 | $1/3$ | $(26000000,19214000,34983000,3595800,122605600)$ | 26630 |

The first and last slopes apply unconditionally since $3\gamma>D$.
The middle applies for $15e\ge8D$ since $1/3+8/15>6/7$.
Thus $\mu\le96$ at degree 27, with **$15e<8D$ if $\mu=96$**.
At degree 28 we have $\mu\le92$.

## Retained patterns

Choose a shortest positive monomial of weight eleven with nonzero
coefficient $B(X,Y_0)$. For its length $r$ and the
[retained partition](higher-7224.md#paying-for-actual-and-retained-degree-separately)
$\pi$ we have
$$
 3\le r\le11,\qquad d_0=r+\sum\pi\le r+\deg_{Y_0}B\le d,\qquad
 3(r+\deg_{Y_0}B)+2r\le\mu.
$$
Retained degrees at most 21 use [the 722-million argument](higher-weights.md)
on a subset of the hits. Use the actual degree for the graph charge.
For larger retained degrees enumerate every $r,\pi$ satisfying these
bounds with no multiplicity occurring just once. To restore a full
pattern, adjoin any subset of distinct positive multiplicities absent
from $\pi$, subject to the same bounds on its degree and grade.

| $d$ | Retained patterns | Moment cases | Signed cases | Full signed patterns |
|---:|---:|---:|---:|---:|
| 27 | 2205 | 2155 | 50 | 55 |
| 28 | 2203 | 2185 | 18 | 19 |

The [certificate data](../../../scripts/probes/fourth_order_lists/late_eleven.json)
give the full signed rows and additional moment prices. The verifier
checks equality of the restored set with the supplied rows. Only
one pattern has to be paid for on a fixed equation.

## Two ranges of deficit

Use the [moment and interval calculation](higher-7224.md#paying-for-actual-and-retained-degree-separately)
with weight-eleven bands, $A$ as in the opening table, and
$(m,W,v,c,h)=(320000,235968,429120,43904,1510720)$.
The shifts are $(d,11,1,3d)$ in degree, weight, last exponent and grade.
This uses the actual degree even when the coefficient has lost
several degrees. The summed shifted masses are
$5725269486250647643312153477$ and $5644188963585489400114765272$
in increasing degree order. The corresponding surpluses are
$1035986576610497319034060439727158892$ and
$1037730983552911646371057620097078892$.

| $d$ | Deficit threshold $U$ | $V_0$ | Uniform floor | Shifted floor | Least moment margin |
|---:|---:|---:|---:|---:|---:|
|27|4550000|$51/500000$|244|318|275996|
|28|2000000|$1/20000$|3833|5082|2165360|

Every moment pattern satisfies $B_\pi-2-QnV_0>U$, with $Q$
already divided by $10^9$. The two units correct the weight-nine
bound to weight eleven. Thus the low-deficit range forces variance
above $V_0$, so the shifted orders from the minimum-norm marking
frequencies work there. Uniform orders work in the other range.
One proper section per range suffices.

## Signed patterns and a direct height bound

For each full signed pattern $\pi'$ test both last degrees and
every grade from $\max(3d,3(r+\sum\pi')+2r)$ through the row cap.
The ordinary rows use the [signed quotient](signed-7225.md#signed-rows-and-population)
with shifts $(d,11,q,\mu)$, omitting the grade shift on ungraded
supports. Check both mean alternatives when present.

Two entries at degree 27 require a separate argument. They have
$r=9$ and $\pi'=1^{17}$ or $1^{15}2$, with exponents denoting
repetitions. In both, $\deg_{Y_0} B=17$ forces grade at least
$3(9+17)+18=96$, hence $e<8D/15$.

Write $h_a$ for content order of $B$ at site $a$, $E_1$ for the
height of its multiplicity-one group above $D$ times its ordinate
degree, and $I_a$ for the indicator of that group's full fibre at
the received symbol. The [groupwise charges](signed-7225.md#groupwise-charges)
give
$$
 \sum_a I_a\le n-A+D+E_1,\qquad \sum_a h_a+E_1\le D+e .
$$
For the first, discard any trajectory equal to the group mean
and use its cleared difference with that mean on its $A$ hits.
At a full fibre the leading coefficient is a unit and the mean
specializes to the marked value. For the second, the content
and group excesses share the height left after paying for 26
letters in the chosen term.

After content removal, the marked root has multiplicity at most
$16+I_a$. The length-nine loss table $(9,5,3,2,2,1,1,1,1)$,
extended by zero, satisfies $9-L_9(h)\le4h$. The translated
coefficient at content order $h_a$ therefore gives
$$
 g_a\le16+I_a+5h_a,\qquad
 \sum_a g_a\le16n+(n-A+D)+5(D+e).
$$
For the ungraded support $(50000,42013,67994,8482)$ let $F_0$
denote zero-excess signed surplus before the contact debit, $Y$
the multiplier count and $z$ its last rank increment.
Sufficiency requires $F_0+eY>z\sum_a g_a$. Since $5z\ge Y$,
substitute $e=8D/15$ into the lower bound for the difference.
After division by $Y$ the expression is
$$
 \frac{15F_0+8DY-z(240n+15(n-A+D)+115D)}{15Y}.
$$
Its floors are 34189135 and 34340813 for the two last degrees.
Including these entries the signed comparisons number 520 at
degree 27 and 152 at degree 28, with least margins 166503 and
3754717.

In either degree at most four proper sections are needed. With
$Q_3=8(2^{29}+80)^3/3$, the [regular charge](primary-w-half.md#regular-proper-sections)
$\lceil Q_3\phi(d,11;4\cdot429120,4\cdot235968)\rceil+2d$
includes coefficient roots and group means. It is respectively
$2757673701524337802215264121855672374$ and
$2862834873203464248247420107085578296$. Both are below the
opening bounds, contradicting the assumed population.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/late_eleven.py)
from the repository root. The option `--part` selects `primary`,
`signed` or `moments` within the full replay.

    python3 -B scripts/probes/fourth_order_lists/late_eleven.py --full
