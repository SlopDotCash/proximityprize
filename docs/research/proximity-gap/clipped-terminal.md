# Clipped supports with a separate charge for the last deletion

At length $n=2^{30}$, fix any injective grid over a prime field of
order $p\ge P_{\rm BLS}$ as in [compressed contact](compressed-contact.md).
For every centre and positive interleaving width, at most
$\lfloor p/2^{128}\rfloor$ words of dimension $k$ have at least $A$
agreements at the following parameters.

| Rate | Agreements $A$ | Safe errors | First failure at least | Gain over [terminal caps](terminal-caps.md) |
|---|---:|---:|---:|---:|
| $1/2$ | 723,904,425 | 349,837,399 | **349,837,400** | 156,437 |
| $1/4$ | 475,526,461 | 598,215,363 | **598,215,364** | 23,850 |

These are computer-assisted written bounds. The exact first failures
remain open. The proof uses [clipped rank and quotient counts](clipped-rank.md)
in the [terminal product argument](terminal-caps.md). Clipping reduces
the cost of local interpolation. We also separate the final linear
deletion at quarter rate, allowing a larger support for that step.

## Inputs and interpolation

Write $D=k-1$. In each row impose the usual caps $(m,W,v,c)$ and the
additional inequality $\alpha t+\beta x\le C$ on total degree $t$ and
number $x$ of positive-order factors. The pair $(\alpha,\beta)$ is
$(3,2)$ at half rate and $(1,4)$ at quarter rate. Use the actual graded degree of the product in the quotient chain.
For the upper bound on loss at step $i$, it suffices to reduce the
right side by $i\alpha d$ for a current product of total degree $d$.

| Rate | Support | $(m,W,v,c)$ | $C$ |
|---|---|---|---:|
| $1/2$ | Primary | $(2330,1714,3100,428)$ | 10985 |
| $1/2$ | Linear | $(32000,23168,43136,4272)$ | 151072 |
| $1/2$ | Isolated | $(120000,86880,161760,16020)$ | 566520 |
| $1/2$ | Higher | $(4000,2896,5392,378)$ | 18884 |
| $1/4$ | Primary | $(2330,2302,4093,575)$ | 11152 |
| $1/4$ | Linear | $(130000,126100,230230,21970)$ | 629200 |
| $1/4$ | Compact | $(32000,31040,56672,5408)$ | 154880 |
| $1/4$ | Higher | $(34000,32606,60214,4165)$ | 164612 |
| $1/4$ | Light | $(1000,970,1768,141)$ | 4857 |

For the primary support use $L=mA-(\ell-1)(A-D)$. With jet count $Z$,
total-degree moment $P$ and local rank $R$, the interpolation margin
is $L(Z-1)-DP-nR$. Both $L-Dv$ and this margin must be positive.

| Rate | $(\ell,b)$ | $L$ | $L-Dv$ | Margin |
|---|---|---:|---:|---:|
| $1/2$ | $(39,47)$ | 1679590036718 | 15290212618 | 10785113083112235074802 |
| $1/4$ | $(44,46)$ | 1099071740872 | 365423557 | 3929526484041835511285 |

For each auxiliary, the verifier recomputes $mAZ-DP+U-nR$ with weight
moment $U$ and subtracts each clipped quotient loss. We retain the
[contact alternatives and boundary cells](terminal-caps.md#covering-the-other-degrees).
Increasing $d$ can only tighten the additional cap at every quotient
step. The monotone extensions of those tests therefore remain valid.

## When to use the larger support

At half rate use the isolated row at $(d,w,q)=(11,7,1)$, the linear
row on the remaining $q=1$ cases, and the higher row at $q\ge2$.
Here $w$ is derivative weight and $q$ is last degree. At quarter rate
retain the higher row for $q\ge2,w<12$ and the light row for
$q\ge2,w\ge12$. For $q=1$ split the choices as follows.

* If $d\le28$ and $w\le10$, use the linear row with the nine
  original tests, including the first derivative alternative at
  $(3,10,1)$.
* Otherwise use the compact row. The two ordinary tests $(29,4,1)$
  and $(4,11,1)$ suffice. Indeed $w\ge4$, and $w\ge11$ implies
  $d\ge4$ by $w\le3d+1$.

All remaining factors involve the last jet. Consequently a product
with $q=1$ has only one factor. Deleting it leaves the empty product.
Thus the large linear row at quarter rate can contribute **at most
once**, and only to the empty case. The higher row dominates the
compact and light rows in both $v$ and $W$. With
$B=kn/A$ and the [deletion multiplier](terminal-caps.md#paying-for-each-possible-final-product)
$J$, the quarter-rate empty case costs at most the old outside and
exception allowances plus

$$
B^3\bigl(J(93,52;60214,32606)+J(28,10;230230,126100)\bigr).
$$

The first summand spends the entire primary degree budgets on ordinary
deletions, even if a large linear deletion follows. We round up the
two contributions separately. For nonempty products with $w\ge8$,
each earlier product had weight at least twelve and last degree at
least two, so the light row still suffices. The other nonempty cases
use the higher row. At half rate the corresponding extra charge in the
empty case is $B^3J(11,7;161760,86880)$.

## Replay and checks

From the repository root, run the two commands with assertions enabled.

```sh
python3 -B scripts/probes/fourth_order_lists/clipped_rank.py
python3 -B scripts/probes/fourth_order_lists/clipped_terminal.py
```

The [rank checks](../../../scripts/probes/fourth_order_lists/clipped_rank.py)
compare small supports with explicit Taylor matrices and enumerate
quotient charges. The [production verifier](../../../scripts/probes/fourth_order_lists/clipped_terminal.py)
emits one JSON record per rate with every rank, moment, cut, loss and
margin. It reuses [terminal caps](../../../scripts/probes/fourth_order_lists/terminal_caps.py)
for the contact parameters, factor splits and rational charge calculations.

| Rate | Cuts | Terminal cells | Maximizer $(d,w,q)$ | Empty ceiling | Maximum ceiling |
|---|---:|---:|---|---:|---:|
| $1/2$ | 9 | 70 | $(10,7,1)$ | 92849179276906777628581038436991635696 | 142646392774446340601052274468349220893 |
| $1/4$ | 22 | 115 | $(19,7,1)$ | 112068861936113445682292823747838881415 | 152835787743331639543199233601077711228 |

Both maxima are below the smallest budget,
$154095187621958656428822154526901524485$. At $A-1$ the half-rate
isolated test has margin $-1190299614918169697681592524$. The
quarter-rate higher test at $(12,8,2)$ with first threshold $100000$
has margin $-2321417032743724218714515$. These failures only show that
these particular certificates stop here.

[ClippedTerminal.lean](../../../ArkLib/Research/ProximityGap/Frontier/ClippedTerminal.lean)
checks both primary margins, all 31 auxiliary tests, the compact
case split, both empty charges and 185 surviving cells. The support
moments, ranks and quotient losses enter as supplied integers. Counting
those inputs and interpreting the resulting inequalities as a bound on
list size still use the written proofs.
