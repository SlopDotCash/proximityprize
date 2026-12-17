# Bounding earlier deletions from the surviving product

Let $n=2^{30}$, let $p\ge P_{\rm BLS}$ be prime as in the
[compressed rank calculation](compressed-contact.md), and take any
injective grid in $\mathbb F_p$. At every positive interleaving width,
at most $\lfloor p/2^{128}\rfloor$ messages of degree below $k$ agree
with a received word on at least $A$ sites at these parameters.

| $k/n$ | Agreements $A$ | Safe errors | First failure at least | Gain over [product caps](product-caps.md) |
|---:|---:|---:|---:|---:|
| $1/2$ | 724,060,862 | 349,680,962 | **349,680,963** | 17,076 |
| $1/4$ | 475,550,311 | 598,191,513 | **598,191,514** | 91,002 |

These are computer-assisted written bounds. The first failure means
the least error count for which some list exceeds the budget. Its
exact value remains open.

The key observation is that an expensive auxiliary equation used on
the last remaining factor can only be charged when the final product
is empty. In particular its cost need never be added to the cost of
a surviving factor. A related restriction on derivative weight makes
a smaller auxiliary suffice for some nonempty final products.

## Choosing supports without looking ahead

Use the scalar packing, primary interpolation and regular exceptional
factors of [coupled incidence](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Write $D=k-1$, $B=kn/A$ and $\gamma=A-D+4$. A remaining squarefree
product $G$ has total jet degree $d$, derivative weight $w$ for
weights $(0,1,2,3,4)$, and last degree $q=\deg_{Y_4}G$. Every factor
involves $Y_4$. In particular
$$
                       4q\le w\le 3d+q\le4d.
$$
The upper bound follows by giving weight at most three to every
variable other than $Y_4$.

Choose one auxiliary support $(m,W,v,c)$ from the following table
using the **current** product. Here $m$ is the local multiplicity
and $(W,v,c)$ bound derivative weight, total degree and last degree.
The half-rate isolated row takes precedence over the linear row.

| Rate | Support | Current product | $(m,W,v,c)$ |
|---|---|---|---|
| $1/2$ | Isolated | $(d,w,q)=(11,7,1)$ | $(120000,85722,159787,15524)$ |
| $1/2$ | Linear | Other $q=1$ | $(18811,13438,25048,2434)$ |
| $1/2$ | Higher | $q\ge2$ | $(2500,1786,3329,232)$ |
| $1/4$ | Linear | $q=1$ | $(38000,36850,67201,6440)$ |
| $1/4$ | Higher | $q\ge2$, $w<12$ | $(26000,25213,45979,3379)$ |
| $1/4$ | Light | $q\ge2$, $w\ge12$ | $(1000,970,1768,141)$ |

As in [the product-dependent argument](product-caps.md), keep this
support for the whole quotient chain. At stage $i$ the three caps
are $(W-iw,v-id,c-iq)$. Thus the exact intermediate ranks still
cancel. With jet count $Z$, moments $P,U$ in total degree and
derivative weight, and unrestricted local rank $R$, the verifier
checks $Dv\le mA$ and the strict inequality
$$
          \Sigma=mAZ-DP+U-nR>\mathcal L.
$$
Here $\mathcal L$ is the [quotient loss](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank)
in (17), with the contact allowance and degree excess specified below.
Only the initial rank needs an external bound. The
[compression and cone count](compressed-contact.md#which-rank-is-exact)
computes it afresh for each support. The unrestricted rank bounds
the rank after imposing the global cutoff on powers of $X$.

On a successful test, the auxiliary equation omits some irreducible
factor $H$ of $G$. Charge the regular words solving just $H$ among
the remaining factors, then delete $H$. A word at an intersection
stays until it solves just one remaining factor. A fresh choice of
support is now possible. This is precisely the
[deletion induction](telescoping-quotient.md#removing-the-factors-one-at-a-time).
All subsequent references to the final product concern the cost of
this sequence, so the construction requires no prediction of its end.

## A first derivative suffices at the quarter-rate boundary

Put $\Delta=\Delta_*(G)$ in the notation of coupled incidence. At an
agreement site $a$ let $g_a$ be the order of the forward substitution.
For a word $f$ solving just one remaining factor regularly, the product
rule gives $S(X,j_4 f)\ne0$ for $S=G_{Y_4}$. The first inequality of
[shared contact (3)](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree)
gives
$$
 \operatorname{ord}_a S(X,j_4 f)
       \ge g_a-\mathbf1_{g_a\ge5}.
$$
Indeed the leading form before order five is independent of the
last free variable. This estimate holds also for $q=1$.

For a chosen set $E$ of $A$ hits, let $s=\sum_{a\in E}g_a$ and let
$h$ count the sites there with $g_a\ge5$. The degree bound on $S$
and the four zeros spent at each of these sites give
$$
                 s\le\Delta-D+4+h,\qquad
                 4h\le\Delta-D+4.
$$
Fix $0<u<\gamma$. Either every retained word satisfies
$s\le\Delta+\gamma-u$, or one witness has $h>A-u$ and forces
$$
                       \Delta\ge D-4+4(A-u).
$$
This lower bound belongs to the fixed product, so it holds for the
whole chain. In the second branch keep the ordinary allowance
$\gamma$. No nonvanishing assumption on a second derivative or
additional exceptional allowance enters this argument.

At $(d,w,q)=(3,10,1)$ take $u=1000000$. In (17) increase $Dd$ by
the certified excess over $Dd-w$ as in
[the degree refinement](shared-contact.md#3-incorporating-the-alternative-in-the-telescoping-test).
Both tests use the same linear support.

| Branch | Allowance | Excess | $\Sigma-\mathcal L$ |
|---|---:|---:|---:|
| All words satisfy the smaller bound | 206114860 | 0 | 71369813908728177668678470339 |
| A witness forces higher degree | 207114860 | 1361330340 | 1465198951532747934275104718884 |

## Covering the other degrees

The following caps on the possible final $d$ start at $w=4$ for
$q=1$ and $w=8$ for $q=2$. A zero or an absent weight permits no
surviving product there.

| Rate | Last degree one | Last degree two |
|---|---|---|
| $1/2$ | 23,20,16,10,4 | empty |
| $1/4$ | 27,25,22,19,15,10 | 0,4 |

For an ordinary boundary, test one above the listed cap. With fixed
allowance the ordinary loss decreases weakly in each of $d,w,q$.
The following choices cover the changes of support, the ends of
the rows and the contact refinements.

* At half rate use the [mixed test](shared-contact.md#1-a-mixed-derivative-extends-the-hit-frequency-argument)
  at $(9,7,1)$ through degree ten when the coefficient of $Y_4$
  depends on $Y_3$. Only the direct chart can survive in these two
  cells. Test $(11,7,1)$ on the isolated support, then $(12,7,1)$
  on the ordinary linear support. The final linear test $(3,9,1)$
  covers higher weights. The test $(2,8,2)$ covers every $q\ge2$.
* At quarter rate the first-derivative test handles $(3,10,1)$.
  Since $w\le3d+q$, every other linear cell with $w\ge10$ is
  covered by $(4,10,1)$.
* At quarter rate for $q=2,w=8$ use the
  [frequency bound](filtered-incidence.md#high-contact-on-the-quadratic-product)
  at degree two through eleven. At $(12,8,2)$ use
  [successive contact thresholds](shared-contact.md#multiple-thresholds-for-one-product)
  $100000,500000,2000000,6000000,14000000$. At $(5,9,2)$ use
  $15000000$. Each branch uses the previous allowance and the first
  failed threshold, or the smallest allowance if none fails. For
  larger $d$ at that weight, the quantity replacing $Dd$ is the
  maximum of $Dd$ and a fixed lower bound on $\Delta$ plus $w$.
  It is nondecreasing, so each boundary test covers all larger
  degrees separately in its branch.
* Finally, at quarter rate use ordinary tests at $(3,10,2)$ through
  weight eleven and $(3,12,2)$ on the light support thereafter.
  The latter covers all $q\ge3$ since $w\ge4q$. No quadratic
  derivative estimate is applied to these higher last degrees.

## Paying for each possible final product

The primary inputs are $(m_4,W_4,v_4,\ell,b)$. Write
$d_0=\lfloor v_4/\ell\rfloor$ and $w_0=\lfloor W_4/\ell\rfloor$.
The primary contact margin is $m_4 A-L_4-(\ell-1)(A-D)$.

| Rate | Primary | $(d_0,w_0)$ | Rank | $L_4$ | Margin |
|---|---|---|---:|---:|---:|
| $1/2$ | $(2330,1714,3100,39,47)$ | $(79,43)$ | 22329036131972218 | 1679714333948 | 234256374 |
| $1/4$ | $(2330,2302,4093,44,46)$ | $(93,52)$ | 61091653426076323 | 1099079269756 | 47016066 |

Use $J(s,t;v,W)$ from [coupled incidence (27)](coupled-incidence.md#6-couple-deletion-to-the-product-that-remains),
with the auxiliary degrees explicit. For a nonempty final product
$(d,w,q)$, every earlier product contains at least one additional
factor. Its degrees are at least $(d+1,w+4,q+1)$ coordinatewise.
Thus only supports for $q\ge2$ could have been used earlier. If
$w\ge8$ at quarter rate, every earlier weight was at least twelve,
so every earlier support was light. Otherwise use the higher support,
which also dominates the light one in both degrees. The verifier
checks the chamber $F_t\le E_s$ for every use of (27), ensuring
nonnegative coefficients. The total deletion multiplier is bounded
by $J(d_0-d,w_0-w;v,W)$ with that common upper pair.

If the final product is empty, the linear support dominates all
ordinary choices in both degrees. At half rate an isolated deletion
can occur only once, at the end, since a product with $q=1$ has
exactly one remaining factor. Even charging the full primary budgets
again for the ordinary deletions gives the following valid upper
bounds.

| Rate | Empty-product deletion multiplier |
|---|---|
| $1/2$ | $J(79,43;25048,13438)+J(11,7;159787,85722)$ |
| $1/4$ | $J(93,52;67201,36850)$ |

For the cost outside regular exceptional solutions, retain the
[full cross-order bound](cross-order-lists.md#a-bound-off-the-exceptional-regular-solutions)
at half rate. At quarter rate take half of that bound. Indeed,
$44^3=85184\le54(44-3)^2=90774$, so the
[cofactor estimate](codimension-two-jets.md#the-second-equation-on-each-factor)
gives $x^2j'\le U$ in both ranges of $x$. For singular solutions the
last partial has degree at most the factor degree, giving the same
bound. The other contributions were doubled uniformly for convenience.
Keep all upward roundings and the [pinned incidence](pinned-incidence.md)
bounds. The verifier checks that the resulting cost covers the original
pinned codimension-two formula.

Reserve $(1+w_0)n^2$ for mixed or derivative exceptions and another
$(1+w_0)n^2$ at quarter rate for the frequency test. These cover all
deletions since each removes weight at least four. Add this allowance
and the cost outside the regular solutions to the deletion multiplier
times $B^3$ and the [survivor multiplier](coupled-incidence.md#5-the-charts-used-for-final-factors)
times $B^4$. For last degree two test the irreducible chart and all
splits into two linear factors. Maximize the complete cost over the
empty product and every degree pair through the indicated caps.

## Reproduction

Run the [verifier](../../../scripts/probes/fourth_order_lists/terminal_caps.py)
from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/fourth_order_lists/terminal_caps.py
```

Each JSON record includes the primary and auxiliary ranks, source
moments, individual losses and the maximizing charge. All computations
use integers and exact fractions.

| Rate | Support | Tests | Minimum margin |
|---|---|---:|---:|
| $1/2$ | Linear | 7 | 620428085958688730648637994 |
| $1/2$ | Isolated | 1 | 733762955556091102392557707 |
| $1/2$ | Higher | 1 | 3455314866706631466161 |
| $1/4$ | Linear | 9 | 59719313270000146182183756304 |
| $1/4$ | Higher | 10 | 443298911500707339766969 |
| $1/4$ | Light | 1 | 471725433628435369312 |

| Rate | Maximizing $(d,w,q)$ | Empty charge ceiling | Complete charge ceiling |
|---|---|---:|---:|
| $1/2$ | $(10,7,1)$ | 60097364070401077660960910685416773995 | 140688615949157267284810367128683597780 |
| $1/4$ | $(10,9,1)$ | 124825262241301636028978862628275774848 | 152110766359737817350012749405437194255 |

Both ceilings are below $154095187621958656428822154526901524485$,
the smallest budget in the stated prime range. As a control, the
verifier repeats the quotient tests at $A-1$. The half-rate isolated
test gives margin $-628644446903705382427397986$. The quarter-rate
first threshold at $(12,8,2)$ gives $-154487705990657894800373$.
These failures concern the chosen certificates only. They give no
counterexample to list safety at one more error.

[TerminalCaps.lean](../../../ArkLib/Research/ProximityGap/Frontier/TerminalCaps.lean)
proves the contact alternative from its derivative inequalities and
checks the primary comparisons, 29 auxiliary tests and 185 residual
cells. The rank, moment and quotient loss inputs and the geometric
estimates linking these comparisons to list size are still supplied
by the written argument.
