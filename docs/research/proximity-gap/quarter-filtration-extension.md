# Low-degree filtration and separate value caps at quarter rate

**588,133,422 errors are MCA safe** at length $n=2^{30}$, dimension
$k=2^{28}$ and tolerance $2^{-128}$. This holds on every injective grid,
over every prime field $p\ge P_{\rm BLS}$, at every positive width.
The first failure, when it exists, is at least **588,133,423**. This adds
**1,800** safe errors to [the degree-nine band](quarter-ninth-band.md).

The proof retains the strict assignments and original nonjoint supports
of the [contact argument](quarter-contact-discriminant.md). The changes
extend the filtered direct price to smaller degrees and give each of
the two contact comparisons its own value-degree cap. [The exact replay](../../../scripts/probes/probe_quarter_filtration_extension.py)
checks all cuts and reservations. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterFiltrationExtension.lean)
proves the forcing implication, the transverse-count identity and positivity,
the two discriminant excesses, and the final integer budget. The geometry,
lattice formulas and complete MCA assembly remain written.

## 1. The filtered price applies from degree five

Write $D=k-1$. An index-four factor is linear in the third jet. The
[filtration theorem](mca-fourth-filtration.md#2-four-generators-control-the-terminal-equations)
requires $a>b\ge4$, with $a\ge h-1$ and $b\ge d-1$. It does not require
$b\ge7$. Consequently, whenever $d\ge5$ and the chosen $a>b$, its direct
price is the lesser of the ordinary price and
$$
 \left\lceil(24ab-12b^2-24a+14)(k+4)^4
 -\frac{(28b-23)a-14b^2+11}{6}(k-1)^4\right\rceil.       \tag{1}
$$
Use $a=\max(h-1,3,\lceil(n-A+1)/k\rceil)$ and $b=\max(d-1,2)$.
For $a\le b$ retain the ordinary price. All actual uses of (1) satisfy
$(k+4-\lceil(k-1)/3\rceil)a\ge n-A+1$.

For clarity, the positive-index factor selections in that theorem have
counts 14 and $27a-45$ when all four or exactly three selected factors
have positive index. The sum for exactly two is
$28ab-50a-14b^2+42$. Their total is the numerator of the discount in (1).
Every factor multiplicity in the construction is nonnegative already at
$b=4$. The smallest is $b-3\ge1$. The three simple-point
constructions use roots of orders two, three and seven, all invertible in
our characteristic. Thus the existing geometric proof applies without a
new degeneration assumption. The probe independently enumerates all
factor selections for 4,424 pairs, including $b=4,5,6$. Lean proves the
polynomial identity and positivity for every rational $a>b\ge4$.

## 2. Earlier cuts and the ninth-degree interval

Take $A_0=485643202$, $G_*=34800$, $A=A_0-G_*=485608402$.
The three entry triples are
$$
 (2140,121,52),\quad (1460,80,23),\quad (625,36,11).
$$
The uniform parameters are below. The mixed cap is $2j+3\ell\le M$.
A dash means no extra mixed cap. All value caps are
$V=\lfloor(mA-1)/D\rfloor$.

| Stage | $m$ | $H$ | $W$ | $L$ | $U$ | $M$ |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 67 | 2140 | 52 | 14 | 29 | 49 |
| Bridge | 80 | 2300 | 62 | 17 | 34 | 58 |
| Early | 150 | 4070 | 118 | 34 | 65 | 112 |
| Middle | 1500 | 180000 | 1170 | 345 | 690 | — |
| Short | 60000 | 840000 | 49530 | 13440 | 26880 | — |
| Tall | 18300 | 44500000 | 14320 | 4201 | 8402 | — |

Bridge tests exits from $(1460,80,23)$ and Early tests exits from
$(625,36,11)$, as in the degree-nine band. The mixed cap in Bridge uses
the same division rule as Primary and Early: each third-order factor
consumes at least three mixed units. Primary fits inside Bridge, including
its increased second-jet cap. Middle and its two corner tests are unchanged.

Short uses the following $(h,d,w,\delta/D)$ corners:
$$
\begin{gathered}
(241,10,3,10),\ (597,4,4,4),\ (502,5,4,5),\ (375,6,4,6),\\
(300,7,4,7),\ (251,8,4,8),\ (216,9,4,9),\ (215,10,4,10).
\end{gathered}
$$
The direct treatment in §1 covers all cases below these new corners
which the other intervals do not cover. This is verified over the full
traversal, rather than inferred from one boundary example.

Set $J=9D+15000000=2430919095$. Extend signed IDs 0 and 1 through
$J$, with slopes 4016 and 3930 respectively. Their other caps are unchanged.
For index five and degree nine use a separate row on $9D\le\delta\le J$,
$9\le h\le625$, with
$$
 (m,b,H,W,L,U,V,\iota)=
 (100000,4,100000000,70000,21000,70000,170000,3800).
$$
Tall tests $(2,2,5,J/D)$ and $(10,10,5,9)$, as well as the original
index-four and index-three corners. Thus every integer weighted degree
is covered, including the ninth-degree band. The overlap at $J$ is harmless.
Use slope 4531 in signed ID 7. The other signed rows are unchanged from
[the height-214 contact proof](quarter-contact-discriminant.md).
There are 390 order entries outside the two critical IDs.

All these are alternatives for the single surviving factor after Middle.
Their prices are not added to one another. The full primary exceptional
bill and the three-round reserved prefix are recomputed with the displayed
entry and auxiliary triples. No extra factor degree is reserved.

## 3. The contact comparison uses its own value cap

Keep the contact argument at heights $171\le h\le214$. Base retains
$(m,\iota,V)=(1000000,46230,1765000)$. Shift instead uses
$(1000000,42100,1769000)$. All other caps are the same as Base in the
contact proof. The comparison quantities $T_g$ are still measured at
$A_0$, so failure at $A$ means $\sum_x T_{g_x}\le nG_*$.

At $E=\delta-11D=0$, write $u=T_6$, $v=T_7$, $j=u-v$, and let
$\beta>0$ be the common slope in $E$. The following lower bounds hold at the endpoints for Shift.

| $h$ | $u$ | $v$ | $(u+v)/2$ |
|---:|---:|---:|---:|
| 171 | 873111 | −803497 | 34807 |
| 214 | 873048 | −803263 | 34892 |

Do not combine the smallest $u$ at one height with the smallest $v$ at
another. At each height the verifier establishes the exact inequalities
$$
\begin{aligned}
&T_g\ge u &&(4\le g\le6),\\
&T_g\ge v &&(g\ge7),\\
&T_g-u\ge2j &&(g\le3),\\
&n\beta\ge2j>0,\qquad n(u-G_*)>2Dj.
\end{aligned}                                                     \tag{2}
$$
Every numerator after clearing the common positive denominator is affine
in height, because the scalar cap is loose throughout the tested range.
Endpoint verification therefore proves (2) for every intervening height.
The finite order list includes the first zero rank pair and hence every
larger order.

Let $a$ count sites of order at most three and $b$ those of order at least
seven. Failure of Shift implies
$$
 n u-jb+2ja+n\beta E\le nG_*.
$$
By (2), this forces $b>2(D+E+a)$, exactly the hypothesis needed in the
fourth-power argument. Lean's `high_contacts` proves this implication
without fixing the coefficient values or identifying different heights.

Failure of Base gives $E<18000000$ and $o<23000000$, where $o$ counts
sites outside orders six and seven. These follow from
$nE/500+1700000o\le nG_*$. The two strict nonlinear comparisons remain
$$
\begin{aligned}
4D(6(n-o)+2D-o)&>3n(8D+E),\\
8D(16(n-o)+6D-3o)&>15n(9D+E).
\end{aligned}
$$
The fourth-power step also retains $A-o>D+E+a$ and enough nonzero leading
coefficients for its rational count. Consequently all three leading
profiles are covered by the earlier fourth-power and discriminant proofs.
The rational graph discount still has gain
$\frac58\,3800000-10000D/(1000000+5\cdot46230)>G_*$.
Identity labels cost at most $214k+n$, added to the section charge.

The two profiles have different value caps. For their common upper price
use $V=1769000$, giving cleared degree $6769603186000$ and fee
$130943175135229584574283704780496000000$.

## 4. Complete accounting and limits

The exhaustive traversal checks 64,360 triples, with both joint-degree
possibilities: 17,756 direct cases and 46,604 section cases. The largest
pre-identity bill is
$154092516827193406945260525040631529306$ at $(420,13,3)$.
Even adding $214k+n=58518929408$ to it leaves
$2670794765249483561629427751065771$ below
$\lfloor P_{\rm BLS}/2^{128}\rfloor$.
The independent replay uses different lattice coordinates and specialization,
factored polar forms and backward reservation sums on every triple,
18 exact allocation optimizations, and finite differences for the cleared
price. It verifies the direct boundary at heights 170 and 171 separately.

Run from the repository root:

```sh
python3 -B scripts/probes/probe_quarter_filtration_extension.py
python3 -B scripts/probes/probe_quarter_filtration_extension.py --only audit
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterFiltrationExtension.lean
```

The application to the full cutoff remains written. The exact threshold
is open. Other rates, smaller prime fields and list bounds are unchanged. The additional theorem `coupled_third_excess` shows that
keeping the outside/excess constraint coupled would permit gain 50000 at
that geometric step **if** the high-contact forcing were supplied.
It does not supply that forcing or certify a cutoff at gain 50000.

A concrete numerical obstruction explains why lowering Shift's slope alone
is insufficient for the proposed gain 50000. At height 171 and $E=0$,
with the original value cap 1765000, use counts
$(536870914,530730634,6140276)$ at orders $(6,7,8)$.
Both Base and the slope-39000 comparison fail at that gain, yet exactly
$2D$ sites have order at least seven. A marked support with respective
counts $(446362408,39230794,0)$ has $A_0-50000$ sites and total contact
$11D+1$, satisfying both strict assignment and the separant upper budget.
The audit checks all these inequalities exactly. This refutes the
numerical forcing implication for those two profiles. It leaves open whether a polynomial and a received word can realize those counts.
