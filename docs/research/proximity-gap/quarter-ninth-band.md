# A separate degree-nine band for quarter-rate MCA

**At $n=2^{30}$ and $k=2^{28}$, 588,131,622 errors are MCA safe.** This
holds at tolerance $2^{-128}$ on every injective grid over every prime
field at least as large as the BLS scalar field, for every positive width.
Thus the first failure, when it exists, is at least **588,131,623**.
This adds **12,650** safe errors to the
[weighted contact bound](quarter-contact-discriminant.md).

The argument below gives all parameter changes to that proof.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterNinthBand.lean)
verifies the two-profile implications, both excesses, the order saving,
the integer join and the total-cost arithmetic. The lattice counts use
an [exact verifier](../../../scripts/probes/probe_quarter_ninth.py).
The geometry and its assembly remain written. The exact threshold is open.

## 1. Move the two interfaces together

Use $D=k-1$, $A_0=485643202$, $G_*=33000$ and $A=A_0-G_*=485610202$.
The new Tall comparison works for index five at
$\delta\ge\lceil181D/20\rceil$, where $\delta$ is the weighted degree
of the remaining factor. The old comparison began at $9D$. Only treating
degrees through eight below the new cutoff would miss a band of degree
nine, since $9D<181D/20$. Introduce a separate signed comparison there.

The other interface is at index four. Increase the maximum height for
the signed comparisons from 214 to 215. This allows the last Short
corner to start at 216. The height change makes the Base margin slightly
negative, but the weighted contact argument absorbs that loss.

Retain strict assignment, projection of nonjoint supports, and the
[uniform divisions](mca-quarter-mixed.md) from the preceding proof.
The three entry triples $(h,d,w)$ for Bridge, Early and Middle are now
$$
 (2140,121,52),\qquad (1460,80,23),\qquad (625,36,11).
$$
In the [uniform corner formula](mca-quarter-intervals.md), change the
first Bridge test to $(1461,1,3,4)$. The other two Bridge tests are
$(81,81,3,81)$ and $(8,8,24,8)$. Early still tests the same three
exits from $(625,36,11)$. For Short change $(215,9,4,9)$ to
$(216,9,4,9)$. For Tall change $(2,2,5,9)$ to $(2,2,5,181/20)$.
All other corner tests are unchanged, including the two Middle cases.
Primary and Early respectively impose $2j+3\ell\le49,112$.

| Round | $m$ | $H$ | $V$ | $W$ | $L$ | $U$ | Minimum net floor |
|---|---:|---:|---:|---:|---:|---:|---:|
| Primary | 67 | 2140 | 121 | 52 | 14 | 28 | 827 |
| Bridge | 80 | 2300 | 144 | 62 | 17 | 34 | 3655 |
| Early | 150 | 4070 | 271 | 118 | 34 | 65 | 29318 |
| Middle | 1500 | 180000 | 2713 | 1170 | 345 | 690 | 68072 |
| Short | 260000 | 3640000 | 470350 | 214500 | 58240 | 116480 | 12326 |
| Tall | 18300 | 41500000 | 33105 | 14320 | 4201 | 8402 | 2830 |

Every $V$ equals $\lfloor(mA-1)/D\rfloor$. As before the full enlarged
local rank is used even when $V<m+W-1$. Bridge contains the Primary
box, including the second and third derivative caps. The unchanged
primary index 52 still permits at most 17 third-order chains. In the
initial exceptional price use $(a,b,c)=(2140,121,54)$, with $24a$
for the scalar and chain contributions. Recompute the three-round
[reservation](quarter-mca-reserved.md) with the new entry triples and
the displayed auxiliary triples $(H,V,W)$.

## 2. The signed intervals

Let $J=\lceil181D/20\rceil-1=2429340867$. At index five use
$m=100000$, $b=4$, $H=100000000$, $W=U=70000$, $L=21000$
and the following rows. Here the slope is $\iota$ in the signed formula
$q_g=(m+(b-g)\iota)_+$.

| ID | Jet degree | Height | Weighted degree | $V$ | $\iota$ | Worst floor |
|---|---|---|---|---:|---:|---:|
| 0 | 2–7 | $d$–625 | $\max(4,d)D$–$J$ | 181100 | 4016 | 12863 |
| 1 | 8 | 8–625 | $8D$–$J$ | 175000 | 3930 | 37532 |
| 2 | 9 | 9–625 | $9D$–$J$ | 175000 | 3762 | 112543 |

The new ID 2 reuses the slot freed by direct coverage of index four,
degrees nine and ten, through height 190. Since $20J<181D\le20(J+1)$,
these intervals meet Tall with no missing integer. Every degree at
least ten starts inside Tall.

For index four change every old height ceiling 214 to 215. Change the
slope in ID 7 to 4531. Otherwise use the parameters in
[the contact calculation](quarter-contact-discriminant.md#6-complete-traversal).
The worst floors for IDs 3, 4, 7, 8, 9 are respectively
13408, 136868, 6266, 269780 and 1019090. In all, 390 order entries
cover the eight signed rows outside the two critical IDs.

## 3. Pay the height-215 loss

For IDs 5 and 6 retain the two profiles of
[the weighted contact proof](quarter-contact-discriminant.md#1-the-final-factor-and-two-order-profiles).
The critical height interval is now $171\le h\le215$. At $E=0$
the endpoint floors for Base, with the original reference $A_0$, are

| Height | $g=6$ | $g=7$ | Other | Minimum discount saving |
|---:|---:|---:|---:|---:|
| 171 | 62 | 102 | 1732092 | 3876037 |
| 215 | −2 | 334 | 1732570 | 3876036 |

The verifier shifts the Base reference by ten to test strict positivity
of $T_g+10$. It checks Shift at $A_0$ itself. Its floors are

| Height | $g\le3$ | $4\le g\le6$ | $g\ge7$ | $n\beta$ |
|---:|---:|---:|---:|---:|
| 171 | 16809141 | 873960 | −805943 | 5927057 |
| 215 | 16807860 | 873895 | −805704 | 5926314 |

Keep the earlier notation $E=\delta-11D$, $o$ sites outside orders six
and seven, $a$ sites below order four, and $b$ sites at order at least
seven. Failure of both comparisons gives
$$
 1700000o+nE/500\le33010n,\qquad
 873000n-1679000b+15127000a+5900000E\le33000n.
$$
These imply $o<21000000$, $E<17000000$ and $b>2(D+E+a)$.
In particular both weighted multiplicity totals still exceed the
[nonlinear budgets](quarter-contact-discriminant.md#4-discriminant-estimates-and-rational-factors).
For the rational graph of weighted degree $\Delta\ge D$ and $j$
sites of orders six or seven, $8Dj\ge5\Delta n$. Its order reduction
therefore gains
$$
 3800000j-\frac{10000n\Delta}{1000000+5\cdot46230}>33010n .
$$
This absorbs the loss of ten across the grid. The rational identity
labels still cost at most $215k+n$. The same bounds on $E,o$ and
$A-o>D+E+a$ permit the original fourth-power argument.

## 4. Full accounting

The direct price at degree eleven plus the reserved prefix is
$153753827342138066042989901802432611297$ at height 170 and
$154650184849034188912549728763911896201$ at 171. Thus direct
coverage still ends at 170. The new critical cleared section costs
$130944912924585917644622916383273600000$.

Across all 64,360 triples there are 17,517 direct cases and 46,843
covered by section intervals. Both joint-degree cases are checked.
The largest pre-identity bill, at $(h,d,w)=(420,13,3)$, equals
$154092516827192147406160516429166596778$.
Adding $215k+n=58787364864$ even to that case leaves
$2670794766509022661638038947562843$ under the BLS label budget.
The inherited projection and monotonicity conclude the proof.

~~~sh
python3 -B scripts/probes/probe_quarter_ninth.py
uv run --no-project --with sympy python -B scripts/probes/probe_quarter_ninth.py --only audit
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterNinthBand.lean
~~~

The second command recalculates the prefix by factored polar forms and
backward sums on all triples. It also checks 18 degree allocation
coordinates, the adjacent direct prices and the cleared degree.
