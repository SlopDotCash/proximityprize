# Nested excess windows and simultaneous quadratic contact budgets

The complete `graded` profile proves **860,111,824 safe errors**, and
first failure at least **860,111,825**, at rate one sixteenth. This adds
**66,000** to the [two-contact result](quadratic-contact-rebates.md), or **81,673** to `pp26-clips`. Both normal
and optimized-mode exact replays agree. The geometric argument remains
written, and the full prize remains open.

This continues the quadratic-contact certificate at rate one sixteenth.
The new literal `frontier` profile in
[`probe_sixteenth_separant_sections.py`](../../../scripts/probes/probe_sixteenth_separant_sections.py)
uses nested excess windows for linear last-jet factors, separate contact
rebates for each index, and two additional quadratic signed sections.
At `A=213660000`, the complete exact replay proves safety through
**860,081,824 errors**, and first failure at least **860,081,825**. This
adds 36,000 safe errors to the two-contact result, or 51,673 to `pp26-clips`.

## Why additional excess windows are valid

Keep the strict-assignment setup, scalar projection, and original full
nonjoint supports of [retained intervals](pp26-clips.md). Every retained
regular factor has positive degree in U3. Thus a nonempty product of
actual U3-degree one consists of exactly one factor. This observation
continues to identify singletons above weighted site degree `8D`; the
older degree-based singleton test alone stops there.

For a strict singleton of weighted site degree delta, the triple
commutator gives the contact excess bound

    eta_actual <= min(A-D, floor((delta-4D)/3)).

Consequently any integer eta with `0<eta<=A-D` supplies a valid uniform
strip test on `delta<=4D+3eta+2`. We use the same exact division debit
of [sixteenth intervals](mca-sixteenth-interval.md), with the smaller eta
in both the debit multiplier and its successive site-degree shifts.
At index ten and actual U3-degree one, use three removal corners:

| h lower | d lower | index lower | delta lower | U3 degree lower | excess eta | delta upper |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 4 | 10 | 8D | 1 | 5D/3 | 9D+2 |
| 4 | 4 | 10 | 9D | 1 | 2D | 10D+2 |
| 4 | 4 | 10 | 10D | 1 | A-D | unrestricted |

Here D=67108863 is divisible by three. The existing Base corner covers
through `8D+2`, so all integer endpoints overlap. These three corners
are **restricted to actual U3-degree one** in the case enumeration.
Products of higher last degree retain the existing Base quadratic
corner. The smaller strip debit avoids raising the Ten source height
when A is reduced. There is no claim that a product of two assigned
factors obeys the displayed singleton excess bound.

## Quadratic signed sections

Use the proved order allocation from [quadratic contact
rebates](quadratic-contact-rebates.md):

    b(g)=min(2,floor(g/4)),
    q_g=max(0,q0-i*g+j*(b(g)-1)),
    M=(q0-i)A+(i+j)D-i*delta.

The signed determinant tests `E*M+N'*delta-D*(J-J')-n*K>0`, with the
local maximum K taken through the **first zero tail**. Set j=floor(i/20)
on all index-eight rows, j=floor(i/3) on all index-nine rows, and j=0
on the inherited index-seven rows. The leading-coefficient-zero locus
is paid once, by the same proper section with upper triple `(1350,42,10)`.
The bill is `275490750800680022026581608235008`.

The index-eight closed intervals now cover through 20D for all d<20;
the index-nine intervals cover through 14D for all d<14. Add degree-19
instances with jet caps 154500 and 155600 to the existing bodies 10 and
15, and a degree-13 instance with jet cap 123900 to body 22. Indices here
are zero-based positions in the explicitly printed certificate data.

Extend the inherited index-seven bodies 17,19,20 through height 632;
body 16 begins at height 459. Add the following two source bodies:

| height range | q0 | W | L3 | H | i | interval cap U | rebate j |
|---|---:|---:|---:|---:|---:|---:|---:|
| 459–632 | 691743 | 673474 | 137580 | 14300000000 | 20047 | 287080 | 200 |
| 360–632 | 504251 | 500486 | 98292 | 9600000000 | 14745 | 213667 | 147 |

Both use actual factor index seven, U3 degree two and combined cap four.
The first has degree-19 and degree-20 instances with source jet caps
1776000 and 1761627. The second has degree-21 instance with jet cap
1260173. Every interval endpoint is recomputed from the signed affine
inequality. They are not accepted from saved decimal margins.

## Uniform source changes and charging

Start from the literal `UNIFORM` data in the verifier. Replace Primary
by `(m,W,H,L3,U)=(80,94,5100,22,44)` and Early by
`(141,167,9879,40,80)`. At A=213660000 the first three entry triples are

    (5100,254,94), (2200,85,22), (1350,42,10).

All other source heights are the original retained-interval heights,
including Ten 50000000 and Nine2 100000000. Their jet caps are always
recomputed as `floor((mA-1)/D)`. Replace the following removal corners:

| source | new corners (h,d,w,delta/D,U3 degree); omitted degree is one |
|---|---|
| Quadratic | (3,3,8,20,2), (3,3,7,24,2) |
| Nine | (3,3,9,18) |
| Eight | (3,3,8,24) |
| Seven | (3,3,7,28) |
| Nine2 | (3,3,9,14,2) |
| Short8 | (615,3,8,4), (549,3,9,16) |
| Short8d | (527,3,8,21) |
| Short7 | (632,3,7,4) |

All unlisted corners stay unchanged; the new Ten corners are above.
The existing proper quadratic graph fees, projected Early/Middle
prices, survivor-conditioned partial summation, empty end and pair end
are retained. The direct degree-20 quadratic graph calculation is used
through height 458, and the signed height coverage starts at 459.

The proof is uniform over every prime at least BLS, every injective
length-2^30 grid, every positive finite interleaving width, and every
received pair. Degree means the exclusive message bound k=2^26.
No joint support is substituted for the original nonjoint supports.
All characteristic and scalar-persistence inequalities are recomputed.
This is written geometry plus exact finite arithmetic, not an
end-to-end Lean proof or a solution of the prize.

## Reproduction

    python3 -B scripts/probes/probe_sixteenth_separant_sections.py --profile frontier
    python3 -O -B scripts/probes/probe_sixteenth_separant_sections.py --profile frontier

The verifier is self-contained and uses explicit exceptions, integer
arithmetic and rational arithmetic. Both complete runs agree and pass all 125 signed intervals, 2994 height/contact
pairs, 16 uniform sources and all division debits, and all 801151 shapes
(253108 direct). It independently checks 511 populations/moments and
24998 strip/graph counts. The maximum bill, at (h,d,w,a)=(526,23,8,1), is

    154086505410341664591174155607723032323,

below the budget 154095187621958656428822154526901524485 by
8682211616991837647998919178492162.


## Further gain from the actual jet degree

The stronger `graded` profile also uses the simultaneous terminal cap
of [joint linear terminal](joint-linear-terminal.md). Its fee is the
maximum over all three possible actual combined degrees, and is compared
with the old complete fee before selecting the smaller bound.

A final removal strip need not use the crude lower jet degree three.
For instance, a factor with actual jet degree at least 23 has site
degree at least 23D. The corner `(522,23,8,23)` subtracts 23 jet degrees
and 23D weighted degrees at every division. This is stronger than using
`(522,3,8,21)` on the same factors. Every corner uses the original strip
inequality, with both of these subtractions made explicitly. The full
case enumeration selects only corners whose hypotheses hold. No
interpolation between different actual jet degrees is used.

Relative to the `frontier` profile, make the following additional changes:

* Retain the three index-ten excess windows and all exceptional charges.
* Primary has height 5300. Early is `(m,W,H,L3,U)=(144,171,9775,41,82)`.
  Middle's degree/index source height is 2000000. The Quadratic source
  height is 100000000. Nine2 has height 100000000 and corner
  `(3,3,9,15,2)`.
* Short8 has corners `(621,3,8,4)`, `(560,3,9,16)`,
  `(551,16,9,16)`, `(546,17,9,17)`.
* Short8d has corners `(538,21,8,21)`, `(530,22,8,22)`,
  `(522,23,8,23)`. Short7 has corner `(642,3,7,4)`.
* Extend the previously extended index-seven height endpoints through
  642. Keep the low signed start 459. Index-nine signed intervals extend
  through 15D; add its degree-14 instance to original body 22 with source
  jet cap 122500.
* Add a degree-18 instance to the first new seven-index body above, with
  source jet cap 1800000.
* Add another seven-index body on heights 459 through 642, with
  `(q0,W,L3,H,i,z,U,j)=(691743,670784,144595,14300000000,21214,4,286220,1499)`.
  Its degree/source-jet-cap pairs are `(18,1780000)`, `(19,1750000)`,
  `(20,1731865)`. Every one is checked through the full zero tail, not
  merely the contact range used in exploratory optimization.

All unlisted source caps, corners and rebates retain the `frontier`
values. The resulting entry triples are `(5300,254,94)`, `(2200,85,22)`,
and `(1350,42,10)`. The Early and Middle pricing auxiliaries are
`(9775,458,171)` and `(2000000,15916,5960)`.

    python3 -B scripts/probes/probe_sixteenth_separant_sections.py --profile graded
    python3 -O -B scripts/probes/probe_sixteenth_separant_sections.py --profile graded
    python3 -B scripts/probes/probe_joint_linear_terminal.py
    python3 -O -B scripts/probes/probe_joint_linear_terminal.py

Both complete replays pass 129 signed intervals, 3062 height/contact
checks, all 16 uniform sources and their division debits, and all
801151 shapes, of which 253552 use a direct fee. They independently
check 526 populations/moments and 26431 strip/graph counts. The maximum
bill, at `(h,d,w,a)=(458,20,7,2)`, is

    153972798657189644219506070747411003573,

below the budget by `122388964769012209316083779490520912` labels.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/JointLinearTerminal.lean)
checks the budget subtraction, support bounds, and the terminal price
comparison. It does not run the shape enumeration.

The verifier includes a negative control at the actual production
field and grid parameters, with `h=d=13` and `A=213700000`. Replacing the separant budget entirely by the
leading-coefficient budget on one index-eight source passes a scan of
contacts zero through seven, but fails at contact eight. This checks
that the attractive truncated comparison cannot be used as a proof.
The intermediate `joint` profile at A=213650000 also passes a complete
replay. The two graded replays certify the stronger bound.
