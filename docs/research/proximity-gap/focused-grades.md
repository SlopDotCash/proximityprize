# Half-rate safety at 722,394,512 agreements

For every injective grid of length $n=2^{30}$ over a prime field
of size $p\ge P_{\rm BLS}$, every received word and every positive
interleaving width, the list at dimension $k=2^{29}$ through
**351,347,312 errors** contains at most $\lfloor p/2^{128}\rfloor$
messages. The first failure is at least **351,347,313**.
This improves the [previous written estimate](combined-7224.md)
by 5,488. The proof is written with exact arithmetic checks.
The exact first failure and an end-to-end Lean proof remain open.

## What has to hold simultaneously?

Fix an over-budget list, $A=722394512$, $D=k-1$ and
$\gamma=A-D+4=185523605$. The [residual census](residual-synthesis.md)
at 722 million marked hits forces the same single primitive irreducible
equation $H$ with at least
$$
 R=146759943553630590310599705471681762236
$$
regular trajectories. Each of those trajectories has at least $A$ hits.
We must constrain the degree, weight and grade of this one factor.

At the previous cutoff one support sufficed for all primary tests.
Here, two useful supports each have a cofactor section bound larger
than $R/2$. Subtracting both bounds from $R$ would give no information.
Instead each test uses its **own** trajectory outside its cofactor
section. Once the test forces a restriction on $H$ the witness is
no longer needed. All restrictions hold on the same factor, and
all $R$ regular trajectories remain available for the final count.

## Six degrees and four grades

Write $q,w,d$ for last degree, derivative weight and total jet
degree of $H$. Write $\mu$ for the maximum of $3t+2x$ on its
monomials, with $t$ total degree and $x$ the degree in positive
slots. Use the [primary mass test](primary-7224.md#a-single-support-for-every-last-degree)
on a support $(m,W,v,c,h)$ with proposed shifts
$(w_0,d_0,1,3d_0+e)$. We use a rational slope $a/b$ satisfying
$b\gamma\ge aD$. For shift index $l\ge1$ the last height constraint
in that test becomes
$$
 bt+(bd_0+a)l\le\lfloor b(mA+W+\gamma)/D\rfloor .
$$
Indeed the [discounted height bound](primary-w-half.md#which-factors-can-remain)
at deficit $u$ gives $Dt\le mA+W-u-l(\Delta(H)+w)$, with
$l=\lceil u/\gamma\rceil$, so $u>(l-1)\gamma$ and
$\Delta(H)+w\ge d_0D$. In particular $55\gamma-19D=3250966$.

At each test take a [maximizing cofactor](primary-7225.md#two-choices-of-marking-size)
from its own source. Its regular section charge is bounded by
$$
 \max_{w,d}\left\lceil Q_3\phi(\max(d,w+1),w;v,W)\right\rceil
$$
over the relevant triples of the residual census. Here
$Q_3=8(k+80)^3/3$ and the [graph estimate](primary-w-half.md#regular-proper-sections)
applies since all input levels are below $k-2600$, $6A\ge n$,
$10(A-k)\ge n$ and $m n+5<\lfloor P_{\rm BLS}/2^{128}\rfloor$.
The maximum across all ten tests is
$144455397703840668965442258159011652950<R$.
Thus if the proposed lower bounds hold, a witness for that test
forces criticality. With $S$ the surplus and $M$ the shifted mass,
the positive margins $\lceil S/M\rceil-\gamma$ below contradict it.

Use $(480000,353662,645846,66060,2264404)$, slope $1/3$ and
$e=0$ for all six degree tests.

| $w_0$ | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|
| $d_0$ | 36 | 34 | 31 | 27 | 23 | 22 |
| Margin | 145372 | 1955705 | 1719954 | 366141 | 1344924 | 10438616 |

The cuts are monotone in weight and degree. Intersecting with the
268 earlier triples gives exactly the [same 55 triples](primary-7224.md).
Only four grade bounds are needed, each at the specified weight
and degree. The table excludes $\mu\ge 3d+e$.

| $w$ | $d$ | $e$ | $(m,W,v,c,h)$ | $a/b$ | Margin |
|---:|---:|---:|---|---:|---:|
| 11 | 24 | 22 | $(20000000,14822000,26910000,2778000,93720000)$ | $1/3$ | 709584 |
| 11 | 25 | 18 | $(20000000,14816000,26910000,2776000,93812000)$ | $1/3$ | 563395 |
| 11 | 26 | 12 | $(65000000,48092883,87461251,9004080,305604761)$ | $19/55$ | 64 |
| 12 | 22 | 8 | $(65000000,47901945,87461257,8973978,306226395)$ | $19/55$ | 1126 |

At weight twelve the new bound is $\mu\le73$. A monomial of that
weight with $r$ positive factors satisfies $12\le3r+q$ since at most
$q$ factors are from slot four. Thus $r\ge4$. Retained degree
$d_0=22$ would require $\mu\ge3d_0+2r\ge74$. Consequently the
[reduction to retained degree at most 21](higher-7224.md#paying-for-actual-and-retained-degree-separately)
still holds.

## Checking the regular population

All costs are as in the [table of 55 cases](combined-7224.md)
except for degree 22 at weight eight. We give the changes to the
four comparisons explicitly.

1. **Affine orders.** For the nineteen [affine rows](combined-7224.md#affine-orders-at-weights-nine-and-ten)
   the change in $L-M$ is $-5488(b-\rho)z$ since both $A$ and
   $\gamma$ drop by 5488. Thus the minimum normalized floor
   falls from 9700 to 4212. The supports and charges are unchanged.
2. **Weight eight.** Use the [same affine and Newton comparisons](eight-7224.md).
   At degree 23 and above the same shift gives minima 102035 and
   137243 for the graded and ungraded rows. The degree-22 cutoff
   is now $C=403785851$. Apply the reserve formula there with
   $C_0=285294329$. After the reserve the two forced excesses
   are 395038047 and 933458071, both above $C_0$. The four
   uniform rows pass. For the remaining 790 and 984 partitions
   use the deficit schedules below in the same $(a,j)$ convention.
   Degree 22 needs eight sections, giving
   $8P_{22}(431090,234300)+19=182568899566693091476070331610453347$.
3. **Weights nine and ten.** In the [moment and signed tests](signed-7224.md)
   change the surplus increment over 722 million to
   $320000\cdot394512 Z$. Use the new $A,\gamma,A/n$ throughout,
   including in the local prices and full-fibre budgets. The same
   prices work on 1,208 partitions and 567,386 compressed states,
   needing at most six sections. The 480 signed comparisons have
   minimum floors 16942542, 51047092, 5786128 and 920555 for
   $(w,d)=(9,24),(10,23),(10,24),(10,25)$ respectively.
4. **Weight eleven.** Use the same [retained partitions and grade ranges](higher-7224.md)
   with surplus $1062585990537785698363509122218038892$.
   For $d_0=22,23$ take $(U,10^7 V_0)=(12361798,2853)$,
   giving floors 109 and 37. For $24\le d_0\le26$ use
   $(7579282,1725)$, giving floors 106 and 31. The least
   moment margin is 5200391 across 1459 partitions and 722544
   states. For the signed tests at $(d,r,\pi')=(25,8,1^9 2^3)$
   and $(26,6,1^{13}2^3)$ double all four support parameters to
   $(100000,84026,135988,16964)$, keeping the prices. These
   caps fit the existing section allowance. The 350 signed
   comparisons have minimum floor 1076781.

| Weight-eight degree | $(a,j)$ in descending order |
|---:|---|
| 21 | $(47765638,0),(35757137,3616),(22733435,7472),(8605286,11655),(0,16192)$ |
| 22 | $(45048524,0),(39443466,1688),(33244034,3488),(26386774,5479),(18802803,7681),(10416350,10116),(1137867,12810),(0,15789)$ |

The largest charge remains $7757159263955670273527207422825267248$
at weight nine, degree 24. It is strictly smaller than $R$,
contradicting the existence of the required factor. This proves
the list bound at $A$ hits, hence the claimed first-failure floor.

The [verifier](../../../scripts/probes/fourth_order_lists/tight_7224.py)
checks coverage and costs by default. Use the following command
to replay the residual census, all ten primary tests at two
specializations and the terminal comparisons.

    python3 -B scripts/probes/fourth_order_lists/tight_7224.py --full

## Lean coverage

[FocusedGradeBudget](../../../ArkLib/Research/ProximityGap/Frontier/FocusedGradeBudget.lean)
uses the [268-triple table](../../../ArkLib/Research/ProximityGap/Frontier/LadderCeiling.lean).
Lean checks the ten numerical comparisons, the 55 surviving triples
and their charge coverage, and derives the retained degree at weight
twelve from the positive slots of a top monomial. The budget theorem
uses a separate cofactor estimate for each test. Its inputs include
the residual decomposition and the shifted mass and terminal
inequalities. The numeric checks alone do not give these hypotheses.

[FocusedHeight](../../../ArkLib/Research/ProximityGap/Frontier/FocusedHeight.lean)
derives the last height inequality from the discounted additive
inequality. [FocusedMass](../../../ArkLib/Research/ProximityGap/Frontier/FocusedMass.lean)
sums the pointwise quotient bounds over complete blocks of deficits.
The pointwise estimates themselves remain to be connected to the
evaluation spaces in Lean.

## Formal reduction for regular marked families

The [quotient dimension calculation](../../../ArkLib/Research/ProximityGap/Frontier/FocusedQuotient.lean),
[cofactor division](../../../ArkLib/Research/ProximityGap/Frontier/FocusedEscape.lean)
and [layer estimate](../../../ArkLib/Research/ProximityGap/Frontier/FocusedLayer.lean)
give the [ten cofactor comparisons](../../../ArkLib/Research/ProximityGap/Frontier/FocusedCofactors.lean)
from filtration, lattice and geometric estimates. An alternative
[contact matrix argument](../../../ArkLib/Research/ProximityGap/Frontier/FocusedDirect.lean)
bypasses the filtration assumption. It gives the
[regular-family cap](../../../ArkLib/Research/ProximityGap/Frontier/FocusedReduction.lean)
from two numerical inequalities and a proper-section estimate per test.

For a prime factor of positive last degree, [properness survives
localization](../../../ArkLib/Research/ProximityGap/Frontier/FocusedProper.lean).
The [jet substitution](../../../ArkLib/Research/ProximityGap/Frontier/FocusedSection.lean)
then transfers the two degree bounds and vanishing to the rational
function field. The [two-equation dimension bound](../../../ArkLib/Research/ProximityGap/Frontier/SectionHilbert.lean)
gives a finite step toward the geometric estimate. The incidence
argument, counts and terminal population estimates remain inputs.
