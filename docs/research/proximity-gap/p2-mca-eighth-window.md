# The second-prime eighth-rate MCA window [671,088,640; 679,477,248]

Status, 2026-11-29. The window is not shrunk. This note maps exactly which head configurations
can fail inside it. It proves in Lean that every quartet left open at its lower end yields six
interlocking (twisted) two-full pencils, and that a three-plus-one configuration with all four
cores at the threshold of $671{,}088{,}640+j$ errors yields a coprime pencil of benefit at least
$2^{27}-4j$ (three nearly full fibres near the bottom of the window; none at $j=0$). It also runs
the first finite test of the quartet bound at rate 1/8: no saturated degree-7 quartet exists on
$\mu_{64}$ over $\mathbb C$, so no planar-quartet attack pulled back from 32 or 64 sites beats the
incumbent over $\mathbb C$. Labels: **KERNEL-CHECKED** (the module compiles under the repository
wrapper with only `propext`, `Classical.choice`, `Quot.sound`), **WRITTEN PROOF**, **COMPUTED**
(exact computation by a saved script), **CONDITIONAL**, **CONJECTURED**.

Parameters: $n=2^{30}$, $k=2^{27}$, $d=k-1$, budget $B=2^{31}=16k$, the order-$2^{30}$ subgroup
$H=\mu_n$ of $\mathbb F_{P_2}$, $P_2=2^{30}(2\cdot 2^{128}+13)+1$. The window is
$[5k,\,81k/16]$, of width $k/16=n/128=8{,}388{,}608$. At $e=5k+j$ errors the agreement threshold is
$t=3k-j$.

* Lower end, KERNEL-CHECKED: `SecondPrimeUnconditionalSafety.eighth_safety_unconditional`
  (safe through $5k-1$).
* Upper end, KERNEL-CHECKED: `EighthTransverseAttack.eighth` (failure at $81k/16$: three
  collinear heads on the $\mu_{16}$ cubic pencil at ratio $3/32$ plus one transverse head).

## 1. Which configurations can fail inside the window

The in-tree head extraction (two mixed-Hasse interpolants and factor pricing; KERNEL-CHECKED at
$5k-1$, WRITTEN PROOF with written geometric bridges at $5k$, $677{,}600{,}000$ and $679{,}477{,}247$ in
[`eighth-successor-tight-window.md`](eighth-successor-tight-window.md)) leaves all but a small
residual of the bad scalars on a few rich polynomial heads. The count-independent core
inequalities (`FiveHeadTrianglePacking.four_incidence`, `EighthCollinearOutlier.cluster_cap`,
both KERNEL-CHECKED) hold throughout the window, so six or more rich heads are collinear, and five
contain four collinear heads. Collinear families of any size cannot overrun below
$683{,}871{,}281$ in the one-fresh-site label model (KERNEL-CHECKED counting barrier
`PlanarSharpnessAndBarriers.p2_eighth_collinear_barrier`), and three heads carry at most
$3(e+1)+R<B$ labels. What remains is three families. For each, the condition below is necessary
for an overrun at $e=5k+j$ (WRITTEN PROOF; the integers are COMPUTED by
`scripts/probes/p2_mca_eighth/window_table.py`).

Write $P(D)=1+\lfloor e/D\rfloor$ for the largest population of a head whose core misses the
threshold by $D$, and sort the four deficits as $(1,1,1,q)$ (any other profile is below budget).
The label bound $3P(1)+P(q)+R>B$, with the residual allowance $R\le 20{,}607{,}745$ at $5k$, forces
$q\le 5$ on the lower part of the window (and $q\le7$ at its top, or $q\le 6$ with the written
allowance there; see the table).

**(Q) Planar quartets** (four heads, no three collinear over $\mathbb F_{P_2}(X)$). The core
incidence $I=\sum_i|C_i|$ is at least $4t-3-q$, and it is at most $n+Q(W)$, where $Q(W)$ is the
*meeting excess* of the polynomial quartet: the sum over sites of the largest block of equal
head values, minus one. The triangle determinants give $Q(W)\le 4D$ for degree $D$
(KERNEL-CHECKED, `PlanarSharpnessAndBarriers.four_noncollinear_meeting_excess_le`, and for
physical cores `FourHeadCoreDeterminant.core_union_bound`). Put $s=n+4d-I$ (the core slack).
An overrun at $5k+j$ needs
$$
s\ \le\ 4j+q-1,\qquad\text{equivalently}\qquad Q(W)\ \ge\ 4d+1-4j-q .
$$
At $j=0$ this is the near-saturated quartet of [`eighth-rich-head-safety.md`](eighth-rich-head-safety.md#at-exactly-five-eighths),
with $s\le 4$.

**(T) Three collinear heads plus one transverse head.** Write the collinear heads as $a$,
$a+\Delta GP'$, $a+\Delta GQ'$ with $\Delta$ the primitive direction (degree $r\ge 1$), $G$ the
common factor (degree $g$) and $P',Q'$ coprime of degree $m'$, $g+m'\le d-r$. Let $\rho$ be the
number of points of $H$ on the three fibres $P'=0$, $Q'=0$, $P'=Q'$, and $\beta=\rho-2m'$ (the
*pencil benefit*). Pairwise overlaps lie on those fibres or on $G=0$ (where all three agree), and
the transverse head meets their union in at most $d+r$ sites
(`EighthCollinearOutlier.overlap`), so
$$
I\ \le\ n+d+r+\rho+2g\ \le\ n+3d-r+\beta
$$
(KERNEL-CHECKED, `TransversePencilBenefit.three_plus_one_core_bound` and
`three_plus_one_benefit`, over every finite field and every domain). An overrun at $5k+j$ needs
$\beta\ \ge\ k-4j-q+r$. With all deficits equal to one and $r\ge1$ this says the pencil has degree
$m'\in[k-4j,\,k-2]$ and its three fibres miss at most $m'+4j-k$ of their $3m'$ roots
(KERNEL-CHECKED, `fiveEighths_transverse_nearFull`); at $j=0$ no such configuration exists
(KERNEL-CHECKED, `fiveEighths_no_transverse`), and the profiles with $q\ge2$ at $j=0$ are below
budget by the label count (the collinear triple loses a slot on each of the $C-2d$ private sites
of its third head; WRITTEN PROOF, eighth-rich-head-safety.md, last case). For $j=1$ the pencil is
full of degree $k-4$, or has defect at most one at degree $k-3$, or at most two at degree $k-2$.
The incumbent has $\beta=3k/4$ and fails exactly at $j=k/16$.

**(F) Four collinear heads plus one transverse head.** At $5k$ these carry at most
$2{,}058{,}021{,}547$ labels (KERNEL-CHECKED, `EighthFourPlusOne.covered`, valid for every
$t\ge 3k$). Above $5k$ five cores near $t$ need the four collinear heads to have pairwise overlaps
close to their degree bound $d-r$, a pencil with four nearly full fibres (WRITTEN; the four-fibre
analogue of (T)); over $\mathbb C$ four full fibres occur only in degrees $2^a$.

With the residual allowance of the $5k$ allocation ($R=20{,}607{,}745$) throughout:

| $j$ | $e$ | $q_{\max}$ | (Q): $Q(W)\ge$ | (Q): slack $s\le$ | (T), $q=1$: $\beta\ge$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 671,088,640 | 5 | 536,870,904 $=4d-4$ | 4 | $k$ (impossible) |
| 1 | 671,088,641 | 5 | 536,870,900 | 8 | $k-4$ |
| 4 | 671,088,644 | 5 | 536,870,888 | 20 | $k-16$ |
| $k/32$ | 675,282,944 | 6 | 520,093,687 | 16,777,221 | $7k/8$ |
| $k/16-1$ | 679,477,247 | 7 | 503,316,474 | 33,554,434 | $3k/4+4$ |

At the top of the window the written allowance of
[`eighth-successor-tight-window.md`](eighth-successor-tight-window.md) (window W3,
$R=2{,}416{,}639$) gives $q_{\max}=6$ instead.

**The extremal values (core counts COMPUTED).** The planar cubic quartet of $\mu_{16}$, pulled back
to ratio $3/32$ and twisted, has $I=n+15k/4-6$ and first overrun $679{,}477{,}249$; the incumbent
3+1 has $I=n+15k/4-4$ and $679{,}477{,}248$. A saturated quartet of degree $k-1$ has $I=n+4d$, so
its cores reach $5k$; whether it overruns there depends on its number of distinct labels (§4).
One of degree $k-2$, sheared by $X$ as in `PlanarQuartetMass.mass`, would overrun at $5k+1$
(WRITTEN PROOF sketch, §4).

## 2. Lean: every open quartet at the lower end yields six interlocking two-full pencils

Module [`SaturatedQuartetSixPencils.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SaturatedQuartetSixPencils.lean),
KERNEL-CHECKED (wrapper OK; every headline theorem has one `#print axioms`, all three standard
axioms only). It holds over every field.

Notation: $W_0,\dots,W_3$ are polynomial pairs; $\Delta_{abc}$ is the three-line determinant; the
class $S_{ij}$ is the set of sites lying in exactly the two cores $i,j$; $N_{ij}$ is the locator
$\prod_{x\in S_{ij}}(X-x)$.

1. `four_term`: $\Delta_{123}=\Delta_{023}-\Delta_{013}+\Delta_{012}$.
2. `quartet_six_pencils`: for any four heads of degree $\le d$ with no collinear triple and any
   received pair, each triangle determinant is $R_\ell$ times the locators of the three classes
   of its triangle, with $R_\ell\ne0$ and
   $\deg R_\ell+(\text{number of those sites})\le 2d$; and there are $G_1,G_2,G_3$ with
   $$
   R_0N_{12}N_{13}-R_1N_{02}N_{03}=N_{01}G_1,\qquad R_3N_{02}N_{12}-R_2N_{03}N_{13}=N_{23}G_1,
   $$
   and the two analogous pairs for the classes $\{02,13\}$ and $\{03,12\}$. So each class lies in
   one fibre of a pencil whose two other fibres are full, twisted by the polynomials $R_\ell$;
   opposite classes share the cofactor.
3. `near_saturated_class_bound`, `near_saturated_quartet_six_pencils`: if
   $I+s=n+4d$, the six classes hold at least $4d-5s$ sites and the twists have total degree
   $\sum_\ell\deg R_\ell\le 10s$. `core_total_le`: $I\le n+4d$.
4. `five_eighths_exceptional_quartet`: on a domain of $2^{30}$ points, four heads of degree at
   most $2^{27}-1$, no three collinear, with $I\ge 1{,}610{,}612{,}728=n+4d-4$ (all exceptional
   profiles $(1,1,1,q)$, $q\le5$, at $671{,}088{,}640$ errors) satisfy the six twisted two-full
   pencil identities with twists of total degree at most $40$.
5. `saturated_layout`, `saturated_quartet_six_pencils`: at $s=0$ every site lies in one or two
   cores, every face has exactly $2d$ double sites, opposite classes have equal sizes
   $e_1,e_2,e_3$ with $e_1+e_2+e_3=2d$, and the twists are nonzero constants. Each class
   $S_{ij}$ then lies in a fibre of an honest two-full pencil of degree $2d-|S_{ij}|$.
6. `splitPencil_of_full_class`, `saturated_quartet_splitPencil`: if one class has the full
   size $d$, the domain carries a `SplitPencil` of degree $d$ (three disjoint full fibres). At
   production a saturated quartet with a class of size $2^{27}-1$ yields a split pencil of
   degree $2^{27}-1$ on $\mu_{2^{30}}\subset\mathbb F_{P_2}$.

Proof idea (WRITTEN PROOF, mirrored in Lean). At a site of $S_{01}$ the determinants $\Delta_{012}$
and $\Delta_{013}$ vanish, so `four_term` gives $\Delta_{123}=\Delta_{023}$ there. With the
factorisations this is $R_0N_{12}N_{13}N_{23}=R_1N_{02}N_{03}N_{23}$ at that site, and
$N_{23}\ne0$ there. Globally the four-term identity regroups as
$N_{23}(R_0N_{12}N_{13}-R_1N_{02}N_{03})=N_{01}(R_3N_{02}N_{12}-R_2N_{03}N_{13})$, and
$N_{01},N_{23}$ are coprime because the classes are disjoint. The twist budget comes from the
local inequality $10\,m\le 10+2[m=2]+4\sum_\ell\mathrm{charge}_\ell$ over the $16$ core masks and
the face budgets $\sum_x\mathrm{charge}_\ell\le 2d$.

What this does and does not do. It turns the only open sub-case of the $5k$ step into a precise
algebraic object: six two-full pencils on $\mu_{2^{30}}$ sharing four fibre blocks, with twists of
total degree at most $40$. Decomposable quartets (difference tuple factoring through a rational
cover of degree $\ge2$) already carry fewer than $2n$ labels, residual allowance included
(KERNEL-CHECKED for the abstract configuration, `CarbonMCAP2EighthCovers.no_proper_rational_cover`). It does **not** exclude the indecomposable
ones. At saturation a class of size $e<d$ gives a pencil of degree $2d-e\ge k$ and benefit $e<k$,
consistent with every proved or conjectured pencil bound (the conjectured pointwise benefit bound
of the cubic benefit report allows benefit $k$ at those degrees); a class of size $d$ is the full
split pencil of item 6, which the characteristic-zero classification excludes over $\mathbb C$ but
which is open in $\mathbb F_{P_2}$. The passage from an over-budget received pair at $5k$ to the
quartet is still the written reduction (the Lean assembly is at $5k-1$).

Validation (COMPUTED): on the $\mu_{16}$ cubic quartet of `SmoothPlanarQuartetSeed` the classes have
sizes $3,3,2,2,1,1$; the classes of size $3=D$ give the two full cubic pencils
$\{5,13,14\}/\{6,7,15\}$ on $\{0,2,4\}$ and $\{7,14,15\}/\{5,6,13\}$ on $\{8,10,12\}$, as item 6 predicts.

### 2b. Lean: the three-plus-one family reduces to the pencil benefit

Module [`TransversePencilBenefit.lean`](../../../ArkLib/Research/ProximityGap/Frontier/TransversePencilBenefit.lean),
KERNEL-CHECKED (wrapper OK, standard axioms only), over every finite field and injective domain.

1. `three_plus_one_core_bound`: three distinct collinear heads $a,b,c$ and a transverse head $z$,
   all of degree $\le d$. There are $G\ne0$ and coprime distinct nonzero $P',Q'$ with
   $\deg G+\max(\deg P',\deg Q')+r\le d$ and
   $|C_a|+|C_b|+|C_c|+|C_z|\le n+d+r+2\deg G+\rho$, where $r$ is the degree of the primitive
   direction and $\rho$ counts domain roots of $P'$, $Q'$, $P'-Q'$.
2. `three_plus_one_benefit`: $|C_a|+|C_b|+|C_c|+|C_z|+2\max(\deg P',\deg Q')+r\le n+3d+\rho$.
3. `fiveEighths_transverse_benefit`, `fiveEighths_transverse_nearFull`: on $2^{30}$ points with
   degree $\le 2^{27}-1$, if all four cores have at least $3\cdot2^{27}-j-1$ points (deficits one
   at $671{,}088{,}640+j$ errors) and $r\ge1$, the pencil has degree $m\in[2^{27}-4j,\,2^{27}-2]$,
   benefit $\rho-2m\ge 2^{27}-4j$, and its fibres miss at most $m+4j-2^{27}$ roots.
4. `fiveEighths_no_transverse`: at exactly $671{,}088{,}640$ errors no such configuration exists.

So at $5k+j$ the three-plus-one family is the statement "a coprime pencil of degree within $4j$
of $k$ has three fibres missing at most $4j$ roots in total", the pencil form (PB) of §5 at that
degree. For $j=1$ and degree $k-4=4(2^{25}-1)$ the pencil would be full, which the
characteristic-zero classification excludes (odd part $2^{25}-1$), so over $\mathbb C$ only the
defect-one and defect-two cases at degrees $k-3$, $k-2$ remain, and §4 reduces these further to
one-full pencils of degree $k-2$ (WRITTEN, via the parity lemma); in $\mathbb F_{P_2}$ all three
cases are open (transfer).

## 3. The first finite test of the quartet bound at rate 1/8

The threshold-law survey's quartet hypothesis QS (`surveys/2026-11-28-mca-threshold-law.md`, 2.0)
says a planar quartet of degree $D\le k-2$ has meeting excess at most $3D+3k/4$. Pulling a quartet
of degree $D_0$ on $\mu_M$ back along $x\mapsto x^{n/M}$, shearing by $X$ and twisting by a common
locator turns any violation on $\mu_M$ with $D_0n/M\le k-2$ into a production attack inside the
window (WRITTEN: the survey's twisted-quotient construction, section 1.1 (P4); its Lean form for
explicitly given heads is `PlanarQuartetMass.mass`). On $\mu_{64}$ ($D_0\le7$) a violation needs excess
$\ge 3D_0+7$, hence $D_0=7$ and saturation ($28=4D_0$); it would give an overrun at
$\le 675{,}282{,}945$, half the window (COMPUTED, `window_table.py`). The same holds on $\mu_{32}$ for
rate $1/4$ ($D_0=7$, which the survey flags at $\approx545{,}259{,}520$ for P2 1/4 and of which only the
sign-symmetric form was excluded).

**Method (exact over $\mathbb C$).** By item 5 a saturated quartet has a pattern $(e_1,e_2,e_3)$,
$e_1\ge e_2\ge e_3$, $e_1+e_2+e_3=2D$, and the pencils of the two largest classes are two-full
pencils of degree $m=e_2+e_3$ with third fibres containing $e_1$ grid points, whose full fibres
$E_{02}\cup E_{03},E_{12}\cup E_{13}$ and $E_{03}\cup E_{13},E_{02}\cup E_{12}$ cross with
intersections $e_3,e_2,e_2,e_3$. If $e_1=D$ the pencil is a full split pencil of degree $D$,
impossible over $\mathbb C$ for $D=7$ (the in-tree classification). We take the complete exact
two-full census of $\mu_M$ (the cyclotomic-unit linearisation of
`surveys/2026-11-29-cubic-benefit-char0.md` §4.3, scripts copied unchanged), match every crossing
pair of census pencils over the full affine orbits, and for each choice of the two test classes
first test the four remaining pencil conditions of item 5 (they hold over every field, so this
pruning loses nothing) and then solve the $4D\times(3D+3)$ linear system for one coordinate modulo
$p=2013265921$. The unpruned runs on $\mu_{32}$ and $\mu_{64}$ (pattern $6,6,2$) gave the same
rank-deficient systems. A
characteristic-$0$ quartet would give nullity at least $2$ there (nullity modulo $p$ is at least
the characteristic-$0$ nullity), and a nullity-$\ge2$ system is accepted only if the four triangle
determinants of a generic solution are nonzero.

| Domain, degree | Pattern | Census classes | Crossing pairs | $(E_{01},E_{23})$ choices | Pass the other four pencil conditions | Nullity $\ge2$ | Planar quartets |
|---|---|---:|---:|---:|---:|---:|---:|
| $\mu_{16}$, $D=3$ (validation) | 3,2,1 | 2 | 28 | 20 | 20 | 20 | **20** (the cubic quartet) |
| $\mu_{32}$, $D=6$ (validation) | 6,4,2 | 2 | 28 | 20 | 20 | 20 | **20** (its $x^2$ pullback) |
| $\mu_{32}$, $D=5$ | 4,4,2 | 113 | 498 | 4,888 | 28 | 28 | 0 |
| $\mu_{32}$, $D=5$ | 4,3,3 | 113 | 464 | 768 | 0 | 0 | 0 |
| $\mu_{32}$, $D=7$ | 6,6,2 | 7 | 44 | 592 | 4 | 4 | 0 |
| $\mu_{32}$, $D=7$ | 6,5,3 | 7 | 0 | 0 | 0 | 0 | 0 |
| $\mu_{32}$, $D=7$ | 6,4,4 | 7 | 224 | 26,640 | 0 | 0 | 0 |
| $\mu_{32}$, $D=7$ | 5,5,4 | 0 (no $(9,9,\ge5)$ pencil) | — | — | — | — | 0 |
| $\mu_{64}$, $D=7$ | 6,6,2 | 110 | 446 | 44,900 | 56 | 56 | 0 |
| $\mu_{64}$, $D=7$ | 6,5,3 | 110 | 0 | 0 | 0 | 0 | 0 |
| $\mu_{64}$, $D=7$ | 6,4,4 | 110 | 2,184 | 931,508 | 0 | 0 | 0 |
| $\mu_{64}$, $D=7$ | 5,5,4 | 2 (both $(9,9,5)$) | 0 | 0 | 0 | 0 | 0 |

Every rank-deficient system found is degenerate: its solutions are four collinear heads (all
triangle determinants vanish), and its solution space is $\langle f,Xf\rangle$ for one solution
$f$ of degree at most $D-1$ (COMPUTED, `degenerate_check.py`: all $28$ at $D=5$ and all $4$ at
$D=7$ on $\mu_{32}$, all $56$ on $\mu_{64}$).

**Result (COMPUTED).** There is no saturated planar quartet of degree $5$ or $7$ on $\mu_{32}$ over
$\mathbb C$ (for $D=5$ the patterns with $e_1=5$ would need a full degree-5 pencil, and $e_1\le3$ is
impossible), so QS holds on the 32-site quotient at rate $1/4$. **There is no saturated planar
quartet of degree $7$ on $\mu_{64}$ over $\mathbb C$** (all four patterns $(6,6,2)$, $(6,5,3)$,
$(6,4,4)$, $(5,5,4)$; $e_1=7$ would need a full degree-7 pencil), so QS holds over $\mathbb C$ on the
64-site quotient at rate $1/8$, the first quotient on which it has content. No production attack
below $679{,}477{,}248$ comes from a quartet pulled back from $\mu_{32}$ or $\mu_{64}$.

Both censuses used are complete for their range (no leaf exceeded the enumeration dimension $13$):
$(8,8,\ge6)$ on $\mu_{64}$ has $45$ full classes and $65$ classes with a six-point third fibre;
$(9,9,\ge5)$ on $\mu_{64}$ has exactly two classes, both with a five-point third fibre,
`{0,1,2,4,29,32,34,36,55} / {5,10,15,27,31,42,51,57,63}` on `{7,26,41,53,58}` and
`{0,1,2,12,17,32,33,34,49} / {6,14,16,30,38,44,46,48,62}` on `{8,20,24,28,36}`
(exponents of a primitive 64th root; the ratio is constant on the third fibre, also checked in
floating point). This settles at degree $9$ the question left open in
`surveys/2026-11-29-cubic-benefit-char0.md` §7 (odd-degree two-full maps on $\mu_{64}$ with exactly
five third-fibre grid points exist, sporadically, like the $(5,5,4)$ family on $\mu_{32}$); they
cannot cross, so pattern $(5,5,4)$ is empty.

**Saturated-quartet spectrum (CONJECTURED from these data).** Over $\mathbb C$, a saturated planar
quartet of degree $D$ exists on some $\mu_{2^\nu}$ only if $D=2^a$ or $D=3\cdot2^a$: the pullbacks of the
generic $D=1$ quartet and of the $\mu_{16}$ cubic quartet. This is the quartet analogue of the
full-fibre classification of split pencils; by item 6 its case "some class has size $D$" *is* that
classification. At production it would rule out the $s=0$ quartets at $671{,}088{,}640$ over $\mathbb C$
($2^{27}-1$ is odd); in $\mathbb F_{P_2}$ it is a transfer statement.

Scope. Over $\mathbb C$ only. A configuration of $\mu_{64}$ that exists over $\mathbb F_{P_2}$ but not over
$\mathbb C$ is not searched for; by the transfer heuristics of `grand-challenge-theory.md` §6 such
accidents at this size and $P_2\approx2^{159}$ are not expected, but nothing here proves it.

## 4. Why the lower end does not reduce exactly to one algebraic quantity

At P1 rate $1/4$ (`CarbonMCAP1QuarterCubicInterval`) an overrun forces exactly three collinear
heads, and both the cores and the labels are functions of one root score, so the threshold is an
explicit function of it. At P2 rate $1/8$ the lower end of the window is governed by planar
quartets, and the two directions do not meet:

* *Necessity* uses heads of degree $\le k-1$ and allows deficits up to $q=5$: an overrun at $5k+j$
  gives a quartet with $Q(W)\ge 4d+1-4j-q$ (WRITTEN PROOF at $j=0$; the structure of that quartet is
  KERNEL-CHECKED in §2).
* *Sufficiency* needs distinct labels. All foreign directions at one site are distinct at
  saturation (the triangle determinants have no roots off the double sites), but different sites
  can repeat a label, and only a shear by $X$ (degree $\le k-2$) removes that. So a saturated quartet
  of degree $k-2$ gives an overrun at $5k+1$ (WRITTEN PROOF via `PlanarQuartetMass.mass`: pick the
  shear and a coordinate change avoiding the finitely many bad values, balance the $4k+8$ singles),
  while a saturated quartet of degree $k-1$ fails at $5k$ only if its $20k+4$ fresh slots carry
  more than $2^{31}$ distinct labels.

Hence the bottom of the window is sandwiched, not pinned:
$$
\exists\ \text{saturated quartet of degree }k-2\ \Longrightarrow\ e^*\le 5k+1,\qquad
e^*=5k\ \Longrightarrow\ \exists\ \text{quartet of degree}\le k-1,\ s\le4 .
$$
For $j\ge1$ the 3+1 family enters with the pencil condition $\beta\ge k-4j$ (KERNEL-CHECKED in
the form of §2b). Over $\mathbb C$ its $q=1$ case at $j=1$ reduces to one-full pencils of degree
$k-2$ with defects $(0,1,1)$ (WRITTEN, over $\mathbb C$ only: the full pencil of degree $k-4$ is
excluded by the classification; a two-full pencil with a third fibre of at least $k-4$ points has
both exponent parities in that fibre, so by the parity lemma of
`surveys/2026-11-29-cubic-benefit-char0.md` §4.4 it is an $x^2$ pullback, impossible at the odd
degree $k-3$ and, after one descent, at degree $k-2$). That one-full case is an open case of the
cubic benefit report.

## 5. The theorem that would close the cell

**Closing theorem (CONJECTURED; each part is a precise statement about $\mu_{2^{30}}\subset\mathbb F_{P_2}$).**

* **(QB) Quartet bound**, in two parts.
  (QB-a) Every four polynomial pairs of degree $\le D$, $D\le k-1$, with no collinear triple have
  meeting excess at most $3D+3k/4$ (the survey's QS, extended to $D=k-1$). At $D=k-1$ this is
  $15k/4-3$, attained by the twisted cubic quartet without shear; at $D=k-2$ it is
  $15k/4-6=3(k-2)+3k/4$, attained by the sheared one.
  (QB-b) A planar quartet of degree $k-1$ with meeting excess above $15k/4-6$ has repeated foreign
  directions: against any received pair with cores $\ge t-D_i$, $D=(1,1,1,q)$, $4\le q\le 6$, at
  $e\le 81k/16-1$ it carries at most $B-R(e)$ distinct labels. (The unsheared twisted cubic is the
  model case: its directions factor through $x\mapsto x^{n/32}$.)
* **(PB) Pencil bound.** Every coprime $P,Q$ with $\max(\deg P,\deg Q)\le k-2$ satisfy
  $r(P)+r(Q)+r(P-Q)-2\max(\deg P,\deg Q)\le 3k/4$, with $r$ counting roots in $H$.
* **(FB)** The four-fibre analogue of (PB) for 4+1 configurations.
* **(EX) Extraction.** Through $679{,}477{,}247$ errors an over-budget pair has all but $R(e)$
  of its labels on at most five rich heads, with $R(e)$ small enough that $q_{\max}(e)\le 6$
  (KERNEL-CHECKED at $5k-1$ with $R=20{,}607{,}745$; WRITTEN with written geometric bridges at
  $5k$, $677{,}600{,}000$ and $679{,}477{,}247$, the last with $R=2{,}416{,}639$).

(QB), (PB), (FB) and (EX) imply that the first failing count is exactly $679{,}477{,}248$ (WRITTEN
PROOF SKETCH). Planar quartets: at $e\le 81k/16-1$ and $q\le6$ an overrun needs
$Q(W)\ge 15k/4+1-q$; (QB-a) leaves only $q\ge4$ with $Q(W)>15k/4-6$, which (QB-b) excludes. Three-plus-one: (PB) and
`three_plus_one_benefit` give $I\le n+15k/4-4$, so the cores need $q\ge5$; a deficit-five head
needs five fresh sites per label, and the label count of §1 (T) then drops to about $15.1k$
(deficient collinear head) or $12.6k$ (deficient transverse head), below $16k$ (an LP-type
estimate in the style of the threshold-law survey, not kernel-checked). Four-plus-one: (FB).
(QB-a) at $D=k-1$ restricted to $Q(W)\ge 4d-4$ is exactly what the lower end needs (no label
condition is involved there, since $4d-4>15k/4-3$): with it, $671{,}088{,}640$ is safe (CONDITIONAL on
the written reduction at $5k$). By §2 that part of (QB-a) is the non-existence of six interlocking
twisted two-full pencils of the stated shape with twists of total degree at most $40$.

Both (QB) and (PB) are instances of the transfer wall: over $\mathbb C$ they hold at every quotient
tested (§3 for the saturated part of (QB) on $\mu_{32}$ and $\mu_{64}$, which on $\mu_{64}$ is all of
its quotient content at rate $1/8$; the cubic benefit report for (PB) on $\mu_{64}$), and no characteristic-free proof can exist for the pencil form (small-prime
counterexamples, `surveys/2026-11-28-transfer-identities.md`).

## 6. Reproduction

All scripts are in `scripts/probes/p2_mca_eighth/` (Python 3, numpy).

| File | Purpose |
|---|---|
| `twofull_lattice.py`, `twofull_lattice6.py` | exact two-full census over $\mathbb C$ (copied unchanged from `scripts/probes/cubic_benefit_char0/`) |
| `twofull_census.py` | census driver keeping every class with $|A_3|\ge t_{\min}$ at chosen degrees, with a completeness counter |
| `quartet_search.py` | saturated-quartet search via crossing pairs of census pencils |
| `quartet_verify.py` | solution space, triangle determinants, realised classes and excess of a candidate |
| `degenerate_check.py` | checks that the rank-deficient systems are spanned by $f$ and $Xf$ |
| `window_table.py` | the integer bookkeeping of §1 and the pullback attack values |

```
python3 twofull_census.py 16 3 13 3,4,5 1 0
python3 quartet_search.py 16 3 3 2 1 census_n16_t3_m3-4-5_p0of1.json
python3 twofull_census.py 32 4 14 6,7 1 0
python3 quartet_search.py 32 5 4 4 2 census_n32_t4_m6-7_p0of1.json        # and 4 3 3
python3 twofull_census.py 32 5 14 6,8,9 1 0
python3 quartet_search.py 32 7 6 4 4 census_n32_t5_m6-8-9_p0of1.json      # and 6 6 2, 6 5 3, 32 6 6 4 2
for p in 0 1 2; do python3 twofull_census.py 64 6 13 8,9 3 $p; done          # about 3 min each
python3 quartet_search.py 64 7 6 6 2 census_n64_t6_m8-9_p*of3.json           # and 6 5 3, 6 4 4
for p in 0 1; do python3 twofull_census.py 64 5 14 9 2 $p; done              # 20-45 min each
python3 quartet_search.py 64 7 5 5 4 census_n64_t5_m9_p*of2.json
python3 degenerate_check.py quartets_n64_D7_662.json
python3 window_table.py
```
