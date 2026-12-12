# Splitting the last quarter-rate factor by weighted degree

At length $n=2^{30}$ and dimension $k=2^{28}$, on every injective grid
over a prime field at least as large as the BLS12-381 scalar field, at
every positive interleaving width and tolerance $2^{-128}$, the written
first-failure lower bound is **587,386,125**. This improves
[the capped rank result](mca-capped-rank.md) by **66,524** errors.
We prove safety at $A=486355700$ agreements, or $587386124$ errors.

The main difficulty occurs for an equation linear in the third
derivative. In the [signed determinant](mca-signed-minor.md), changing
the ratio of scalar height to contact order changes the sign of the
coefficient of the equation's weighted degree. A low height helps at
one end of the degree interval. A high height helps at the other.
The degree is fixed on the factor, so we can select the cheaper valid
equation for each interval. In particular, neither of the two tests
at height 158 passes across the whole interval. Splitting it lets us
use ordinary evaluations throughout.

The useful split starts at height 158. At height 157 a direct graph count
alone spends over 97 percent of the label budget. To cover both heights,
we have to limit what the earlier cuts spend. We assign witnesses to
individual factors before removing anything. Each discarded factor then
uses its own sequence of partial derivatives. This lets us include
singular assignments in the first cuts and save the cost of treating
the entire primary singular locus separately.

## 1. Setup and the two degree intervals

Use the scalar projection, original nonjoint supports, $A$ marked hits
per label and strict assignment of [third-order interpolation](mca-third-quotient.md)
§§1–2. Put $D=k-1$, $\gamma=A-D$ and $K=\mathbb F_p(X)$. We use
the notation of [the determinant comparison](mca-signed-minor.md) §1.
For scalar $Z$ and divided jets $Y_0,\ldots,Y_3$, caps $C=(H,V,W,L)$
bound the scalar-plus-jet degree, jet degree, derivative index and
third-jet exponent. Write $N(C),J(C)$ for population and total jet
degree, $R$ for the [free chart rank](mca-capped-rank.md), and
$\widehat C$ for dropping the second cap only. Write $(h,d,w,a)$ for
the actual four maxima on a polynomial and $\delta$ for the maximum
of site degree plus $D$ times jet degree. All five add on products.

Consider a remaining regular factor $f=SY_3+F$ at actual caps
$c=(h,10,4,1)$, $158\le h\le175$, $10D\le\delta\le11D$.
Use the signed comparison with $\mu=1$, $b=6$, $q_g=(m+i(6-g))_+$.
With primes denoting evaluation at $C-c$, we require
$$
 (N-N')[mA+i(D+5A-\delta)]+N'\delta-D(J-J')
 >
 n\max_{g\ge0}\{R(q_g;\widehat C)-R(q_g-g;\widehat C-c)\}.
$$
The result is a nonmultiple vanishing at the assigned witnesses.
This test uses the ordinary separant estimate for each of their contact
sums. It makes no assumption that the actual coefficients in different
jet layers saturate their degree bounds.

Let $Q=D+5A+18160000$. Multiply the six columns $m,W,L,V,H,i$
by eight, with no change to the given ranges.

| $h$ | $\delta$ | $m$ | $W$ | $L$ | $V$ | $H$ | $i$ |
|---|---|---:|---:|---:|---:|---:|---:|
| 158 | $[10D,Q]$ | 10000000 | 8623928 | 2335801 | 18113952 | 18118000 | 59496 |
| 159–175 | $[10D,Q]$ | 10000000 | 8550000 | 2335500 | 18134000 | 60000000 | 196200 |
| 158–175 | $[Q,11D]$ | 10000000 | 8349746 | 2381193 | 18176007 | 10000000000 | 450273 |

For each $g$, test both degree endpoints by affineness. In the last
two rows $H-175\ge\max(V,m+6i+W)$, so all the global and contributing
local layers fit the scalar cap before summing scalar powers. This
makes the margin at fixed $g,\delta$ affine in $h$ as well. In the
first row $h$ is fixed and we keep the height bound in the local rank
itself. The verifier enumerates respectively 176, 58 and 30 orders
from zero through the first zero cutoff. The smallest margin is
$1501672697781588150646517451988009355572023$, in the first row.
There is no need to assume a particular maximizing order. For example,
in the second row the maximum moves from six to four.

On $S\ne0$ eliminate $Y_3$ and clear $S^L$. Irreducibility and the
nonmultiple conclusion give a nonzero section. Its caps on the
remaining variables are bounded by $(x,y,z)=(H+174L,V+9L,W+L)$,
since each replaced letter formerly used $(1,1,3)$ and $S$ itself
fits $(174,9,1)$. Apply the single Hilbert difference of
[Hilbert cuts](mca-hilbert-cuts.md) §2 at $(174,9,2)$ and the
low-index recurrence of [adaptive contact](mca-adaptive-contact.md)
§4. The charge is
$$
 (48x+990y+7594z)(k+4)^3.
$$
The three coefficients are one quarter of the gradient of the
normalized four-volume $3c^2(2ab-b^2-ac)+7c^4/8$ at $(174,9,2)$.
The maximum charge, using the **scaled** caps, is
$96031524079613667289440526969552256000$. The proof uses a single
choice for the entire factor.

## 2. Producing the remaining factor

Here are the uniform profiles, with $V=\lfloor(mA-1)/D\rfloor$. Keep the listed cap $L$ in both the interpolation and the debit.

| Round | $m$ | $W$ | $L$ | $H$ | $V$ |
|---|---:|---:|---:|---:|---:|
| Primary | 60 | 46 | 12 | 2016 | 108 |
| Large32 | 61 | 47 | 13 | 2200 | 110 |
| Large35 | 60 | 46 | 12 | 2200 | 108 |
| Bridge | 70 | 54 | 14 | 2300 | 126 |
| Early | 119 | 92 | 30 | 3500 | 215 |
| Middle | 900 | 702 | 234 | 54000 | 1630 |
| Short | 12000 | 9870 | 2700 | 192000 | 21741 |
| Tall | 6000 | 4710 | 1290 | 8000000 | 10870 |

Here $\Delta(f)$ denotes the weighted degree $\delta$ and $g_x$ the chart order of the factor in question. The surplus $\Sigma=mAN-DJ-nR(m;C)$ for Primary is 79588367781232. Thus there is a nonzero primary with $\Delta<mA$ and contact at least $m$ at all sites. Strict assignment follows from additivity, and $\sum_I g_x>\Delta(f)$ forces the identity on the witness by root counting. Use the squarefree product of assigned order-three factors with assignments fixed. Keep scalar and lower orders separate. A strip $(x,y,z,r)$ means lower bounds on $(h,d,w,\delta)$ of $(x,y,z,rD)$. For each removal profile verify
$$
 \Sigma>\eta\sum_{a\ge1}N\left(H-ax,\min\left(V-ay,
 \left\lfloor\frac{mA-1-arD-(a-1)\eta}{D}\right\rfloor\right),W-az,L-a\right).
$$
Take $\eta=\gamma$ except for the restricted Tall strip below. Even a redundant last cap gives the displayed debit since each factor uses the third jet.

* Before Bridge, apply the removal test to the singleton consisting of the large factor if any factor has index at least 32. There is at most one since the total index is at most 46. At indices 32–34 use Large32 with $(11,11,32,11)$. At 35 or above use Large35 with $(12,12,35,12)$. These apply by $h\ge d\ge\lceil w/3\rceil$.
* Bridge on the remainder uses $(1441,1,3,4),(69,69,3,69),(8,8,22,8)$. The entry bound $g_0=(2016,108,46)$ drops to $g_1=(1440,68,21)$. At the exit pay for all singular assignments on the exit product and keep just its regular assignments.
* Early uses $(661,1,3,4),(37,37,3,37),(4,4,12,4)$ reaching $g_2=(660,36,11)$. Middle uses $(2,2,6,4)$ leaving index at most five and hence at most one factor.
* Short uses $(229,9,3,9),(155,23,3,23),(227,4,4,4),(191,8,4,8),(175,9,4,9),(169,9,4,10)$. Tall uses $(2,2,5,6),(2,2,5,4),(11,11,4,11),(146,10,4,11)$. Only the second Tall strip takes $\eta=2D/3$ and only through $\delta=4D+3\eta+2$. This is the integer consequence of $3\sigma_P\le4(\delta-D)$ on one strict regular factor in mca-adaptive-contact.md §3.
* Use the ordinary adaptive comparison of mca-adaptive-contact.md §2 with $(m,W,H,i,b)=(3000,2520,12000,42,5)$ at $169\le h\le175$, $d\le9,w=4,9D\le\delta\le10D$. Use §1 above on $158\le h\le175$, $d=10,w=4,10D\le\delta\le11D$. For the traversal, if the union leaves any gap from $\max(4,d)D$ upward, allow the full direct price at that triple.

The fourth cap in the debit is necessary for these comparisons.
With the same source, changing only the starting cap of the debit from
2700 to 3290 for Short at $(175,9,4,9)$ gives a negative surplus
$-18013475797696628216141196900$. For Tall at $(11,11,4,11)$
changing 1290 to 1570 gives $-42934718809781562484620207008$.

The initial removal and Bridge also have to cover singular assignments. For the current product $G$ let $S_G$ be its last partial. This is coprime to every factor by squarefreeness and last degree below $p$. If there is no regular assignment, cut by $S_G$ itself. Otherwise a strict regular factor is present and has degree at least $4D+3$ by mca-third-quotient.md §2. Start from the full uniform space. At step $a$ require caps $C-a c(G)$, degree below $mA-a(\Delta(G)+\eta)$ and remaining local orders $(m-ag_x(G))_+$. If all are multiples of $G$, divide by primitivity, then intersect with the next degree bound, costing at most $\eta$ per remaining monomial. Orders add. The strips bound the sum of all losses while the cap spaces eventually vanish. Hence some step gives a nonmultiple $Q_0$. At step zero it vanishes at all assigned witnesses. At positive step it vanishes at the regular ones by summing contact, so use $Q_0 S_G$ to include the singular ones. The division already freed sufficient caps. Delete just one missed factor and recompute. If Bridge stops with its target caps, pay $S_G$ on each retained factor just for its singular assignments. If all remaining assignments are singular before the target is reached, the cut by $S_G$ ends the process, with no survivor. Every further subproduct retaining a regular assignment's factor stays regular there.

## 3. Degree accounting by individual chains

Use the notation
$$
 J(l;g,u)=D_gD_uP_5(l+(0,0,2))/20,\quad
 P_5(a,b,c)=[360(2ab-b^2)c^3-330ac^4+85c^5]/216.
$$
Here $l$ is a triple **before** adding the two index units. $u$ is an upper bound on the section caps. If each discarded factor fits $l$ and the sum of their actual triples is at most $g$, charge $J(l;g,u)$ for their total base degree. The two-difference argument of [Hilbert cuts](mca-hilbert-cuts.md) §2 uses the actual triple for each first equation. The overlap of the two spaces of multiples is bounded by the doubly shifted population by coprimality. The degree-three term is unaffected by periodic terms of degree at most two. Linearity in the first direction and positive coefficients checked separately permit the sum and enlargement.

**Why $l$ can be smaller than $g$.** On each section $f=B_f=0$ use the chain starting at that very $f$, even when the section was produced from a larger product. Every witness being charged there had strict assignment to $f$. All members of the chain and one chosen minimum nonzero jet partial of $f$ on each component fit the individual base embedding. In particular the argument never takes derivatives of the section $B_f$ and never embeds an entire larger product into the smaller box. Charge the scalar end of each chain individually.

For details, on a reduced three-dimensional component take the last identically vanishing chain member $R$ before the first generically nonzero derivative in its highest jet. Remove the zero boundary of that derivative and the boundary of one generically nonzero jet partial of $f$ of minimum order. Existence follows by Taylor expansion and coprimality of the jet coefficients over $K[Z]$. Each boundary costs its component degree times $B_2$ below by the original chain descent of [third-order interpolation](mca-third-quotient.md) §4. On the complement use [higher variations](mca-higher-variation.md) §§1–2 with one factor. The Segre graph of the next derivative of $R$ costs at most four times the component degree, with the two shifts fitting $l_3+2$ for the index entry $l_3$. Even when the active order drops, retain the old higher jets, adjoin a fresh graph coordinate and impose compatibility. For active order $j$ impose the lower partials of $f$ through $j$ total derivatives and Taylor equations at $k,\ldots,k+j$. The numerator recurrence uses products of base sections and line sections, so no integer decomposition at a new index is invoked. Clearing the short compatibility and partial equations uses at most $7l_1<k$ in each degree, with $l_1$ the height.

The higher-variation rank argument applies on this open because the multiplicity of the assigned factor equals its generic multiplicity there. Deficient fixed-scalar rank gives a stabilized derivative row span and a nonzero polynomial variation in the radical of the first nonzero jet form, contradicting strictness. Generic proper cuts therefore suffice down to curves. The extra iterate ensures persistence on common curves, and $kl_1\ge n-A+1$ pays for an affine family on a varying scalar curve. This gives the cost multiplier $4k^3+2B_2$ for the first sections including singular assignments. For later regular removals use $4k^3$ by the ordinary strict rank and persistence argument. In both cases the rank is taken on the ambient graph before restriction.

Set $\theta=kn/A$, $B_1=2\theta+1$, $B_2=3\theta^2+B_1$. For $(a,b,c)=(2016,108,48)$ use $P_0=2ab-b^2$, $P_1=3c(P_0-ac)+c^3$, $P_2=3c^2(P_0-ac)+7c^4/8$. Allow
$$
 E_0=\left\lceil24a+P_2(4k^3+2B_2)+P_1B_2+P_0B_1\right\rceil .
$$
This is the lower-order bill from mca-higher-variation.md §2 plus ample scalar allowances. There are at most 15 individual third-order chains since each factor spends at least three index units. Three lower chains and the pure scalar factors fit in the remaining allowances. Each assigned third-order factor receives at most one first section. Later cuts are on regular assignments.

Write $u_R=(H,V,W)$ from each uniform row. For base degrees $F,E,M$ for the first sections, Early and Middle respectively the prefix costs
$$
 E_0+\lceil(4k^3+2B_2)F\rceil+\lceil4k^3(E+M)\rceil .
$$
Use the following two cases after Middle, without changing any earlier decision.

1. Without a survivor of $w=4,d\ge10,h\ge154$, take $F=J(g_0;g_0,u_{\rm Bridge})$, $E=J(g_1;g_1,u_{\rm Early})$, $M=J(g_2;g_2,u_{\rm Middle})$. Both Large profiles fit Bridge.
2. With such a survivor reserve $(154,10,4)$ throughout. Let $j$ be the index of the initially removed large factor or zero if absent. Thus $j=0$ or $32\le j\le42$. Put $a_*=(1440,68,\min(21,46-j))$. Start $F$ with $J(a_*;a_*,a_*-(1,1,3))$ for the exit separant alone. This charge includes the survivor's own singular assignments. If $j>0$, add $J(b_*;b_*,u_{\rm Large})$ for $b_*=(1862,98,j)$ using the appropriate Large row. For $j\le39$ let $x,y,z$ be $g_0,g_1,g_2$ respectively minus the reservation with each remaining index capped by $42-j$. Add $J((x_1,x_2,\min(31,x_3));x,u_{\rm Bridge})$ for the actual Bridge discards. Set $E=J(y;y,u_{\rm Early})$, $M=J(z;z,u_{\rm Middle})$. For $j\ge40$ there is no room for a further order-three discard, so omit those three terms.

The reservation follows by additivity since the survivor was present in every round. The exit separant bound uses the actual exit product before discarding factors without further regular assignments. The cap 31 applies to each remaining factor after the initial large-factor removal. This is where the individual chains matter.

## 4. Coverage and replay

The Short and Tall alternatives cost $\lceil4k^3J(g_2;g_2,u_R)\rceil$.
The degree-nine adaptive test uses the original dilation in $(660,36,12)$
since the actual index is four. All three prices are below $28\cdot10^{36}$.

Use [higher variations](mca-higher-variation.md) (4) for the remaining
direct counts. Set $a=\max(h-1,3,\lceil(n-A+1)/k\rceil)$,
$b=\max(d-1,2)$ and $c=w-2$. The price is
$(k+4)^4[3c^2(2ab-b^2-ac)+7c^4/8]$. The verifier takes
$3\le w\le5$, $\lceil w/3\rceil\le d\le36$, $d\le h\le660$,
and unions all the applicable intervals from $\max(4,d)D$ through
the BLS scalar prime, beyond the primary weighted cutoff. In the
two groups 54,381 and 13,689 triples are checked. Respectively
12,688 and four require a direct price, all with $w\le4$. In the
second group those four are the heights 154 through 157 at $d=10,w=4$.

| Reservation | Before final alternative | Largest final charge | Budget left |
|---|---:|---:|---:|
| None | 6911318878330336878777222759928940205 | 146557779864528127114363973087370560000 | 626088879100192435680958679602024280 |
| $(154,10,4)$ | 3446118451770338700002536426902857251 | 150545464089567367588530753053752640000 | 103605080620950140288865046246027234 |

Both maxima in the third column are direct, at $(153,10,4)$ and
$(157,10,4)$ respectively. The minimum sponsor allowance is
$\lfloor P_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$.
Both totals fit, giving the claimed first-failure bound.

Run [the verifier](../../../scripts/probes/probe_mca_quarter_minor.py)
with `python3 -B scripts/probes/probe_mca_quarter_minor.py`. This checks
the arithmetic. The geometric arguments remain written proofs. The
opposite endpoint and exact threshold are still open.
