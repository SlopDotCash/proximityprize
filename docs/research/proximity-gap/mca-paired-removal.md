# Dividing a replacement by the surviving factor

At $n=2^{30}$, $k=2^{29}$ and tolerance $2^{-128}$ on every injective
grid over a prime field of order at least the BLS scalar prime and every
positive width, **731465951 agreements suffice for Grand MCA safety**.
This gives 342275873 safe errors and first failure at least **342275874**,
one above [four caps](mca-four-caps.md). This written argument and its
exact replay leave the matching failure open.

There can be only one Bridge discard of index at least 30. Its
replacement either supplies a cheap extra equation for the survivor
or can be divided by the survivor before we use it. The latter option
leaves common zeros to account for. On these zeros one can compute
derivatives from the smaller equation, even when only the larger one
is known to have strict contact.

## Interpolation at the new count

Use [four caps](mca-four-caps.md) with $A=731465951$ everywhere,
including $\gamma=A-(k-1)$ and the descent charges. Keep all ordinary
and signed profiles. The minimum dimensions for Primary and individual
index-35 and index-34 replacements are respectively 4647459362755,
12622085924953 and 167553660589254. All other rounds remain positive.
For the independent [reciprocal columns](mca-infinity-determinant.md)
use the following order-two parameters and counts.
$$
\begin{aligned}
 (m,W,L,H,V)&=(1210000,553175,261323,139126000000,1648578),\\
 N&=14400191178320409243148361263,\\
 J&=13748962504993384433883681876882014,\\
 R&=4995440991646118586739903013291603,\\
 I&=5140907423451160862280728248960943,\\
 mAN-(k-1)J-nR+2I&=13360326059499121662343649853260.
\end{aligned}
$$
The largest ordinary ceiling is $145498431985567145044094631854498791443$.
We need only consider a survivor $G$ of actual triple $(h,7,3)$,
$7\le h\le631$. Write $a=1851-h$ and $U=10^{30}$.

## One section serving two factors

Let $F$ be the discarded factor of index $w\ge30$, if present. Use
the individual Replacement for $30\le w\le33$ or the corresponding
individual round for $w=34,35$. Both $F$ and $G$ are distinct
irreducible factors over the function field. Perform the division
test even if there are no regular assignments to $F$. Indeed the
positive dimension and the impossibility of two divisions depend just
on its caps and $\Delta(F)\ge D\deg_{\rm jet} F$, with $D=k-1$.

The test gives a nonmultiple $Q$ of $F$ that vanishes on every
assignment to $F$. It also vanishes on each assignment to $G$ where
$F$ evaluates nontrivially. At step zero both claims follow directly
from contact. At step one let $Q_0$ be the nonmultiple before
multiplying by the separant of $F$. Its weighted degree is strictly
below $mA-\Delta(F)-\gamma$ and it has local orders at least
$(m-\nu_y(F))_+$. On a regular $F$ assignment the sum of $\nu_y(F)$
on marked hits is at most $\Delta(F)+\gamma$ by the separant bound.
On any assignment where $F$ evaluates nontrivially the sum is at most
$\Delta(F)$ by the degree of that nonzero evaluation. Thus $Q_0$
vanishes in both situations. Set $Q=Q_0 F_{U_3}$ to include singular
$F$ assignments, preserving the caps and nondivisibility by $F$.

If $G\nmid Q$, use the ordinary prefix from four caps, paying the
Bridge removal as usual. The remaining regular $G$ assignments lie on
one of two proper sections of $G$, namely $Q$ and $F$. Use the ordinary
individual-chain bound with body $(631,7,3)$ for each and respective
section bounds $(1950,92,38)$ and $(1851,92,38)$. This costs at most
$26227407363042124151959121300492279461$ including the prefix.

Otherwise use $Q/G$ as the proper section of $F$ away from $G=0$.
Additivity of the caps and the third jet in $G$ allow the following
upper bounds, with no dependence on $h$.

| $w$ | Auxiliary caps after division |
|---|---|
| 30–33 | $(1943,85,35)$ |
| 34 | $(1895,85,35,18)$ |
| 35 | $(1866,85,35,18)$ |

The fourth entry is the maximum of $j+2\ell$. The original strict
factor for every witness is unchanged.

## Common zeros

It remains to charge $F$ assignments where $G$ also vanishes. Write
$g=(631,7,3)$ and $f=(1851,92,38)$ for upper triples. With the notation
of [the mixed graph proof](mca-infinity-determinant.md), the charge
apart from scalar roots is bounded by
$$
 4k^3 J_5((631,7,5);g,f)+2B_2 J_5((1851,92,40);g,f)<5000U .
$$

Indeed, on the reduced components of $G=F=0$ choose the active
equation from the derivative chain of $G$. The scalar roots at its
end are already reserved. Use the **large** base embedding for the
two proper boundaries. These are the active separant boundary and
the vanishing of a minimum-order generically nonzero jet partial of
$F$. Both sections fit since this embedding contains both equations
and their partials. On each boundary use the lower-dimensional
descent with the chain of $G$. This only requires vanishing on $G$,
not strict contact for $G$. The two Hilbert differences use the actual
degrees of $G$ and the upper degrees of $F$ in each embedding, then
positivity permits enlarging the first triple.

On the remaining open use the **small** base embedding $(631,7,5)$
and the separate projective line as in
[higher variations §2](mca-higher-variation.md#2-one-degree-bound-on-the-singular-and-order-two-pieces).
The active member and its graph involve only the chain of $G$, so the
graph costs at most four times the base degree. Retain the compatibility
tests and impose all jet partials of $F$ below its generic multiplicity,
with their total derivatives through the active order. Every such test
requires jets through six and total jet-plus-scalar degree at most 1851
before substitution. Clearing the small chain's denominators therefore
uses at most $7\cdot1851<k$ slots, since every letter is available in
the small embedding. Terminal tests cost at most $k$ as before.
The regular chart thus comes from $G$, while the radical and
persistence arguments use exactly the partials of the strictly assigned
$F$. Its multiplicity has been fixed by the second boundary. This is
the setting of the higher-variation proof with the two equations
distinguished. Three cuts give the first summand above.

## Totals

For the survivor retain the rescaled price $C_*(h,6)$ and allow $U$
for low orders and scalar roots. At indices 34 and 35 pay an additional
$474U$ for its singular exit and $5000U$ for common zeros. Use exactly
the mixed four-cap price with the reduced auxiliary in the table.
At index 35 the mixed coefficient before the three cuts is
$56429077388$ at $h=7$ and $40586948150$ at $h=631$.

For smaller indices use the full exit payment on the survivor as in
four caps. Write $L$ for the three-coordinate mixed price vector with
body $(a,85,29)$ and section $(2250,114,46)$. Write $R$ for the vector
with body $(a,85,33)$ and section $(1943,85,35)$. Use the old fixed
vectors for exit, Early including exit, Middle including exit and order
two. If there is no discard of index at least 30, take the coordinatewise
maximum of $L$ and those fixed vectors against $(a,85,35)$.
Otherwise for $30\le w\le33$ use
$$
 5000U+R\cdot(a,85,35)+5\max(0,L_3-R_3).
$$
Indeed $R$ dominates all fixed vectors and the first two entries of
$L$. At most five units of index remain after the large discard.
All comparisons hold at both endpoints and therefore throughout by
affineness. The height entries are constant so even after taking the
indicated maxima the upper totals before rounding are convex.

| Largest Bridge index | $h=7$ | $h=631$ |
|---|---:|---:|
| at most 29 | 153977206215193605328825105258697212972 | 152561579707646988414289499907992216346 |
| 30–33 | 153826791900547349133676764510782664299 | 152528959022020590852256803817249151379 |
| 34 | 153974543309815792687219102153532595028 | 152579102786519819558808215135627090682 |
| 35 | 154061373959004801130073777609356655017 | 152635851932648624003606601619896097686 |

All totals lie below the minimum budget
$154095187621958656428822154526901524485$. The smallest margin is
$33813662953855298748376917544869468$.

Run the [exact replay](../../../scripts/probes/probe_mca_paired_removal.py)
with the following command.

~~~sh
python3 -B scripts/probes/probe_mca_paired_removal.py
~~~

The script checks the profiles, two order-two counts, lattice
differences at two offsets and each price comparison. The use of
different equations for the chain and strict contact is a written
geometric argument.

## Formal scope

[The algebraic split](../../../ArkLib/Research/ProximityGap/Frontier/McaPairedRemoval.lean)
takes the contact consequences for the raw auxiliary as hypotheses.
It proves the effect of multiplying by the separant, the two possible
divisibility outcomes and the count without double charging common
zeros. [The price comparison](../../../ArkLib/Research/ProximityGap/Frontier/McaPairedRemovalPrice.lean)
proves the bound for each possible height in all four cases from the
specified mixed coefficients. The geometric arguments supplying
the contact and cost hypotheses are still written.
