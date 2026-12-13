# Regular linear factors of weights eight and ten at 723,050,000 agreements

Fix any injective grid of length $n=2^{30}$ over a prime field of
size at least the BLS scalar prime, one centre, and any positive
interleaving width. Use [scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
over $F$. Put $k=2^{29}$, $D=k-1$, $A=723050000$ and
$\gamma=A-D+4=186179093$.

Let $H$ be primitive, irreducible over $F(X)$ and linear in $Y_4$.
The table bounds **all regular trajectories** on $H$ of degree at most
$D$ having at least $A$ hits. Here $d$ is total jet degree, $w$ is
derivative weight and $(v,W)$ sums the degree and weight caps of
the proper sections. The population includes any exceptions.
There are no additional contact, grade or excess restrictions.

| $d$ | $w$ | Aggregate $(v,W)$ | Test | Floor | Population at most |
|---:|---:|---:|---|---:|---:|
| 17 | 8 | (265280,144184) | Eight ranges | 28 | 10673717648212172873668208086846590 |
| 18 | 8 | (3400000,1965150) | Signed | 28146 | 153272874250555321089357132102826666 |
| 19 | 8 | (3400000,1947150) | Signed | 81401 | 161171733123301019866455019537706666 |
| 20 | 8 | (3400000,1947150) | Signed | 190322 | 170273715509565159641408331791786666 |
| 21 | 8 | (322023,176511) | Uniform | 3384 | 16349617613330807753118896294677333 |
| 8 | 10 | (3400000,1550000) | Signed | 275684 | 134037104262242324600261661108622222 |
| 9 | 10 | (3400000,1550000) | Signed | 218923 | 152155847785896381246153526358755555 |
| 10 | 10 | (10625,4843) | Signed | 50653 | 532062090134836275832013112895004 |
| 11 | 10 | (322023,176511) | Uniform | 10238 | 20012782349756601781882425348811349 |

These are separate written bounds per factor. A global safety proof
must supply the reduction to these cases and account separately for
singular solutions and any other factors.

## Inherited comparisons

For $(17,8)$ choose just 722000000 hits and apply the
[eight-range proof](seventeen-ranges.md). Its smallest interpolation
floor is 28 at that lower agreement count. There are eight sections
of caps $(33160,18023)$ and at most 14 excluded roots.

For the six signed rows keep all supports, prices and intercepts
of [the earlier comparisons](linear-w-half.md#six-single-comparisons).
For every exact grade and contact the orders $b-\alpha g$ are fixed,
as are the ranks. The signed difference has slope
$(b-\alpha)(Z-Z')>0$ in the hit count because $\gamma$ also rises
by one per hit. Dividing by that same slope, the floors decrease by
exactly 10000 from 723060000. The slope in discounted excess stays
nonnegative. The positive floors give one proper section per row,
without exceptions.

## Two uniform comparisons

Use the support
$$
 (m,W,v,c,C)=(240000,176511,322023,33030,1131402)
$$
for order, weight, degree, last exponent and grade $3t+2x$, where
$t$ is total degree and $x$ counts positive-slot letters. For its
jet count $Z$, [triangular rank](triangular-contact.md#formula) $R$
and surplus $S=mAZ-\sum(Dt-w_{\rm mon})-nR$, the exact values are
$$
 \begin{aligned}
 Z&=410234588811042184976017,\\
 R&=26113052380323436437190613404,\\
 S&=251516640098323222004762956984348394 .
 \end{aligned}
$$
Here $w_{\rm mon}$ is the weight of each monomial. Let $\mathcal L$
sum the counts after subtracting $j(w,d,1,3d)$ from the four caps
for all $j\ge1$. This bounds the layers with actual grade since
$\deg_{3t+2x} H\ge3d$. The sums are 1349149383711812635744129502
for $(21,8)$ and 1345524684097302739380406288 for $(11,10)$.

By the [separant estimate](dual-sixteenth.md#the-dual-comparison),
on any $A$ hits the sum of the forward orders $g_a$ is at most
$\Delta+\gamma$, where $\Delta$ weights $X$ by one and $Y_i$ by
$D-i$. In the [signed quotient](tilted-sixteenth.md#signed-quotient)
take orders $(m-jg_a)_+$ and cutoff $mA-j(\Delta+\gamma)$ at step
$j$. Summing through the first empty support telescopes the exact
ranks and cancels $\Delta$ as in the
[range argument](seventeen-ranges.md#interpolation-in-each-range).
The floors of $(S-\gamma\mathcal L)/(mZ)$ in the table are positive.
Thus each case admits one proper section without exceptions.

## Population charge and replay

Apply the [regular open calculation](seventeen-ranges.md#population-on-the-regular-open-set)
with filtration pair $(E,G)=(d-1,w-3)$. Indeed $H_{Y_4}$ omits
$Y_4$ and has caps $(d-1,w-4)$. Both the scaled derivation and the
Taylor numerator recurrence therefore add at most $(E,G)$.
The [mixed degree](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product)
has positive auxiliary coefficients since $E\ge G\ge4$.
At $E=G=7$ the extra truncated fifth power in the
[volume formula](filtered-incidence.md#initial-equations-and-the-exact-leading-term)
has zero second derivative, so the same formula applies. All initial
levels are below $k-2600$, $6A\ge n$ and $10(A-k)\ge n$.
Each section costs at most
$$
 \left\lfloor (k+80)^3\Phi(E,G;d,w;v,W)\right\rfloor
$$
using its individual caps, with the quantity before rounding below
the characteristic. The first row sums eight rounded charges and
adds 14 once.

The [verifier](../../../scripts/probes/fourth_order_lists/linear_last_half.py)
checks both uniform comparisons, transfers the six recorded signed
floors and checks all charges. Include the flag to recompute the
inherited Newton and signed certificates as well.

    python3 -B scripts/probes/fourth_order_lists/linear_last_half.py --full
