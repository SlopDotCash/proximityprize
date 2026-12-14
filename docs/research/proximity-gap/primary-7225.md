# Half-rate reduction at 722,500,000 agreements

Take one centre, any injective grid of length $n=2^{30}$ over a prime
field of size $p\ge P_{\rm BLS}$, message degree at most $D=2^{29}-1$
and any positive interleaving width. Set $k=D+1$, $A=722500000$ and
$\gamma=A-D+4=185629093$. If more than $\lfloor p/2^{128}\rfloor$
messages agree at least $A$ times, then after scalar packing **one
irreducible fourth-order equation** carries at least
$$
 146759943553630590310599705471681762236
$$
distinct regular trajectories with four independent Taylor tail
differentials. These are the 36 possible triples of last degree $q$,
derivative weight $w$ and total jet degree $d$ left by this written
reduction. Terminal population estimates are separate.

| $q$ | $w=8$ | 9 | 10 | 11 |
|---|---|---|---|---|
| 1 | 21–33 | 24–30 | 22–27 | 22–23 |
| 2 | | | 22–27 | 22–23 |

## Two choices of marking size

Apply the [residual census](residual-synthesis.md) directly to
this list with the smaller requirement $A_0=722000000$. All its
proper sections, individual contact estimates and split exclusions
apply. In particular the [weight-nine quadratic](mixed-quadratic-layers.md)
uses [leading misses](leading-misses.md) with misses counted outside
an $A_0$ marking, including unused hits. There is no need to transfer
an excess or a count of high misses from a larger marking. After the
census one irreducible $H$ carries at least the stated population
and its triple belongs to the 268 alternatives there. Every one
of those trajectories still has at least $A$ hits.

Choose one [maximizing cofactor](critical-product.md#one-cofactor-for-all-choices-of-hits)
for $H$ from the free source of order $m=480000$, discounted degree
below $mA$ and caps $(353662,646316,66060,2269006)$ on weight,
total degree, last degree and grade. Grade on a monomial of total
degree $t$ and positive-slot degree $x$ is $3t+2x$.

By [regular differential cuts](primary-w-half.md#regular-proper-sections)
the population on this proper cofactor section is at most
$$
 \max_{4\le w\le17}
 \left\lceil Q_3\phi(\max(d_w,w+1),w;646316,353662)\right\rceil
 =2658162900055927722120465083834651990
$$
at $w=15$, with $Q_3=8(k+80)^3/3$ and $d_w$ from
[active products](active-products.md). The caps fit below $k-2600$
and $mA+5<\lfloor P_{\rm BLS}/2^{128}\rfloor$.
Thus at least one regular trajectory lies outside that section.
Using $A$ hits of this witness forces $H$ to be critical for the
new source at spacing $\gamma$. This conclusion concerns the
factor alone. **No trajectories are discarded** in this step.
The conclusion need not give a new excess bound on trajectories
inside the section.

## Degree cutoffs

Use the two [contained supports](primary-7228.md#population-and-cofactor-supports)
with surpluses recomputed at $A$. They test the same source.

| Row | Weight | Degree | Last degree | Grade | $mAZ-DP+U-nR$ |
|---|---:|---:|---:|---:|---:|
| L | 353662 | 645846 | 66060 | 2264404 | 12757036155549714715410235225433569218 |
| X | 349056 | 646316 | 56878 | 2269006 | 11827446378078596948677226824400525978 |

For $H$ use the
[height refinement](primary-w-half.md#which-factors-can-remain)
at spacing $\gamma$ with slope $d+1/3$ since $3\gamma>D$.
Use grade shift $\max(3d,5\lceil w/4\rceil,5\lceil(w-q)/3\rceil)$.
Row L for $q=1$ and X otherwise give these upper bounds.

| $q$ | $w=8$ | 9 | 10 | 11 | 12 | 13 | $\ge14$ |
|---|---|---|---|---|---|---|---|
| 1 | 33 | 30 | 27 | 23 | 17 | 11 | 4 |
| 2 | | | 27 | 23 | 18 | 11 | 4 |
| 3 | | | | | | | 3 |

At one degree above each entry the ceiling of surplus divided by
shifted mass exceeds $\gamma$ by at least 274286. Increasing degree
or weight at fixed last degree only shrinks that mass.
Intersecting these caps with the 268 triples gives the opening table.

The [verifier](../../../scripts/probes/fourth_order_lists/primary_7225.py)
recomputes the new thresholds at two specializations and checks the
intersection using the residual census as input. It exposes the
triples as `TERMINAL` in $(q,w,d)$ order. An optional larger agreement
count recomputes the surplus, the height cut and the spacing cap at
that count. The verifier first applies the default reduction, then
tests lower degree cutoffs in each surviving row with a fresh witness
for the same factor. At $722600000$ the six respective upper bounds
are $30,27,24,21$ for $q=1$ and $23,21$ for $q=2$, leaving 19
triples. These tests suffice without searching lower still. The witness argument applies
unchanged since $3\gamma>D$ and $mn+5<\lfloor P_{\rm BLS}/2^{128}\rfloor$.

    python3 -B scripts/probes/fourth_order_lists/primary_7225.py
    python3 -B scripts/probes/fourth_order_lists/primary_7225.py 722600000
