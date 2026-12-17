# Rank covers on the exact half-rate shell

Take $n=2^{30}$, $k=n/2$, $D=k-1$ and $A=549453955$. A support
representation assigns a nonzero row to each listed message. Its
nonzero coordinates must be actual agreements with the received
word. Full support means every agreement is represented.

We give two single-centre sublists with **exactly $A$ agreements**
per message on the multiplicative grid. The first works at every
sponsor prime admitting the grid. Even after deleting up to
$8388607$ hits per message, **any rank-21 cover needs at least
$2^{96}+1$ pieces**. The second, on the BLS scalar grid, forces
full-support rank **67108864**. These are obstructions to universal
low-rank representations. Both displayed sublists are below the BLS
budget. Whether some received word has an over-budget list at $A$
remains open.

All lower bounds allow arbitrary nonzero entries over any field,
overlapping covers and new representations on each piece. Scaling
the input transports the examples to cosets. Repeating the scalar
word gives them at every positive width.

## A binary family on 256 fibres

Write $h=n/256$, let $\zeta$ generate $\mu_{256}$, and label the
fibres by $Y=X^h$. As in the [pole construction](pole-palette.md),
use all labels except $1,-1$ as ordinary labels. Index their inverse
pairs by $w=1,\ldots,127$, putting $a=128-w$. Take both
$\zeta^{\pm a}$ for $w=125,126,127$. For the other 124 pairs take
$\zeta^a$ at bit zero and $\zeta^{-a}$ at bit one. The selected set
$T$ has size 130. Use all bit vectors satisfying
$$
 \sum_{w=1}^{124} w b_w=33\pmod {256}.
$$
By successively adding each weight or skipping it in a residue
table, their number is $M=2^{116}+1024$.

Let $L_T(Y)=\prod_{v\in T}(Y-v)$. Flipping a zero bit multiplies
$L_T(0), L_T(1), L_T(-1)$ by $\zeta^{2w},\zeta^w,-\zeta^w$,
respectively. Thus the first two values are fixed and the last
has at most two possibilities. Take $R$ equal to any one locator.
The polynomials
$$
 Q_T=(R-L_T)/(Y(Y-1)),\qquad f_T(X)=H(X)Q_T(X^h)
$$
have degrees at most $127$ and $128h-1$ respectively, with $H$ the
monic locator of $h-1$ points over 1. On ordinary fibres prescribe
$H(x)R(Y)/(Y(Y-1))$. This gives exactly the selected fibres,
distinguishing every message. Over 1 prescribe zero at the roots
of $H$. At the remaining site choose a symbol outside all the
$f_T$ values, possible since $M<p$. This avoids any assumption
about the derivative at the pole. Over $-1$ reserve 132 disjoint
sites per possible value $v=L_T(-1)$ and prescribe
$H(x)(R(-1)-v)/2$ there. Avoid all message values elsewhere on
that fibre. The hit count is
$$
 130h+(h-1)+132=A .
$$

## Counting the pieces

Suppose at most $m$ selected singleton fibres per row lose every
nonzero entry. In particular $m=\lfloor(A-b)/h\rfloor$ suffices
for rows having at least $b$ nonzeros. Say a bit is represented
if some entry survives in its selected fibre.

The general splitting argument is stated in
[`BinarySupportRank.bound`](../../../ArkLib/Research/ProximityGap/Frontier/BinarySupportRank.lean)
with a supplied cap on the number of rows compatible with a single
pattern. Take its read maps to be projections onto the two fibres
of each singleton pair.

Within a rank-$r$ piece, whenever both signs of one bit are
represented among the rows, split by the actual bit, assigning
even the rows missing that bit. Both children have smaller rank.
Indeed each child is zero at a coordinate nonzero on a row of the
other child. Since all rows are nonzero there are at most $2^{r-1}$
terminal pieces. Each terminal piece admits one vector $u$ consistent
with every represented bit. Its rows have Hamming distance at most
$m$ from $u$.

The [Lean rank argument](../../../ArkLib/Research/ProximityGap/Frontier/BinarySupportRank.lean)
proves this splitting bound and sums it over overlapping covers.
Take the two linear maps for a pair to be restrictions to its
fibres, and the subspace on each piece to be the span of its rows.
The theorem `one_omission` also proves the population bound when
at most one chosen block can be absent, using injective labels
and their residue modulo 256. For larger numbers of omissions we
derive a bound $L_m$ on compatibility with any given vector $u$.

Differences from $u$ are subsets of the 124 residues
$(1-2u_w)w$ summing to a fixed residue $c$ modulo 256. No residue
is zero and no two are equal or opposite. There is at most one
choice of size zero or one. For $m=2$, append a zero residue
to each singleton, so all nonempty choices become pairs out of
125 residues. Each element determines its partner. There are at
most 62 pairs, and if the empty set works no pair works.

For $m=3$ let $S$ consist of the 124 signed residues together
with zero. Append zero to the two-element choices. Each choice
of size two or three now gives six different ordered triples of
elements of $S$ with sum $c$. To bound their number let
$z=\exp(2\pi i/256)$ and $F_t=\sum_{a\in S}z^{at}$.
For $t=1,\ldots,255$ the real part has magnitude at most four,
since $1+2\sum_{j=1}^{127}\cos(2\pi jt/256)+(-1)^t=0$ and the
last three terms of the cosine sum are omitted. For $b=\gcd(t,256)$
the imaginary part has magnitude at most
$$
 \tfrac12\sum_{j=0}^{255}|\sin(2\pi jt/256)|
 = b\cot(\pi b/256)\le 256/\pi .
$$
The inequality before the sum uses one representative of each
opposite pair. The equality follows by summing the geometric
series over the positive half-period. Thus $|F_t|<82$ for
nonzero $t$. Orthogonality gives $\sum_t|F_t|^2=256\cdot125$.
The number of ordered triples, allowing repetitions, is at most
$$
 \frac{125^3+82(256\cdot125-125^2)}{256}
$$
by Fourier inversion and the triangle inequality. Divide by six,
round down and add one for the empty or singleton choice. This
gives $L_3=2146$. Each rank-$r$ piece has at most $2^{r-1}L_m$
members.

| $m$ | $L_m$ | Minimum pieces required at rank 21 | Minimum pieces required at rank 24 |
|---:|---:|---:|---:|
| 0 or 1 | 1 | 79228162514264337593543950337 | 9903520314283042199192993793 |
| 2 | 62 | 1277873588939747380541031458 | 159734198617468422567628933 |
| 3 | 2146 | 36918994647839859083664469 | 4614874330979982385458059 |

These are lower bounds $\lceil M/(2^{r-1} L_m)\rceil$. In particular
$m\le3$ holds for any support larger than $D$. For a support with
strictly fewer than $166\cdot4513044/(167-j)$ deletions, $m\le1$
through depth $j=77$ and $m\le2$ through depth $107$.

## Rank of the entire binary family

For $m\le1$ the count alone implies rank at least 118. Even for
arbitrary supports larger than $D$ the rank is at least **116**.
Reserve the nine weights $1,2,4,8,16,32,64,124,7$. Their subset
sums cover every residue, so every pattern on the other 115 bits
occurs. Each row has a nonzero entry on these free pairs since
$A-115h<k$. Project onto those pairs. Select a nonzero column,
then a row prescribed to avoid its label, then a nonzero column
on this row, and continue avoiding all previously selected labels.
The columns use distinct pairs, and the resulting minor of order
115 is triangular. One more row avoiding all chosen columns is
still nonzero on the projection and is independent of those rows.

With full support the minimum rank is **exactly 122**
over the sponsor field. Start at the vector whose one bits are
$4,5,6,10,20,40,80,124$, of sum 33 modulo 256. Write
$\delta_w=(1-2b_w)w$. For each $w=4,\ldots,124$,
$-\delta_w$ is a subset sum of the preceding signed weights,
as verified by the integer recurrence in the probe. Flip $w$ and
such a subset to obtain a new row. Process $w$ in descending order,
taking a column in its flipped fibre. Every later row misses that
column. Finish with the initial row and any hit, giving order 122.

For the upper bound take the monic locator
$C_T(Y)=\sum_{j=0}^{124} c_jY^j$ of the 124 omitted ordinary labels.
Its values $a=C_T(0)\ne0$ and $b=C_T(1)$ are fixed since $C_T L_T$
is fixed. A third relation comes from choosing one of two reciprocal
roots at each weight. For the omitted root $r_w$ of pair $w$,
the sum $S=\sum_w(r_w+r_w^{-1})$ is independent of all choices.
The leading and trailing coefficients satisfy
$c_{123}=-\sum_w r_w$ and $c_1=-a\sum_w r_w^{-1}$.
Thus the three homogeneous linear conditions are
$$
 c_0-a c_{124}=0,\qquad
 \sum_j c_j-b c_{124}=0,\qquad
 c_1+a c_{123}+a S c_{124}=0.
$$
On columns $0,2,1$ their determinant is one. This leaves dimension
122. Ordinary evaluations give the desired support, and the
leading coefficient represents every common hit. The two possible
values of $C_T(-1)$ are $d,-d$ for a fixed $d\ne0$ since the
product $C_T(-1)L_T(-1)$ is fixed. The two linear forms
$(d c_{124}\pm C_T(-1))/(2d)$ give complementary indicators on
the reserved blocks. Fill all remaining sites with zeros.
This full-support representation attains the lower bound, so the
span of these coefficient vectors is also the entire common kernel.

## Private sites on 128 fibres over BLS

Now set $h=n/128$ and choose $\zeta=7^{(p-1)/128}$ at the BLS scalar
prime. Use $Y=X^h$. Form a 65-set of exponents $T$ by taking
$61,\ldots,73$ and one of the pairs
$$
 (i,129-i)\quad\text{or}\quad(i+1,128-i)
 \qquad(i=2,4,\ldots,52)
$$
in each of 26 disjoint blocks. Their exponent sum is fixed.
For the locator $L_T$ on the corresponding roots and one fixed
locator $R$, set
$$
 c=A-65h-1=4194434,\qquad
 f_T(X)=H(X)(R(Y)-L_T(Y))/Y ,
$$
where $H$ is the locator of $c$ points over 1. Leading and constant
terms cancel, giving degree at most $c+63h<k$.

At **each** of the eight anchor exponents $1,54,\ldots,60$ the
values $L_T(\zeta^a)$ are pairwise distinct. The finite check takes
the ratios of the two pair products in each block at the anchor.
A collision would give a nontrivial product equal to 1 with
exponents in $\{-1,0,1\}$. Split into two groups of 13 and negate
the exponents in the second. The first group represents 1 only
trivially. No nontrivial second-group product even agrees in the
low 64 bits of its canonical residue with any first-group product.
Truncation here can only reject a valid certificate, never accept
an equality.

Away from these eight fibres prescribe $H(x)R(Y)/Y$. This gives
the 65 selected fibres and the $c$ common hits. The anchors have
$8h=2^{26}$ sites in total. Assign one site to each message and
prescribe its value there. By injectivity only that message hits
the site. Hence every message has exactly $A$ hits, and the
private columns form a nonsingular diagonal matrix in every
full-support representation. Deleting just one hit per row can
remove this particular minor.

Both examples use a single affine direction over their quotient
variable. In the 128-fibre case the [one-direction population
bound](fibre-difference-rank.md#a-sharper-count-for-one-rational-direction)
already rules out amplification past the BLS budget even for a
union of 212 such families with arbitrary centres of the affine
spaces and a common received word.

## Reproduction

These are written constructions with exact arithmetic checks. The
[probe](../../../scripts/probes/probe_binary_pole_rank.py) runs the
binary checks by default, including the three linear equations
and all 122 rows of the triangular minor over the BLS scalar field. Include the slower private-site check with

    python3 -B scripts/probes/probe_binary_pole_rank.py --private
