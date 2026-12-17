# Half-rate MCA with the common zeros over a pole

At length $2^{30}$ and tolerance $2^{-128}$ the following are **upper
bounds on the first failing integer error count** for every smooth
half-rate grid and every positive interleaving width. Write $q$ for
the field size and $P_{\rm BLS}$ for the BLS12-381 scalar prime.

| Field size | Adjacent differences, Lean | Sorted patterns, written |
|---|---:|---:|
| $q<2^{256}$ | 520,093,677 | **520,093,677** |
| $q\le 2^{255}$ | 520,093,643 | **520,093,638** |
| $q\le P_{\rm BLS}$ | 520,093,634 | **520,093,628** |

The [Lean production proof](../../../ArkLib/Research/ProximityGap/Frontier/McaPoleProduction.lean)
uses the [cancelled-pole construction](../../../ArkLib/Research/ProximityGap/Frontier/McaPoleFailure.lean),
the [two-band selection](../../../ArkLib/Research/ProximityGap/Frontier/McaPolePatterns.lean)
and a [price that depends on the parent](mca-pole-adjacency.md).
The theorems `production_all_adjacency`, `production_255_adjacency` and
`production_bls_adjacency` give strict violations of the MCA tolerance
at the three counts in the middle column. They improve the earlier
two-band bounds below by 3, 13 and 15 errors respectively. Sorting
individual patterns gives the same full-range bound and improves the
other two. The [constant-seven counting limit](mca-pole-limit.md)
explains why another full-range improvement needs a change to this test.

At the BLS scalar prime, [distinguishing pole derivatives](mca-pole-derivative.md)
improves this further to **520,091,245** by placing the common zeros over an
ordinary quotient point and assigning labels at both poles.

The construction supplies bad scalars for one received pair. A matching
upper bound on the number of bad scalars at smaller radii remains open.

## Why move the zeros?

In the [earlier construction](mca-anchor-lift-four.md), two uses of the
domain compete. A full fibre supplies agreements at a common locator
value, while another fibre must stay available for the zeros of a
padding polynomial. Reserving that second fibre excludes some of the
most populous choices of ordinary roots. [Marking a child](marked-child-anchor.md)
moves the exclusion to a better position.

The key observation is that if the locators agree at one, we can **divide
their differences by $Y-1$**. The resulting polynomials have room for one
more ordinary root. The common value at one has already served its
purpose. We can spend that fibre on padding, a use that requires no
control of the derivatives there. We recover the same baseline number
of agreements and can now use every ordinary root. The new counting
problem is to keep the values at minus one concentrated enough to get
extra agreements on its fibre.

This combines the cancellation used for [list decoding](pole-palette.md)
with the [padded MCA transfer](padded-deep-mca.md). The changes here are the
placement of the zeros, the choice of 131 ordinary positions for this
transfer, and two ways to select the rotated signatures. No general
priority claim is needed.

## One pair for all the labels

Put $m=2^{22}$, so $n=256m$ and $k=128m$. Scale the grid to the subgroup
by an invertible change of variable. The image of $Y=X^m$ is a group
$V=\langle\zeta\rangle$ of order 256 with $m$ sites over each point.
For $T\subset V\setminus\{1,-1\}$ of size 131 let
$L_T(Y)=\prod_{a\in T}(Y-a)$. Suppose a family of these locators has

* fixed values at zero and one,
* at most $2N$ possible values at minus one, with $2Ng\le m$,
* at least $B+256$ members for $B=\lfloor q/2^{128}\rfloor$.

Fix one locator $R$ in the family. With $D(Y)=Y(Y-1)$ form
$f_T=(R-L_T)/D$. This is a polynomial of degree at most 128. The
leading terms cancel and both linear factors divide the numerator.
Different sets give different polynomials since the locators are
monic with precisely those simple roots.

Keep $K=2B+1$ members if $B<256$ and $K=B+256$ otherwise. There is a
$z\notin V$ for which the values $-f_T(z)$ include more than $B$ labels.
Indeed, each pair collides at at most 128 points, and
\[
128\binom K2 < (q-256)(K-B).
\]
For $B=0$ this follows from $q>256$. For $1\le B<256$ use
$128(2B+1)\le q-256$. For $B\ge256$ use $K\le2B$ and $q-256\ge B^2$,
since $B<2^{128}$ and $B(2^{128}-B)\ge 2^{128}-1$.
At each point the loss in distinct labels is at most the number of
colliding pairs. Summing gives the assertion. The choice $z=0$ is
allowed since the quotients are polynomials.

Choose a monic $H$ with $m-1$ distinct roots over $Y=1$. At ordinary
sites let $u(x)=R(y)/D(y)$ where $y=x^m$. Over $-1$, give each distinct
$f_T(-1)$ a disjoint set of $g$ sites with $u(x)$ equal to that value.
Put $u=0$ on all unused sites. Use the fixed pair
\[
 U(x)=\frac{H(x)u(x)}{y-z},\qquad W(x)=\frac{H(x)}{y-z}.
\]
For $\lambda=-f_T(z)$ the polynomial
\[
 H(X)\frac{f_T(X^m)-f_T(z)}{X^m-z}
\]
has degree at most $m-1+127m=k-1$ and represents $U+\lambda W$ on
the $131m$ sites above $T$, the $m-1$ common zeros and the $g$ assigned
sites. These three sets are disjoint. A degree-below-$k$ representative
$b$ of $W$ there would force $(X^m-z)b-H$ to have more than its degree
bound $129m-1$ in roots. Its identical vanishing contradicts $H\ne0$
and $\deg H<m$. This rules out a joint explanation on that support.

Thus the bad fraction exceeds $2^{-128}$ at
$256m-(132m-1+g)=520093697-g$ errors. Repeat the pair in each column
and project a putative explanation onto any column to obtain the same
result at every positive width.

## A small set of possible values at minus one

Group the 254 ordinary exponents into pairs $\{j,256-j\}$ indexed by
$1\le j\le127$. Their tree has root 64 and children $j/2,128-j/2$
for every even $j$. A mask chooses a subset in each pair. Its
occupancy $x_j$ has values $0,1,2$ with multiplicities $1,2,1$.
Require each path to an odd leaf to have sum $h$ on the left half of
the tree and $h'$ on the right half. Each sum includes the root.

The number of selected odd exponents is even. Sum all the path totals
to obtain $32(h+h')$ and subtract the contributions from the internal
nodes, each counted an even number of times. Thus $c=L_T(0)$ takes at
most 128 values. For $U_j=(1-\zeta^j)(1-\zeta^{-j})$ the child product
is $U_j$. Expanding every internal contribution to leaves gives
\[
 L_T(1)^2=c\prod_j U_j^{x_j}
   =c\prod_{i\ {\rm odd}} U_i^{\text{target of }i}.
\]
There are at most 256 classes for $(L_T(0),L_T(1))$ together.
All of these identities hold in the given field.

A pattern records the signed difference of child occupancies at every
fork. The 32 lowest differences vanish by the common target on
sibling leaves. Negating the roots exchanges the two nodes in each
sibling pair and preserves the root pair. For each path the change
in its sum is therefore a sum of the recorded differences with the
signs prescribed by the path. The translated constant term is $-c$.
Apply the same square identity to the translated set. Within one
class, each pattern permits at most two values of $L_T(-1)$.

It suffices to find at least $256(B_*+256)$ masks of size 131 in at
most $N$ patterns, where $B_*$ is any upper bound on $B$. Pigeonholing
then supplies the family used above.

## A count with two bands

Set $h=h'=7$. A unit difference costs 7 just above the forced zeros,
2 at the root and 4 elsewhere. A double difference costs 20. These
weights reflect the different numbers of masks supported by differences
at different levels. In particular, excluding price 18 leaves room for
some more productive patterns of price 19.

Let the first band comprise costs 0 through 16 and the second costs
17 and 19. The number of patterns is obtained by adding the corresponding
coefficients of
\[
 (1+2X^7+2X^{20})^{16}
 (1+2X^4+2X^{20})^{14}
 (1+2X^2+2X^{20}).
\]
This is an upper bound on the number of rotated signatures. Neither
realizability of all patterns nor injectivity of the rendering is required.

For the mask count use $A=2^{256}$ and $Q=A^{132}$. Let $F(d,x)$
count the choices strictly below a node with $d$ more edges to each
leaf and current path sum $x$, weighting a selection by $A$ per root
chosen and $Q$ per unit of cost. Set $F(0,x)=[x=7]$. For $d>0$ write
\[
 u=F(d-1,x),\quad v=2A F(d-1,x+1),\quad w=A^2 F(d-1,x+2).
\]
Let $p_d$ be the unit price at this fork, using 4 at the forced
zeros. Group the ordered child pairs by their occupancy difference.
Then
\[
 F(d,x)=u^2+v^2+w^2+2Q^{p_d}v(u+w)+2Q^{20}uw.
\]
The whole sum is $F(6,0)+2A F(6,1)+A^2 F(6,2)$. Its base-$A$ digit
at $131+132c$ counts the desired masks at cost $c$. The total mask
space has size $4^{127}<A$, so no carry occurs. With between 0 and
254 selected positions the only possible size congruent to 131
modulo 132 is 131 itself. Reduction modulo $Q^{20}$ throughout the
recursion preserves all the digits used here.

| Band | Patterns | Masks |
|---|---:|---:|
| First | 41,803 | 38354145794695107825885773332065708414176 |
| Second | 116,480 | 69721873651525764515415753901416370786304 |

Write $u_0,u_1$ for the two mask counts. Keep the first band and at most
$t$ rotated signatures of the second. By averaging, the latter retain
at least $t u_1/116480$ masks. The two sets of masks are disjoint by
cost, even if their signatures overlap. In each row below,
$116480u_0+t u_1\ge116480\cdot256(B_*+256)$ and $2Ng\le m$.

| $B_*$ | $t$ | $N=41803+t$ | $g$ |
|---|---:|---:|---:|
| $2^{128}$ | 81,458 | 123,261 | 17 |
| $2^{127}$ | 8,691 | 50,494 | 41 |
| $\lfloor P_{\rm BLS}/2^{128}\rfloor$ | 1,829 | 43,632 | 48 |

## Sorting by the actual mask count

For the written bounds, consider all 8,213,637 patterns of total
**unweighted** absolute difference at most five. This count is the
sum of the coefficients through degree five of $(1+2X+2X^2)^{31}$.
For each ordered pattern below a node store a polynomial $C(r)$ in
$Z$ counting choices of the remaining roots by size, with each
descending path needing $r$ more roots. A leaf contributes $[r=0]$.
For child tables $C_1,C_2$ and signed difference $j$ the new entry is
\[
 \sum_{a-b=j}\binom2a\binom2b Z^{a+b} C_1(r-a)C_2(r-b),
 \qquad a,b\in\{0,1,2\}.
\]
At the top take the coefficient of $Z^{131}$ after summing also over
the root occupancy $c=0,1,2$ with factor $\binom2c Z^c$ and using
$h-c-a,h'-c-b$ as the two arguments. Child exchange preserves the
table below each half. At the top the two orientations must be restored
separately when $h\ne h'$. The masks for different ordered patterns
are disjoint since the mask determines its pattern.

Take the $N$ largest counts with arbitrary tie breaking. In the same
budget order as above, their sums are as follows.

| $(h,h')$ | $N$ | Masks before splitting into classes | $g$ |
|---|---:|---:|---:|
| $(7,7)$ | 103,869 | 87112632993413877203368801335933063099524 | 20 |
| $(7,8)$ | 35,179 | 43556832379749787226537769817410013868718 | 59 |
| $(7,8)$ | 30,280 | 39448810212206496453514853320484984676654 | 69 |

## Reproduction

Run [the integer and interpolation probe](../../../scripts/probes/probe_mca_pole.py)
with `python3 -B scripts/probes/probe_mca_pole.py`. It checks the
recurrence against all $2^{14}$ oriented masks on a smaller tree,
recomputes both tables by signed patterns, and checks folded interpolation
and the direction obstruction on six supports each over three fields.
The small examples use the same algebra and a shorter grid. Their
interpolation checks do not establish the production bounds.
