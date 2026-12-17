# Using the column count in a comparison of Paley directions

We work on $\mathbb P^1(\mathbb F_p)$ for an odd prime,
using the [projective Paley kernel and directions](paley-response-images.md).
Write $D(X,Y)$ for the operator norm divided by
$\sqrt{|X||Y|}$. Each direction has a regular orbit
identified with its group by choosing one point. At most
two rational fixed points are omitted. Products of labels
and inverses below refer to those group coordinates. Different
directions need not use the same orbit.

The distinction we exploit is between the **number of maps**
and the **number of columns**. If $Y$ has $n$ columns, $r$
group elements $J$ and $|JY|=Kn$, there are $Kn$ copies
of the same $r$-element template $J^{-1}$. Each column is in
exactly $r$ copies. When $K$ is small we can therefore
test many more positions even if $r$ is very small compared
with $n$.

## A prescribed pair in different directions

Suppose $X,Y$ are in the regular orbits of distinct directions.
Use any $U,J$ in their respective groups and put
$$
 |X|=M,\quad |Y|=n,\quad |U|=s,\quad |J|=r,\quad
 S=UX,\quad I=JY,\quad |S|=LM,\quad |I|=Kn .
$$
For fixed $0<\xi\le\beta\le1/2$, $r,s\ge p^\beta$,
there is an $a=a(\beta,\xi)>0$ such that
$$
 \boxed{\qquad
 D(X,Y)^2\le LKp^{-2a}+
                  \frac{p^{1+\xi}}{Mn\max(s,r)} .
 \qquad}                                                           \tag{1}
$$
In particular if $|XX|=Mp^{o(1)}$ one can take $U=X$.
Then $M^2n\ge p^{1+\epsilon}$ suffices for a power saving
for every polynomial-size $J$ with $K=p^{o(1)}$.
For balanced lengths this applies above $p^{1/3+\epsilon}$.
There is no upper bound of $\sqrt p$ in (1).

To prove (1), take maximizing unit vectors supported on
$X,Y$, extended by zero. Denote their restrictions to
$hU^{-1}$ and $iJ^{-1}$ by $u_h$ and $v_i$. Each row has
$s$ representations, each column $r$. Thus
$$
 sr\sqrt{Mn}\,D(X,Y)\le
 \sqrt{sr}\sum_{h\in S,i\in I}D(hU^{-1},iJ^{-1})\|u_h\|\|v_i\|.
$$
The sum of squared products of vector norms is $sr$. By
Cauchy–Schwarz and projective covariance,
$$
         MnD(X,Y)^2\le\sum_{h,i}D(U^{-1},h^{-1}iJ^{-1})^2.
$$
All maps $h^{-1}i$ are distinct since the groups intersect
only at the identity. They lie on a surface of degree at
most two. Their four entries are bilinear in the two pairs
of homogeneous line coordinates, using adjugation for the
inverse. The ten quadratic monomials in the entries pull
back to a space of dimension nine in bidegree $(2,2)$.
Apply the [projective surface theorem](paley-projective-surfaces.md)
to the resulting nonzero quadratic. The number of norms
at least $p^{-a}$ is at most $p^{1+\xi}/\max(s,r)$. Bounding
these by one gives (1).

The proof fails for coincident directions. For example if
$X=Y=U=J$ is a subgroup, the $|X|^2$ pairs produce
just $|X|$ different maps.

## Simultaneous bound for arbitrary rows

Fix $\beta,\epsilon>0$ with $\beta\le1/2$. Let $X$ now be
**arbitrary**, $p^\beta\le M=|X|\le\sqrt p$. Allow in each
direction independently every column set $Y$ in its regular
orbit with $|Y|\ge n\ge p^\beta$, and some $J$ of size at
least $p^\beta$ with $|JY|\le p^\delta |Y|$.
The [simultaneous spectral estimate](paley-direction-mixing.md#simultaneous-control-of-all-large-singular-values)
$$
 \boxed{\quad
 \sum_L\sup_{Y\ {\rm allowed\ in}\ L}
   \sum_{i:s_i(X,Y)\ge p^{-\delta}}s_i(X,Y)^2
                   \le 1+O(p^{-6\delta})
 \quad}                                                            \tag{2}
$$
holds with some $\delta=\delta(\beta,\epsilon)>0$ in
either of the following ranges. Here $s_i$ are the singular
values divided by $\sqrt{M|Y|}$ and an empty supremum is zero.
$$
 \begin{array}{ll}
 {\rm A.}& n^2M^3\ge p^{2+\epsilon},\\
 {\rm B.}& n\le\sqrt p,\quad n^6M^{20}\ge p^{11+\epsilon},
                          \quad n^5M^{12}\ge p^{7+\epsilon}.
 \end{array}
$$
For example A works at equal lengths $p^{2/5+\epsilon}$
with any fixed positive exponent for the number of maps.
With $n\asymp\sqrt p$ it works at $M\ge p^{1/3+\epsilon}$.
For $n=p^{0.28+o(1)}$, $M=p^{0.47+o(1)}$ the two exponents
in B are $11.08$ and $7.04$, whereas the exponent in A
is $1.97$.

These are written deductions. The signed Gram interpolation
and the low-degree concentration used below have separate
[finite](../../../ArkLib/Research/ProximityGap/Frontier/PaleyOrbitEnergy.lean)
[Lean proofs](../../../ArkLib/Research/ProximityGap/Frontier/PaleyResponseImages.lean).
The complete character moments, incidence estimates and
their applications here are outside those proofs.

## Extracting the larger family

It suffices to exclude, for two different directions and
enlargements $p^{o(1)}$, a common set $E$ of $\gtrsim M$
rows with both absolute responses at least $p^{-o(1)}$,
using one unit input per direction. We use $\lesssim$
and $\gtrsim$ for inequalities up to factors $p^{o(1)}$
along a sequence of primes tending to infinity. Indeed if
no fixed power gave a bound for the common rows, taking
the powers tending to zero would give such a sequence.
Once the common rows are excluded, the
[disjoint row assignment](paley-direction-mixing.md#simultaneous-control-of-all-large-singular-values)
applies verbatim with sufficiently small $\delta$.

Take one direction and any $E_0\subseteq E$ with
$|E_0|\gtrsim M$. Put $m=|Y|$, $I=JY$, $r=|J|$. Counting
the $r$ copies of every column gives
$$
 m D(E_0,Y)^2\le \sum_{i\in I}D(i^{-1}E_0,J^{-1})^2 .                \tag{3}
$$
Indeed use the same top left singular vector in the sum
of squared adjoint responses to the column restrictions,
then use projective covariance. This identity of norms
under covariance holds also for rows outside the regular
orbit. Since the original input gives $D(E_0,Y)\gtrsim1$
and $|I|\lesssim m$, there are $\gtrsim m$ distinct maps
$i^{-1}$ giving norm $\gtrsim1$ for a **common** template
$J^{-1}$ of polynomial size.

Apply the [covering argument](paley-direction-mixing.md#i-retain-a-concentrated-family-of-maps)
to those maps. To make explicit the only change, for each
map use its own unit vector attaining the norm on $i^{-1}E_0$.
The normalized rows each have norm at most one, so
$\gtrsim M$ of them have absolute response $\gtrsim1$.
Use just these rows for the rotated mean in that argument.
All the means still have norm $\gtrsim1$, all their tests
use the same Gram matrix on $J^{-1}$, and the mean for
each map is supported on images of the original rows.
The successive thresholds, common label and inner product
argument give a target $S$ of size $N$ and a set $A$ of
$a$ maps such that
$$
 M\lesssim N\lesssim\sqrt p,\qquad a\gtrsim nN^2/p,\qquad
             |gE_0\cap S|\gtrsim M\quad(g\in A).                    \tag{4}
$$
If $n\le\sqrt p$ we can trim to $a\le\sqrt p$ before
averaging, since $nN^2/p\lesssim\sqrt p$.

By averaging, $\gtrsim M$ rows are sent to $S$ by
$\gtrsim a$ of these maps each. Apply (4) in the second
direction to this subset. Write $U,V,B,b$ for its target,
target size, map family and number of maps. We have
$b\gtrsim nV^2/p$ and a set $F$ of $\gtrsim M$ rows, each
with $\gtrsim a$ hits in $S$ and $\gtrsim b$ hits in $U$.

The $ab$ distinct quotient maps now have $\gtrsim Mab$
incidences on $S\times U$. As in the
[two-direction estimate](paley-direction-mixing.md#i-retain-a-concentrated-family-of-maps),
[Le Quang–Ham, Theorem 1.2](https://arxiv.org/pdf/2609.33327#page=3)
gives
$$
 Mab\lesssim(NVab)^{2/3}+NV+ab+NVab/p .
$$
Use $ab\gtrsim n^2(NV)^2/p^2$ and $M^2\lesssim NV\lesssim p$.
After division by $Mab$ the terms on the right are at most
$(p^2/(n^2M^3))^{1/3}$, $p^2/(n^2M^3)$, $1/M$ and $1/M$
up to subpower factors. This contradicts A.

## Range B without a common geometric fixed point

We can delete the at most four fixed points of the two
directions from the rows. For a set $Z$ write
$R_Z(h)=|Z\cap hZ|$. Work first with the second direction,
with $I=JY$ in that direction, $m=|Y|$. We claim
$$
        \mathbb E_{i,i'\in I} R_F(i'/i)^2\gtrsim M^4/p.             \tag{5}
$$
Indeed the norm $D(F,Y)$ is $\gtrsim1$ by the common
response property. Its unit left singular vector has
supremum norm $\lesssim1/\sqrt M$ by the singular vector
equation. In the [signed Gram argument](paley-orbit-energy.md#a-signed-gram-estimate-on-the-other-side)
the first line of (7) therefore gives
$$
 \sum |W|^2\lesssim M^{-2}\sum_{i,i'\in I}R_F(i'/i)^2 .
$$
Use (8) there with $d\beta\ge1$, so that $\sum |H|^{2d}\ll_d p$.
Since $\sum|W|\lesssim Mm$ and $|I|\lesssim m$,
this proves (5).

For $h$ in the second group, transport both endpoints of
each pair $x,hx\in F$ independently by $g,g'\in A$.
Each endpoint has $\gtrsim a$ ways to reach $S$, and for
fixed $g,g'$ the first image recovers $x$. Thus
$$
 R_F(h)\lesssim\mathbb E_{g,g'\in A}R_S(g'hg^{-1}).                 \tag{6}
$$
Apart from a bounded number of $h$, the map from the
three parameters to $g'hg^{-1}$ has bounded multiplicity.

To see this, conjugate over the algebraic closure so that
the first group acts by scalings or translations. Write
$h$ in its projective matrix line as $tI_2+C$ together
with the identity. For scalings both off-diagonal entries
of $C$ are nonzero, since neither eigenline is shared.
If the entries of a product matrix are $a_0,b_0,c_0,d_0$
in row order, $a_0d_0/(b_0c_0)$ is unchanged by scalings
on either side. On $tI_2+C$ this is quadratic with nonzero
leading term. For translations use $c_0^2/\det$ instead,
with nonzero numerator on this chart and monic quadratic
denominator. These invariants leave at most two choices
for $t$. For each choice the outside pair is unique unless
$h$ normalizes the first direction. Indeed a collision
would conjugate one nonidentity member of the outside
group to another, preserving its set of fixed points.
In the scaling case exclude the identity and the possible
antidiagonal matrix on the line. In the translation case
exclude the identity.

We use the [rich projectivity bound](paley-rich-projectivities.md)
in the form
$$
 \sum_{T:R_S(T)>p^{o(1)}}R_S(T)^5\lesssim N^6 .                      \tag{7}
$$
Here the threshold can be chosen as follows. Remove the
infinite site at cost at most two hits per map. Partition
the remaining grid into $l=p^{o(1)}$ pieces of size at most
$p$, possible since $N\lesssim\sqrt p$. For a map with
more than $300l+2$ hits, a piece has at least a fixed
multiple of $R_S(T)/l$ hits and more than 140. For a
threshold exceeding the square root of a piece's size,
pad the piece to $\lfloor\sqrt p\rfloor^2$ points and
cap the threshold at $\lfloor\sqrt p\rfloor$. In this
last case $N=p^{1/2+o(1)}$ and the loss is subpower.
Summing the resulting fifth-power tail over dyadic
levels proves (7).

Each ratio $i'/i$ has probability at most $1/n$, so the
excluded ratios in (5) cost $O(M^2/n)$. This is negligible
since $nM^2\ge p^{(7+\epsilon)/5} M^{-2/5}\ge p^{6/5}$ by B.
Also $M^4/p$ is polynomially large, since $n\le\sqrt p$ and
$n^6M^{20}\ge p^{11+\epsilon}$. Discard the small occupancies
in (6), which cost at most a subpower in second moment.
By power means, bounded multiplicity, (5)–(7) and (4),
$$
     (M^4/p)^{5/2}\lesssim \frac{N^6}{na^2}
             \lesssim \frac{p^2 N^2}{n^3}\lesssim \frac{p^3}{n^3}.
$$
This contradicts $n^6 M^{20}\ge p^{11+\epsilon}$.

## Range B with a common fixed point

The shared point is rational, since otherwise its conjugate
is also shared and the directions coincide. Put it at infinity
and choose the first direction to act by scalings. The second
acts either by translations or by dilations about one,
after a change of scale. Perform both extractions in this
order, with $a,b\le\sqrt p$, omitting infinity.

For each $x\in F$ count the maps $v\in B$ sending it to
$U$. There are $\gtrsim bM$ such pairs. Cauchy–Schwarz on
the $V$ images gives $\gtrsim b^2 M^2/V$ coincidences.
Equal maps account for at most $bM$, negligible since
$bM/V\gtrsim nM^2/p$. For distinct $v,w\in B$ the
coincidences give pairs $x,w^{-1}vx\in F$. As in (6),
transport both endpoints independently into $S$.
The distribution $\nu$ of
$$
        T=g'w^{-1}v g^{-1},\qquad
        g,g'\in A,\quad v,w\in B,\quad v\ne w
$$
with uniform parameters therefore satisfies
$\sum_T\nu(T)R_S(T)\gtrsim M^2/V$.

We show $\sum_T\nu(T)^2\lesssim a^{-3/2}b^{-1}$.
Identify $B$ with its parameters. The nonzero intercept
of $w^{-1}v$ is $u(v,w)=v-w$ or $1-v/w$. Let $Q(t)$
count ordered pairs of these parameter pairs with ratio
of intercepts $t$. Then $\sum_t Q(t)^2\lesssim b^6$.
Indeed fix the two pivots $w,w'$ and count slopes through
$(w,w')$ to $(v,v')$ in $B\times B$, with both coordinates
different. The ratio is the reciprocal slope up to a
nonzero constant depending only on the pivots. The sum of
squared counts over ratios and pivots is $\lesssim b^4$ by
the [collinear triple estimate](paley-ratio-dispersion.md#uniform-dispersion-on-triple-ratios)
and the $O(b^4)$ repeated-point terms. Cauchy over $b^2$
pivots gives the claim.

For equal output maps, equal intercepts leave $R_A(t)$
choices of the two outside scalings on the left. Equal
slopes then leave at most $a$ choices on the right.
Since $\sum_t R_A(t)^2\le a^3$, there are at most
$$
              a\sum_tR_A(t)Q(t)\lesssim a^{5/2}b^3
$$
collisions. Divide by the square of $a^2b(b-1)$ to obtain
the asserted bound on $\nu$.

Apply [Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2)
to the graphs of affine maps on $S\times S$. As for
collinear triples, above $2+2N^2/p$ the cubic occupancy
sum is $\lesssim N^4$ by the rich-line tail. The lower
occupancies cost a subpower, negligible against $M^2/V$.
Hölder gives
$$
 (M^2/V)^3\lesssim N^4(\sum_T\nu(T)^{3/2})^2
       \le N^4\sum_T\nu(T)^2
       \lesssim \frac{N^4}{a^{3/2}b}.
$$
Substitute (4) in both directions. This yields
$n^{5/2}M^6\lesssim p^{5/2}NV\lesssim p^{7/2}$, contradicting
the second size condition in B.

Neither argument compares two copies in the same direction.
A single aligned direction can still use the full allowance
in (2). The [subgroup example](paley-orbit-energy.md#what-remains-for-subgroup-cosets)
shows why this matters even at the square-root scale.
