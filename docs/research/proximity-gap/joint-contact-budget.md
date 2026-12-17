# One determinant bound for both contact and degree excess

At length $n=2^{30}$, exclusive degree $k=2^{27}$ and tolerance
$2^{-128}$, **751,799,824 errors are MCA safe** on every injective grid
over every prime field at least as large as the BLS scalar field and at
every positive finite width. The first failure is at least **751,799,825**.
This improves [the projected bound](projected-eighth.md) by 32,000 errors.
The exact first failure remains open.

Five cases fail or approach failure in the usual pointwise calculation.
If the signed auxiliary cannot be obtained, the determinant forces
most sites to have one of two particular contact orders. A coefficient
of the factor then gives a cheaper proper auxiliary. The same determinant
limits the excess in the degree of that coefficient. We keep the two
restrictions together until the last inequality.

## The determinant before taking the worst site

Use the [retained cascade](retained-cascade.md) with the projected first
round. Keep the scalar projection, the original nonjoint supports,
the strictly assigned irreducible factors and the exceptional charges.
Write $D=k-1$, $A_0=321974000$ and $A=A_0-t$, with $t=32000$ for the
full calculation. Mark $A$ hits for each witness. Write $X$ for the
grid variable, $Z$ for the label variable, $Y=U_0$ for the value and
$U_1,U_2,U_3$ for divided jets.

Use the [signed minor calculation](mca-signed-minor.md) at multiplicity
one. At a site of contact $g$ write $\lambda_g$ for its local rank
difference at order $(m+(b-g)i)_+$. Write $B=N-N'$ for the dimension
difference at the actual factor shift, $J,J'$ for the jet-degree
moments and $\delta$ for the weighted factor degree. Define the
normalized margin

$$
M_g(A,\delta)=
\frac{B((m+bi)A-i(\delta+\eta))+N'\delta-D(J-J')-n\lambda_g}
     {(m+4i)B}.
$$

Here $b=5$ and $\eta=A-D$ except on E6, where $b=4$ and
$\eta=\min(A-D,(\delta-4D)/3)$. The proof of the minor bound deducts
one local rank difference at each site. Keeping those actual terms
before bounding them by a maximum shows that if there is no proper
auxiliary at the row's caps, then $\sum_x M_{g_x}(A,\delta)\le0$.

For each row the replay checks $M_g(A_0,\delta_0)\ge\alpha$ at every
contact, and at least $\alpha+F$ outside $\{g_0,g_0+1\}$. It checks
slope at least $\beta$ to the right of $\delta_0$. For E6 the slope
to the left of the bend $\delta_0=D+3A_0$ is negative. For the other
rows the anchor is a lower bound on $\delta$. The unnormalized
inequalities are affine in height because all scalar layers lie
in the [affine chamber](mca-signed-minor.md). The replay covers both
height endpoints and every contact through the zero tail.

| Row | Jet degree | Heights | $\delta_0$ | $g_0$ | $\alpha$ | $F$ | $\beta$ |
|---|---:|---:|---|---:|---:|---:|---:|
| E3 | 11 | 220–560 | $11D$ | 5 | 0 | 859000 | 1/1000 |
| E2d | 10 | 250–560 | 1448000000 | 5 | 0 | 859000 | 1/500 |
| E6 | 6, 7 | 423–560 | $D+3A_0$ | 4 | 0 | 890000 | 1/600 |
| Q2 | 10 | 128–560 | $10D$ | 5 | 9000 | 531000 | 1/1000 |

At fixed $\delta$ decreasing $A$ by $t$ costs at most $t$ in normalized
margin. For E6 the subtracted excess is nonincreasing as $A$ falls.
In the other rows the loss is exactly $t$. Thus if the signed
auxiliary is absent, with $O$ the number of sites outside the two
specified contacts and $E=(\delta-\delta_0)_+$, we have

$$
F O+n\beta E\le n(t-\alpha). \tag{1}
$$

## Which coefficients can replace the auxiliary?

The linear rows E3, E2d and E6 have index six, last degree one and
actual combined maximum $\max(j+2l)=3$, with $j,l$ the exponents of
$U_2,U_3$. The only ways to attain this maximum give

$$
Q=[U_1U_2U_3]f,\qquad R=[U_2^3]f,\qquad C=[U_2U_3]f .
$$

At least one is nonzero. In Q2 the last degree is two, so
$P=[U_3^2]f$ is nonzero by the index bound. Every one of these
coefficients depends only on $X,Z,Y$. Any nonzero one that vanishes
on all retained witnesses gives a proper section since the original
irreducible factor depends on $U_3$.

At a site $x$ put $T=X-x$ and center $Y$ at the received line
$L_x(Z)$. Write $\nu$ for the order giving weights two to $T$ and
one to $Y-L_x$. At the two indicated contacts $\nu(Q),\nu(R)\ge g$
on linear rows and $\nu(P)\ge g$ on Q2. If $Q=0$ identically then

$$
\operatorname{ord}_{(T,Y-L_x)} C
\ge \min(g_0-1,\max(0,g-1)). \tag{2}
$$

These are verified polynomial identities. In the divided-jet chart
substitute

$$
Y-L_x=Tv-T^2u+T^3w-T^4e,\qquad (U_1,U_2,U_3)=(v,u,w).
$$

All output coefficients below $T^g$ vanish. For each forbidden source
coefficient the checker constructs and replays an exact linear
combination of these zero rows yielding its coordinate functional.
It includes every monomial of index at most six in the required
homogeneous block, with last exponent at most one or two as applicable.
The blocks preserve total degree in the centered value and the jets,
counting $e$ as degree one. Coefficients lie in $\mathbb F_p(Z)$.
For (2) omit the identically zero $U_1U_2U_3$ terms. It suffices to
check contacts two through five, since higher contact implies the same
vanishing through order four. There are 110 identities in the replay,
with denominators invertible in every stated field.

## Counting high-contact sites by resultants

Take a nonzero $G$ among $Q,R$ or the quadratic-row coefficient $P$.
Its degree in $Y$ is at most eight and its weighted degree is at most
$C_0+E$ with $C_0=8D$, except on E6 where the bounds are four and
$C_0+E$ with $C_0=3A_0-2D$. Suppose that at least one retained witness
makes $G(X,z,P_z(X))$ nonzero. Work first in $\mathbb F_p[X,Z,Y]$,
grouping positive-$Y$-degree irreducible factors by multiplicity,

$$
G=V(X,Z)\prod_e H_e(X,Z,Y)^e .
$$

The $H_e$ are pairwise coprime and squarefree over $\mathbb F_p(Z)(X)$.
The degrees in $Y$ are below the characteristic. Put $a_e=\deg_Y H_e$,
$u_e=\Delta(H_e)-Da_e\ge0$ and $a=\sum_e e a_e$. Additivity of
weighted degree gives

$$
\deg_X V+\sum_e e u_e\le C_0-aD+E. \tag{3}
$$

At each site set $v=\operatorname{ord}_x V$ and $m_e=\nu(H_e)$.
Primitivity ensures the reduction of $H_e$ modulo $X-x$ is nonzero
over $\mathbb F_p(Z)$, so $0\le m_e\le a_e$. At a good site
$2v+\sum_e e m_e\ge g_0$. Summing over all sites gives

$$
\begin{aligned}
\sum_x m_e &\le n-A+D+u_e && (a_e=1),\\
\sum_x m_e(m_e-1)&\le 2a_e(a_e-1)D+4(a_e-1)u_e && (a_e\ge2),\\
\sum_x m_e m_f &\le 2a_e a_fD+2a_f u_e+2a_e u_f && (e\ne f).
\end{aligned} \tag{4}
$$

The first line uses the chosen nonvanishing witness. Every factor
evaluates nontrivially on it, and at a marked hit $m_e=1$ forces a
root of its evaluation. There are at most $n-A$ unmarked sites.

For the other inequalities substitute $T=\tau^2$ at a site. Ordinary
multiplicities in $\tau,Y-L_x$ are now $m_e$. A constant projective
change of $Y$ over the infinite field $\mathbb F_p(Z)$ can move the
point at infinity off the finitely many specialized roots while keeping
$L_x$ finite. The leading coefficients become units. The homogeneous
resultant and discriminant change by units and local multiplicities
are preserved. The order of the resultant in $\tau$ is at least
$m_e m_f$. Indeed the resultant is the determinant of multiplication
by the second polynomial on the free module modulo the first after
making it monic. Its order is the length of the cokernel over the
local power series ring, which dominates the local intersection
length at the chosen point. For plane equations of orders $r,s$,
even modulo the $(r+s)$-th power of the maximal ideal the latter
length is at least
$\binom{r+s+1}2-\binom{r+1}2-\binom{s+1}2=rs$ by counting multiples.
Applying the same argument to the derivative in $Y$ gives the
discriminant lower bound $m_e(m_e-1)$. The case $m_e=0$ is immediate.

Divide orders by two to return to $T$. In the original coordinates,
the coefficient of $Y^i$ in $H_e$ has $X$-degree at most
$(a_e-i)D+u_e$. Resultant bidegrees $(a_f,a_e)$ and total index
weight $a_ea_f$ give degree at most $a_ea_fD+a_f u_e+a_e u_f$.
The discriminant has degree $2(a_e-1)$ in coefficients and index
weight $a_e(a_e-1)$, giving $a_e(a_e-1)D+2(a_e-1)u_e$.
These prove (4).

### Finite rational inequalities

For each multiplicity partition use nonnegative multipliers
$d_e,c_{ef},v_0$ on the diagonal, pair and vertical terms. The checker
verifies

$$
\sum_e d_e\,p_e(m_e)+\sum_{e<f}c_{ef}m_em_f+v_0v\ge1
$$

on every local state with $2v+\sum e m_e\ge g_0$. Here $p_e(m)=m$
for $a_e=1$ and $m(m-1)$ otherwise. It suffices to take $v$ through
$\lceil g_0/2\rceil$ by nonnegativity. There are 67 partitions and
1208 states at degree eight, and 12 partitions and 62 states at
degree four. For a common multiplier $\lambda$ the checker requires
$v_0\le\lambda$ and, for each $e$, the total coefficient of $u_e$
after applying (4) to be at most $e\lambda$. Hence (3) pays all these
unknown terms. The good sites number at most $b_*+\lambda E$, where

$$
b_*=\sum_{a_e=1} d_e(n-A+D)
 +\sum_{a_e\ge2} d_e\,2a_e(a_e-1)D
 +\sum_{e<f} c_{ef}\,2a_ea_fD+\lambda(C_0-aD).
$$

Combining this with (1) gives the necessary inequality

$$
n\le b_*+O+\lambda E
\le b_*+(t-\alpha)\max(n/F,\lambda/\beta). \tag{5}
$$

This uses a single allowance for both terms. The smallest strict gaps
between $n$ and the right side at $t=32000$ are as follows.

| Row | Multiplicity partition | Gap |
|---|---|---:|
| E3 | (5) | 11602384646/859 |
| E2d | (5) | 11602384646/859 |
| E6, each degree | (4) | 30620452846/445 |
| Q2 | (5) | 3715913974/531 |

All 225 comparisons contradict (5). Thus any such nonzero coefficient
vanishes on every witness.

## The ordinary coefficient when both Q and R vanish identically

In the linear rows $C$ must now be nonzero. Put
$d(g)=(g_0-1-\max(0,g-1))_+$ and $L=\sum_x d(g_x)$.
The endpoint schedule also checks
$M_g(A_0,\delta_0)\ge\alpha+F d(g)$ for these rows. It follows that
$F L+n\beta E\le n(t-\alpha)$. If $C$ evaluates nontrivially on a
witness, (2) gives at least $(g_0-1)A-L$ roots counted with
multiplicity at its own marked hits. The degree is at most $C_1+E$,
where $C_1=9D$ for E3 and E2d, and $C_1=3A_0-D$ for E6. Thus

$$
(g_0-1)A-C_1\le(t-\alpha)\max(n/F,1/\beta).
$$

The left side exceeds the right side by $34195726195/859$ for E3
and E2d and $42504299331/445$ for both degrees of E6. This proves
vanishing for every witness in the last case as well.

## Paying for the alternatives and checking all cases

On each linear row the coefficient fits height, value degree and index
caps $(558,9,0)$ because it removes at least two jets. Use the linear
mixed price at factor caps $(560,11,6)$ with terminal body $(559,10,4)$.
On Q2 use $(558,8,0)$ at factor caps $(560,10,6)$ with body $(560,10,8)$.
The two section prices are respectively

    1348464933698906359946813904000
    21702739475391763392681513145686.

The [mixed-degree argument](mca-signed-minor.md) needs properness and
the original regular witnesses, with no smoothness assumption on the
coefficient zero set. For each row the verifier recomputes the existing
price with the actual auxiliary caps, including its retained and
combined-cap discounts when applicable. The corresponding coefficient
section costs less. The old row price therefore covers either outcome.

Starting from the [projected profile](projected-eighth.md), change
the following interpolation parameters.

* Set EarlyDI height to 5200 and Peel height to 341000, including in
  the projected first round and all prefixes conditioned on a survivor.
* Set TallLinear height to 50000000. Its index-six handoff is $15D$.
  Extend E1, E2d and E3 through $15D$. Use E3x at degrees 13 and 14
  on $[13D,15D]$. The index-seven handoff remains $15D/2$.
* Set the TallFive handoff to $19D$ and extend E5 through degree 18
  and weighted degree $19D$.

The full calculation at $A=321942000$ checks 16 uniform cuts and
11,120 signed or coefficient cases. The original pointwise inequality
fails in each of the five indicated cases. The verifier reports those
failures and requires the corresponding aggregate and section checks.
Of the 183,828 singleton shapes, 98,918 pass directly and 84,910 by
intervals. The empty and two-factor cases are included separately.
The unreserved prefix costs $8709497496206724825748459126186812795$.
The maximum is the direct calculation at $(h,d,w,a,z)=(65,19,6,2,4)$.

    total   154094767852861737136561806773097593691
    budget  154095187621958656428822154526901524485
    spare         419769096919292260347753803930794

Here the budget is the floor of the BLS scalar prime divided by $2^{128}$.
The [original scalar projection and persistence](mca-third-quotient.md)
give the claimed positive-width bound on arbitrary injective grids.

## Why the ordinary coefficient bound is truncated

In local coordinates $T,Z,Y,v,u,w$ for the offset, label, centered
value and three divided jets put

$$
W=Y-Tv,\quad G=vW+TYu,\quad H=Y^3w+Yv(Y-2Tv)u-v^3W,\quad
f=GH+Z^{209}Y^{11}.
$$

The actual maxima are $(h,d,w_{\rm index},a,z)=(220,11,6,1,3)$
and $\Delta=11D$. Its contact under the chart is exactly seven,
with a unit among the leading coefficients. Both $Q$ and $R$
vanish identically, yet $C=TY^4$ has ordinary order five. This rules
out extending (2) to $g-1$ at every contact.

This example is irreducible. Its separant is $Y^3G$. The polynomial
$G$ is primitive and linear in $u$ with coprime coefficient $TY$ and
constant $v(Y-Tv)$. The constant term of $f$ in $w$ reduces to
$-T^2v^6$ modulo $Y$ and to $Z^{209}Y^{11}$ modulo $G$.
Neither reduction vanishes, so Gauss's lemma gives irreducibility,
including over the function field in $T$. This is a local obstruction
only. It supplies no family of global strict witnesses.

## Verification boundary

Run the following commands from the repository root.

    python3 -B scripts/probes/probe_retained_cascade.py --profile joint
    python3 -BO scripts/probes/probe_retained_cascade.py --profile joint
    python3 -BO scripts/probes/probe_retained_cascade.py --profile joint --only coefficients
    python3 -BO scripts/probes/probe_retained_cascade.py --profile joint --only controls
    python3 -BO scripts/probes/probe_coefficient_contact_tail.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/JointContactBudget.lean

The [coefficient verifier](../../../scripts/probes/eighth_contact_sections.py)
replays the identities, 79 rational dual certificates, 314 height/contact
comparisons, 225 partition comparisons and four ordinary root inequalities.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/JointContactBudget.lean)
proves the shared allowance inequality, the two exclusion implications
and the sum of centered margins. The determinant argument, geometry,
finite case analysis and operational application remain written or
computational. The exact prize threshold is still open.
