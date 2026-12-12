# What a tangent misses outside the union of the heads

Keep the field, length, tolerance and arbitrary injective grid of
[the tangent rank proof](mca-tangent-rank.md). We improve its two
written first-failure bounds at the second prime, in every positive width.

| Rate | Safe through | First failure at least | Scalar cap | Margin below $2^{31}$ |
|---|---:|---:|---:|---:|
| $1/2$ | 313,969,029 | **313,969,030** | 2,147,483,022 | 626 |
| $1/4$ | 535,829,460 | **535,829,461** | 2,147,483,512 | 136 |

These are lower bounds. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaUncovered.lean)
proves the arithmetic of the weighted cutoff, the sum over arbitrary
miss thresholds and the final bilinear allocation. The geometry and
the application to MCA remain written. The
[verifier](../../../scripts/probes/probe_mca_uncovered.py) checks
the finite comparisons.

The previous transverse estimate treats all selected sections as
though they hit every uncovered site. Such a section is particularly
easy to interpolate. Giving the uncovered sites higher multiplicity
therefore forces a second equation on exactly the sections that made
the earlier estimate expensive. The second equation need only exclude
a small fraction of candidates from that worst case to help. A separate
gain comes from the derivative in the value coordinate. One of its
divisors pays simultaneously for bad scalar fibers, poles and losses
at repeated roots. The components paying these three costs can meet,
so the multiplicity check in §2 is essential.

## 1. Ordinary factors with a sharper cofactor bound

Use the width reduction, full nonjoint witnesses, rich heads, strict
assignment, reassignment and residual resultant (2) from
[§1 of the preceding proof](mca-tangent-rank.md#1-heads-and-the-two-ordinary-equations).
Keep $e,t=n-e,d=k-1,j,C,U$ as there. Take $h=\min(j,40)$ cropped
cores and use the ordinary drops 1 and 2. Write $r,R$ for the two
orders, $s,S$ for the least plane caps at least the value caps $v,B$
and the orders giving positive surplus. The verifier chooses these by
the affine surplus and rechecks by the original sums. The unconditioned
companion in row zero has plane cap at most $K$, giving $j\le B_0$
as before. For an active common nonlinear factor $G$, let $m,b,W$
be its plane degree, value degree and weight. Write $i_x$ for its
ordinary order at the received line and $I=\sum_x i_x$. Put
$$
 W_* = rt-hd-1,\quad w=\min(W_*,bt-1),\quad
 A_1=rn-hC-W_*,\quad
 x_0=\begin{cases}n-C&j\ge2,\\ n-d&j<2.\end{cases}
$$
Then $bd\le W\le w$ and
$$
             I-W\ge\max(0,A_1-x_0(W_*-W)/d).                 \tag{1}
$$

Indeed a cofactor with weight $W'$ and value degree $b'$ has total
order at most $W'+x_0 b'$. For $j<2$ use the leading value coefficient
as before. Otherwise remove content in the coordinate alone, costing
at most its degree. Choose a rich head and remove every copy of its
equation. One copy has weight $d$ and costs at most $n-C+d$ in
total order by overlap with a second rich head. The remaining product
has a nonzero fiber at every grid site, so each order is at most its
value degree. Substitution of the chosen head gives a nonzero polynomial
over $\kappa(Z)$ of coordinate degree at most the remaining weight,
vanishing to at least the site orders on the $C$ chosen core sites.
Charge the other $n-C$ sites by value degree. Add the estimates.
The primary cofactor has $b'\le W'/d$ and $W'\le W_*-W$. Subtract
its charge from $rn-hC$ and use the strict witness for $G$.

## 2. One effective divisor for three costs

Use the common coordinate change and the graphs of
[§§2–4](mca-tangent-rank.md#2-poles-and-lost-agreements-on-two-graphs).
Write $c_z$ for the pole count of a retained section velocity $V_z$,
$\ell_z$ for its lost selected hits, and $S_1=-G_X/G_Y$,
$V=-G_Z/G_Y$. The base differential identity is $dY=S_1\,dX+V\,dZ$.

Exclude only assigned scalars $z$ with a common **affine** root of
$G(X,z,Y)$ and $G_Y(X,z,Y)$ over the algebraic closure of $\kappa(X)$.
Let $N_0$ be their number. The old resultant still bounds $N_0$ by
$2bm$. For every retained label the chosen root is simple. The earlier
contraction argument used the specialized resultant solely to rule
out a varying $X$ on $G=G_Y=0$ at constant $Z=z$ in the affine chart.
Absence of an affine common root suffices, including at a leading
coefficient drop. The coordinate change preserves this condition.
Choose its center away from the grid and the finitely many poles of
retained velocities. For $b\le a$ keep the old bounds from §2 of that
proof. For $b>a$ keep the proper slope resultant alternative, and
otherwise use the slope identity as follows.

### Keeping the coordinate degree of a horizontal curve

Let $D=H+dF$ on the ambient blow-up and $\tau$ its affine trivializing
section from the previous proof. It is globally generated. Include
$\tau$ among generators $\sigma_i$ of $D$. For the signed slope
$[u:v]=[-G_X:G_Y]$, add the graph of
$[\tau u:(\sigma_i v)_i]$ to the common normal model. Write $A_*$ for
this map's nef hyperplane class. The coordinates have the form
$[U_*:(\sigma_i V_*)_i]$ with $U_*,V_*$ in classes $A_*,A_*-D$
without common zeros. Indeed on the open where $\sigma_i$ is nonzero
divide its target coordinate by $\sigma_i$. The ratios agree on a
dense open and hence on overlaps. On curves contracted to a finite
affine base point this map is the original slope followed by a linear
embedding.

Use derivative order $l$, cap $y$ and $a=\lfloor(lt-1)/d\rfloor$
as in the earlier proof. For actual derivative degree $k'\in\{1,2\}$
put
$$
 (c,Y_*,T_*,Q)=(a+1-k',y+1-k',lt-1+k'-(k'-1)d,l-k'),\qquad
 N=Y_*H+T_*F-(Y_*-c)E_\infty-Q\sum E_x .
$$
The coefficient $J_i$ of the derivative equation is in class
$N+(k'-1-i)D$. Therefore $\sum_i J_i U_*^i V_*^{k'-i}=0$ throughout
by its affine identity. The leading coefficient divided by $V_*$
is regular also where $V_*=0$, by dividing this identity by $U_*^{k'}$
there. This nonzero section makes $N-A_*$ effective.

Choose $\lambda_x\le(i_x-1)_+$ nonnegative on one strict $t$-set
and zero elsewhere, with sum $W-t$. Use $M_0=D_G-\sum\lambda_x E_x$
as before. The corrected $G_Y$ gives a nonzero section of class
$M_0-D$ by its caps $(m-1,b-1,W-d)$, unchanged infinity correction
and site orders. This class is nef by the same curve test as for
$M_0$, since $\lambda_x\le b-1$ and $W-t\le W-d$.

### Excluded scalars

Each excluded $z$ supplies a horizontal integral curve above a common
affine root with $Z=z$. Start with the closure of that root over
$\kappa(X)$ and take a dominating component on the normal model.
For such a curve $E$ let $d'=F E>0$ and $\rho=\operatorname{ord}_E(Z-z)$.
The fiber gives $\rho d'\le F H_Z\le b<p$. In particular $X$ is
separating on $E$. At a general smooth point take a transverse
parameter $u_0$ with $Z-z=u_0^\rho w_0$ for a unit $w_0$. In the
regular differential basis $dX,du_0$ the second coefficient of $dZ$
has order $\rho-1$ and the first at least $\rho$. Regularity of $dY$
forces $\operatorname{ord}_E V\ge1-\rho$ and then $S_1$ is regular.
Consequently $V_*$ is generically nonzero on this affine curve, so
$A_* E\ge D E\ge d d'$ by the effective divisor of $V_*$ and the
nonzero restriction of the plane coordinate of class $H$. The curve
occurs in the corrected $G_Y$ since it is horizontal. Distinct labels
give different curves. This accounts for $d N_0$.

### Finite poles and lost hits

Retain the individual pole components from the full normalized
gradient graph in the preceding proof. Their contribution to
$\sum c_z$ is bounded by $\sum p_E\deg_E S_1$, where
$p_E=\max(0,-\operatorname{ord}_E V)$. Only components contracted
to finite base points with varying slope are used. On strict transforms
these degrees are $A_* E$. The corrected $G_Y$ contains each
with coefficient at least $p_E$, since $G_Y=-G_Z/V$ and the corrected
$G_Z$ is regular locally with the same exceptional division.

At each site first pay for losses at roots of the residual line
intersection by $m-i_x$, removing all copies of $Y-L_x(Z)$ in the
fiber. This covers all losses when $i_x=0$. At any remaining lost hit,
use the slope-only graph as before. Choose a pole divisor through
the point if present. Otherwise $V$ is regular and $u_1(x)-V$ is
a unit there. A component of the fiber through the point must then
be contracted, as a component dominating the received line gives the
correct tangent and the other plane curves were already paid for.
In both cases there is a contracted component with varying slope
and $\operatorname{ord}_E(u_1(x)-V)=-p_E$. Each chosen component
pays for at most one lost hit, since its site and scalar are fixed.

On its strict transform let $\eta>0$ be the order of the site ideal.
The derivation $\partial_Z+u_1(x)\partial_Y$ preserves the site ideal
and all its powers.
As the derivative of $G$ equals $(u_1(x)-V)G_Y$, the corrected $G_Y$ therefore
has order at least $p_E+(i_x-\lambda_x)\eta\ge p_E+1$ there.
This pays for the loss even on a curve also used for a pole. Proper
birational maps between the normal models preserve the valuations
and slope degrees of the strict transforms. These vertical curves
are distinct from the horizontal ones used for $N_0$. We obtain
$$
 dN_0+\sum_z(c_z+\ell_z)
 \le (M_0-D)A_*+nm-I
 \le (M_0-D)N+nm-I .                                        \tag{2}
$$
The second inequality uses nefness of $M_0-D$.

### Integer majorant

For $b>a$ bound the left side of (2) by $P_b(m)=H_bm+E_b$.
The mixed product in the previous proof changes by subtracting
$D N=mT_*+Y_* W-QI$ on the strict surface. Here $I\le bn$ and
$Y_*d\ge Qn$, so $Y_*W-QI\ge0$. With $\sum i_x\lambda_x\ge(W-t)^2/t$
as before, take the ceilings of the following **separate** maxima
over $bd\le W\le w$.
$$
\begin{aligned}
 H_b&:\quad 2(c-Q)W+2b(T_*-cd)+Qt+n-T_*
        -Q\max(0,A_1-x_0(W_*-W)/d),\\
 E_b&:\quad 2b(Y_*-c)W+b^2((2c-Y_*)d-T_*)-(Y_*-Q)(W-t)^2/t .
\end{aligned}
$$
The first needs the endpoints and the corner of two affine functions.
The second needs only the stationary point clipped to the interval.
For $b\le a$ use $P_b(m)=[6bw+(2b+1)n]m$ for the retained cost
alone and charge up to $2bm$ excluded labels separately.

## 3. Rank bounds using all the equations through a flat

Use the [rank inequality](mca-tangent-rank.md#5-counting-all-ranks-of-a-tangent-determinant)
with degree $z$, order $o$, $f=\min(j,3,z+1)$ fixed heads,
$M_i=\binom{i+2}2$, $F_0=M_z-f$, and the same positive determinant
gap $g$. The cost for the retained rows is at most
$z\sum(c_i+\ell_i)$ since $o\le z$.

For a rank $r'$ flat in the quotient take the kernel of degree $z$
forms through its rows and the fixed rows, of dimension at least
$F_0-r'$. Over the algebraic closure of the coordinate function field
let the homogeneous gcd have degree $z-x$. Then $F_0-r'\le M_x$.
Its curve accounts for at most $2(z-x)bm$ labels by the proper polar
estimate since $m>z(z-1)$. Outside the gcd there are at most $x^2$
common points. For $x>0$ choose one nonzero residual form and another
avoiding each of its finitely many irreducible factors, possible by
avoidance of finitely many proper subspaces, then apply Bézout.
For $x=0$ the nonzero constant suffices. Each point specifies a tangent
line whose distinct smooth tangencies use at least two intersection
units each, hence at most $m/2$ labels.

Thus take the maximum over $0\le x\le z$ of
$$
 \left(2(z-x)b+\frac{x^2}{2}\right)m+
 \frac{\omega P_b(m)}{g}
 +\begin{cases}0& b>a,\ \omega d\ge g,\\2bm&\text{otherwise},\end{cases}
 \qquad \omega=z\min(F_0,M_x).
$$
Indeed (2) allows the retained cost to use $P_b(m)-dN_0$ for $b>a$,
which already covers the extra $N_0$ in the first branch. If no label
is retained, the same conclusion follows from the horizontal charge
alone. The argument for the derivative equation needs only the assigned
sections, and the curve duality argument is used only when there is
a retained smooth point.

## 4. Counting missed sites with a higher interpolation order

For $j\ge3$ let $O$ count the sites outside the full core union and
let $h_0$ be the degree of its primitive direction. If $O\le O_{\max}$,
put $Y_0=n-O_{\max}$ and use
$$
 g_0=\max_{1\le i<j}\left[
 Y_0-e-d-\left\lfloor\frac{Y_0i(i+1)-2ijC+j(j-1)d}{j(j-1)}\right\rfloor
 \right].
$$
The pair inequality of the previous proof bounds $h_0$ by the floor
at $Y_0=n-O$. The expression outside the maximum is nondecreasing
in integer $Y_0$ because $i(i+1)\le j(j-1)$. Hence $t-O-d-h_0\ge g_0$.
Use the head charge $\min(j(e+1),n+(j-1)O_{\max})$.

Let $m_i$ count the uncovered sites missed by the selected $t$-set.
For a retained tangent off the head line there are at least
$t-O+m_i-\ell_i$ regular covered agreements. The transverse determinant
has degree at most $d+h_0+c_i$, so $c_i+\ell_i\ge g_0+m_i$.
On-line tangents cost at most $2bm$ by the linear polar.

Suppose $O\ge L$. Choose any $L$ uncovered sites, common to all sections.
Take a new ordinary board of orders $r_2+u$ there and $r_2$ elsewhere,
with weight strictly below
$$
        W_2=r_2t+u(L-D_2),\qquad 0<D_2<L .
$$
Let $B_2=\lfloor(W_2-1)/d\rfloor$ and take the least plane cap
$S_2\ge\max(B_2,r_2+u)$ with positive surplus. In the ordinary row
formula use $(n-L)J(r_2)+LJ(r_2+u)$. Every section with $m_i<D_2$
kills the new equation by the weight cutoff. Unless $G$ divides
the equation, at most $b S_2+m B_2$ labels do this by the resultant.
Therefore the off-line retained population times $g_0+D_2$ is at most
the total retained cost plus $D_2(bS_2+m B_2)$.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaUncovered.lean)
proves this counting step, including its extension to several cutoffs.

Using $g'=\min(d,g_0+D_2)$, the resulting price including on-line
and excluded labels is
$$
      p_b m + \frac{P_b(m)+D_2(bS_2+mB_2)}{g'},
 \qquad p_b=\begin{cases}2b& b>a,\\4b& b\le a.\end{cases}      \tag{3}
$$
For $b>a$ this uses $g'\le d$ in (2). Division can occur only in the
rectangle $b\le B_2,\ m\le S_2$. Check an additional bound there,
either (3) with $D_2=0$ or the determinant bound of §3. With no
auxiliary board, (3) with $D_2=0$ applies throughout.

## 5. Profiles and replay

| Rate | $K$ | $r$ | $R$ | $(l,a,y)$ | Slope rows per site | Surplus |
|---|---:|---:|---:|---|---:|---:|
| Half | 146,000 | 233 | 401 | $(11,15,317)$ | 53,366 | 552,703,654 |
| Quarter | 50,000 | 142 | 240 | $(7,14,191)$ | 12,866 | 664,260,763 |

Start at $O_{\max}=n-U$. For each listed auxiliary use $L\le O\le O_{\max}$
then set $O_{\max}=L-1$. Finish with the unweighted price.
Each tuple is $(L,D_2,r_2,u)$ with its first two entries in millions
except in the last row.

| Rate | $j$ | Auxiliary choices in order |
|---|---|---|
| Half | 4 | $(57,11,132,20)$, $(41,7,125,23)$ |
| Half | 5 | $(52,9,123,22)$ |
| Half | 8 | $(40,6,109,23)$ |
| Quarter | 3 | $(243,98,48,12)$, $(195,71,39,14)$, $(150,50,39,16)$ |
| Quarter | 4 or 5 | $(150,50,45,17)$ |
| Quarter | $j\ge6$ and $n-U\ge42,000,000$ | $L=\lfloor9(n-U)/10\rfloor$, $(L,\lfloor28L/100\rfloor,56,26)$ |

For quarter $j=3$ the possible divisor rectangle uses the determinant
with terminal degree 8. Other rectangles use the original transverse
gap. At $j<3$ use the determinant throughout with terminal degree
24 for half $j=0$, 1 for half $j=1,2$ and 26 for quarter.
Terminal degree 1 uses $(1,1)$ throughout. Otherwise start with
$(1,1),(3,2),(4,3)$ through $m=6,12,z(z-1)$ respectively, then degree
$z$ and the order maximizing $o M_z t-n\binom{o+2}3$ over $1\le o\le z$.
Truncate each band at the applicable plane cap.

For each interval use the [same affine allocation](mca-tangent-rank.md#6-finite-allocation).
For the plane cap, an affine surplus $c+ds$ with $d>0$ first
becomes strictly positive at $1+\lfloor-c/d\rfloor$, subject to the
specified minimum. To fit the two prices together let
$R_0=2n-J-(s-S)(B-v)$ be the remaining allocation. At each endpoint
an inequality $pm+q\le g(\alpha m+\beta b)$ and the budget imply
$$
 g(mv-bS)\alpha\ge (pm+q)v-bgR_0 .
$$
Depending on the sign this restricts the lower or upper end of the
candidate interval. Test integers from the lower end and compute the
least allowed integer $\beta$ for each. We need only a feasible pair.
The search need not find an optimum. Rechecking both prices directly
also covers the separate resultant bound.

The [script](../../../scripts/probes/probe_mca_uncovered.py)
checks the prices at both plane endpoints for every allowed value
degree and derivative degree and every residual equation degree. It
also checks the four corners of the bilinear bill, whose upper bound
is proved in Lean by `charge`. Run
`python3 -B scripts/probes/probe_mca_uncovered.py`.

| Rate | Head counts | Intervals | Endpoint tests | Worst $j$ | $O_{\max}$ | $\alpha$ | $\beta$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Half | 302 | 306 | 390,336 | 4 | 56,999,999 | 8,208 | 540,575 |
| Quarter | 261 | 282 | 395,114 | 15 | 63,243,604 | 3,776 | 85,217 |

Both maxima are below the budget. Safety extends to smaller error
counts by monotonicity. A failure of these inequalities at larger
counts would only reject this certificate.
