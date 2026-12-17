# Two more isolated linear cases at half rate

We can keep a linear equation in the fourth jet even at degree
sixteen and weight eight if its highest-degree terms are sufficiently
restricted. The same phenomenon occurs at degree ten and weight
nine. Both cases use the same argument. The point is that reducing
the total degree by one always puts a monomial inside the third
degree allowance. This gives a large space of deformations on
which one can still count the common zeros exactly.

Use $t$ for the number of jet factors, $x$ for the number in
positive slots, and $b$ for the derivative weight of a monomial.
Let $H$ be an equation linear in $Y_4$, with caps $(d,w)$ on
$(t,b)$. Use the independent Taylor tail hypothesis of
[graded volume](graded-volume.md) on regular solutions. The
following are bounds on that isolated population over the packed
function field, in characteristic $p>k+3$ with $k\ge6$.

| $(d,w)$ | Additional hypothesis on every monomial | $a$ | $V$ | $M$ |
|---|---|---:|---:|---:|
| $(16,8)$ | $3t+2x\le51$ | 4 | $84311/36$ | $6335/2$ |
| $(10,9)$ | $2t+b\le27$ | 2 | $13627/6$ | $11025/4$ |

In either case the number of solutions is at most
$$
                 Vk^4-\frac{M}{6}(k-3)^4.                    \tag{1}
$$
These are population estimates within the two specified cases.
The hypotheses on the coefficients and the treatment of the
remaining trajectories must be proved separately.

## The grading and the numerator recurrence

Write $E=d-1$, $G=w-3$, $\lambda=at+b$, $L=aE+w$.
We have $\lambda(H)\le L$. In the first row only monomials with
$t=16$ need checking. Then $x\le1$ and $b\le4$, as required.
In the second row this is the assumed cap.

Take $S=H_{Y_4}$, $R=\mathcal L S$, $B=\mathcal L H$, $C=B_{Y_4}$
as in [the graded numerator argument](graded-bases.md#taylor-numerator-presentations).
Let $J=L-a-3=a(E-1)+G$. Use level-one caps $(E,G,J)$. The
raising operator $\mathcal L$ adds at most $(0,1,1)$, and a last
partial saves $(1,4,a+4)$. This gives the following caps before
deformation.

| Symbol | Caps | Local weight |
|---|---|---:|
| $H$ | $(d,w,L)$ | |
| $S$ | $(E,w-4,J-1)$ | 3 |
| $R,C$ | $(E,G,J)$ | 1 |
| $B$ | $(d,w+1,L+1)$ | 2 |

The operator $\mathcal V=S\mathcal L-B\partial_{Y_4}$ adds at
most one level. As $H$ is linear in the last jet,
$\mathcal VS=SR$ and $\mathcal VB=S\mathcal LB-BC$.
For $R,C$ and coefficient polynomials use the displayed definition
of $\mathcal V$. The resulting replacements increase local weight
by at least one with the stated caps, even when each generator
is charged its full caps. Starting with $N_1=-B/5$, the recurrence
$(5+j)N_{j+1}=(\mathcal V-jR)N_j$ gives local weight at least $j+1$
and caps $(1,4,a+4)+j(E,G,J)$. The four numerators for
$j=k-4,\ldots,k-1$ therefore fit level $k$ and have weight at least
$k-3$. Fix these presentations before changing the five generators.

## A smaller endpoint for the deformation

Make the shifted cover $Y_i=\xi_i+Z_i^{12}$ of
[the lifting argument](graded-volume.md#lifting-and-deforming),
using constants avoiding the coordinates of any finite set of
targets. Each such target lifts to $12^5$ distinct simple targets.
At the other endpoint use independent generic polynomials with
the following caps on total degree and derivative weight,
multiplied by twelve.

$$
 (s_i,t_i)_{i=1}^5=
 \big((E,w),(E-1,w-4),(E-1,G),(E,w+1),(E-1,G)\big).
$$

The order is $H,S,R,B,C$. These fit the scaled third caps in
the table since the corresponding $\lambda$ bounds are exactly
$12(as_i+t_i)$. Interpolating the generators linearly therefore
preserves all caps and local weights of the fixed presentations.

We claim that the new endpoint has $12^5M$ simple common zeros,
where
$$
            M=\frac{\prod_i t_i}{24}
              \left(\sum_i s_i/t_i-25/12\right).             \tag{2}
$$
As in [the finite graph count](finite-taylor-graph.md#counting-the-base-points),
homogenize by two slack variables $u,v$ of degrees $(1,0),(0,1)$
and give $Z_i$ degree $(1,i)$. On the open with some nonzero
coordinate in each of $(u,Z_0)$ and $(v,Z_1,\ldots,Z_4)$,
the systems can prescribe independent values. The only possible
exception is the fourth system for $(d,w)=(10,9)$ whose pair
is $(9,10)$. Indeed, a nonzero $v$ can supply the second degree,
as can any single positive slot of index dividing twelve if there
is room in the first degree. Every pair satisfies $2s_i\ge t_i$.
Thus only the locus $v=Z_2=Z_3=Z_4=0$ needs further attention.
It has dimension at most three and the other four independent
conditions already exclude it generically.

On the rest of the boundary $uv=0$ five conditions in dimension
at most six leave dimension at most one, too small for a
two-dimensional scaling orbit. On the affine chart independent
constants and linear terms give arbitrary first derivatives at
fixed values, so a singular common zero would impose a sixth
condition. This proves simplicity on the affine chart and excludes
boundary zeros on the stated open.

The corresponding Koszul complex is exact in positive homological
degrees on that open. The irrelevant homology contributes nothing
in high bidegrees $12l(E,G)$ since $E>G>0$. Every monomial has
at least $12l(E-G)$ factors in the first group and at least $3lG$
in the second, up to bounded shifts. The same argument kills the
kernel of evaluation modulo the equations at the simple point
orbits. Fixed affine point separators give surjectivity in large
bidegrees. Thus the fifth backward difference of the ambient
monomial count gives the number of points. The twelvefold shifts
fix all residues. In the chamber of total cap $s$ above weight
cap $t$, the leading form is
$(5st^4-(25/12)t^5)/(24\cdot5!)$. Its mixed difference gives
(2) after division by $12^5$. Only the large residual bidegrees
must stay in this chamber. The exceptional direction $(9,10)$
is allowed.

## The moving hypersurface

At level $l$ write $r=12l$. The upper bound on the dimension of
the moving hypersurface is the monomial count at $r(E,G,J)$
minus the count after subtracting $12(d,w,L)$, by injectivity
of multiplication. On the full space the total cap at derivative
weight $b$ is
$$
               rE-\left\lceil (b-r(G-a))_+/a\right\rceil .
$$
All widths in the zero slot stay positive for large $l$, since
$E-1>G$ in both cases and the positive length is at most $b$.

With two caps only the coefficient of $12^5 l^4/24$ in the
difference would be
$$
               V_0=\frac{G^4d}{24}
                    +\frac{wG^3}{6}(E-25G/48).
$$
This follows by differentiating the leading form above or counting
the common layers and the $12w$ top layers separately.
On common layers above $r(G-a)$ the degree drop is now $12L/a$
in place of $12d$. The drop is integral since $a\mid12$.
The bounded number of layers where the breakpoints differ
contribute only $O(l^3)$. The positive-slot simplex has volume
$y^4/(24\cdot4!)$ at weight bound $y$.
On the top layers the total cap is now smaller by $r+O(1)$.
The number of positive-slot monomials at a single weight $rG+O(1)$
is $(rG)^3/(24\cdot3!)+O(r^2)$ by eliminating slot one.
Consequently the corrected coefficient is
$$
 V=V_0+\frac{(G^4-(G-a)^4)(w-a)}{24a}-\frac{wG^3}{6}.
$$

Finally lift the simple solutions at the two endpoints to the
moving hypersurface as in [graded volume](graded-volume.md#lifting-and-deforming).
The original targets have nonzero $S$ and the common zeros have
$S=0$. Use [simultaneous local interpolation](graded-volume.md#simultaneous-interpolation)
with weights $3,1,2,1$ on $S,R,B,C$ and the four fixed numerators.
All generators fit at most their local weight in levels. The
weighted local quotients subtract $M(k-3)^4/6$ after dividing
out the cover, giving (1).

At $k=2^{29}$ the ceilings in table order are
$150705840377393961774077573550982052997$ and
$150517763719464657684428651817104709970$.
The [verifier](../../../scripts/probes/fourth_order_lists/graded_cells.py)
checks the caps and both formulas against exact covered lattice
differences at three starting levels. Run it with assertions enabled.
