# Two products of derivatives in the half-rate MCA bound

Let $n=2^{30}$, $k=2^{29}$ and p be a prime at least the BLS12-381
scalar prime. For **every injective grid** over this field, every
positive finite width and tolerance $2^{-128}$, the written proof
below gives safety through **344,548,885 errors**. The first failure
is at least **344,548,886**, a gain of 201,061 over
[the mixed fourth-jet graph](mca-mixed-graph.md).

## Which powers of the fourth derivative really occur?

The previous calculation paid for a fourth derivative R each time
the equation was differentiated. But on the regular graph we know
$SR=-D_0M$, where S is the last partial of the active equation M.
Whenever both S and R occur, we can remove R. A high power of R
that remains usually carries a high partial of M. Keep the products
$R M_{33}$ and $R M_{333}$ as two extra variables. A derivative can
then raise the weighted sum of their exponents and the R exponent
by at most one, even though a bare R now weighs three.

This improves the result only if we also pay for the equations
defining both products. I compute that cost by projecting onto the
three extra exponents. The calculation in §3 reduces an eight-variable
intersection to five-variable volumes. It also explains why adding
a third product of the same kind stops helping for this model. This
last limitation concerns a specific family of degree bounds.

## 1. Interpolation

Use the projection, nonjoint supports, divided Taylor chart, strict
assignment and notation of [the mixed graph proof](mca-mixed-graph.md)
§1. In particular $\Delta$ weights the site variable by one,
the jets by $D=k-1$ and the scalar by zero. Take

    A = 729192939,    γ = A−D,    m=108,    V=146,    W=62,    L=17.

Bound scalar-plus-jet degree by H, total jet degree t by V, derivative
index I by W and third exponent ℓ by L. With $x=i+j+\ell$ impose

    j+2ℓ ≤ 34,    j+ℓ ≤ 28,    2j+3ℓ ≤ 57,    x ≤ 2 floor((184−t)/2).

The final inequality implies $t+x\le184$. Use the same mixed gain
formula as in the previous proof, substituting the displayed caps.
The population, first moment and local rank bound are

    (N,J,R) = (H+1)(884193,76223796,26680298)
                   − (76223796,7634823882,1528122590).

At $H=4201$, $108AN-DJ-nR=125083331926>0$.
The primary triple is $P=(4201,146,62)$. At most one third-order
factor can have index $e\ge32$. Give it the Individual section of
the same shape, with respective heights $H_e$ from 32 through 62,

    6840 6495 6177 5928 5710 5506 5343 5197 5061 4949 4850
    4757 4680 4610 4547 4494 4447 4404 4369 4337 4310 4287
    4267 4251 4238 4227 4219 4213 4208 4205 4203.

The division loss of the previous proof uses the same lower corner
$(\lceil e/3\rceil,\lceil e/3\rceil,e,1)$. There is at most one
division. The smallest remaining dimension is 701,703,844,386.
The primitive quotient argument and restoration by the separant
preserve all linear bounds. Use e=0 if the Individual step is absent.

## 2. Three equations on the enlarged graph

Use ordinary jets over $K=\mathbb F_p(X)$. Work on the open
of each reduced threefold cut by the assigned factor f and its
proper section as in [the previous graph](mca-mixed-graph.md) §2.
Keep the same two excluded boundaries and scalar ends. Use the
following six base grades on $Z,U_0,U_1,U_2,U_3$,

    c+t,     t,     I,     t+x,     j+2ℓ,     2j+3ℓ.

For $54\le e\le62$ choose base and section caps

    b = (H,146,max(e,58),184,34,57),    U = (H_e,146,62,184,34,57).

For $32\le e\le53$ use only the first three grades with
$b=(H,146,e)$ and $U=(H_e,146,62)$. Denote by v the actual maxima
of f in the grades used. Its index is e throughout. Truncate all
following vectors to the grades used,

    u = (1,1,3,2,2,3),    σ = (0,0,1,1,1,2),    ρ = u+σ,
    G = b+σ,    E = G−u,    L = E−u,    G₀ = G−ρ.

Here u is the weight of the third jet, σ bounds one shift and L
is now a vector. Let $M=0$ be the active equation from the chain
of f. At active order three put $S=M_3$, $F=M_{33}$,
$K_3=M_{333}$, with subscripts for jet partials. Use

    D₀ = ∂X + U₁∂₀ + U₂∂₁ + U₃∂₂,    N = D₀M.

Adjoin R, B and C by the following three successive proper cuts
over the open $S\ne0$,

    N + S R = 0,     B = R F,     C = R K₃.

These preserve the ambient graph even when one of F and $K_3$
vanishes. Write $q_1,q_2,r$ for the exponents of B, C and R and
assign them weights E, L and ρ. For a cap vector Y and a projection
polytope Q define a body by

    base grades + q₁ E + q₂ L + r ρ ≤ Y,    (q₁,q₂,r) ∈ Q.

In the projection use the coordinate unit vectors $e_1,e_2,e_r$.
The three equations fit the following bodies in order,

    Γ = (G, conv(0,e_r))
    Λ₁ = (E, conv(0,e_r,e₁))
    Λ₂ = (L, conv(0,e_r,e₂)).

The per-unit body for the remaining tests is
$\mathcal T=(E,\operatorname{conv}(0,e_1,e_2/2,e_r/3))$.
It imposes $\Psi=q_1+2q_2+3r\le1$.

To check the weighted recurrence let $\delta$ denote the total
derivative on the ambient regular chart and $V=S\delta$. Write

    J₀ = D₀²M,     J₁ = 2D₀S + M₂.

Use $SR=-N$ in the graph ring before expanding. On any base
polynomial P and then on R we obtain

    VP = S D₀P − N P₃,     VR = −J₀ − R J₁ − R B.

Indeed $(D_0+R\partial_3)^2M=J_0+RJ_1+R^2F$ with R held fixed.
For $a=F,K_3$ let $B'=Ra$. The product rule gives

    VB' = −N D₀a − N R a₃ − a J₀ − B' J₁ − B' B.

Use $Ra_3=C$ for $a=F$ and leave $R M_{3333}$ for $a=K_3$.
Every term increases Ψ by at most one. In particular the two
transitions have weights $1\to2$ and $2\to3$. The base increments
are at most E since $J_0$ fits $E+\rho$, $J_1$ fits E, and the
partial bounds on F and $K_3$ are $b-2u$ and $b-3u$. The denominator
derivative $\delta S=D_0S+B$ also fits E with $\Psi\le1$.

Represent the jet of order $4+i$ by $M_i/S^i$. Starting at $M_0=R$
use $M_{i+1}=VM_i-i(\delta S)M_i$. The numerator has base bound
$\rho+iE$ and $\Psi\le3+i$. Thus through $i=k-1$ it fits
$(k+4)\mathcal T$. This reasoning uses the ambient derivation
before restriction to the threefold.

At a lower active order j take $R=B=C=0$ as three proper cuts,
placing all selected witnesses at those dummy coordinates.
M has already lost u in its base bounds by a third-jet partial.
Use the existing $U_{j+1}$ as the next jet with its defining
equation among the compatibility tests. For the shift through
$U_{j+1}$ write $\sigma_j$ for the maximum increment, including
zero. The two bounds of the earlier recurrence are

    b−u−u_j+σ_j ≤ E,     b−u+2σ_j−u_(j+1) ≤ E

with $u_j$ the base weight of letter j. These representatives
need none of the extra coordinates. In every case the short tests
use jets through order six. Padded to denominator $S^6$, each
letter costs at most $7\mathcal T$ and $7H<k$. Compatibility,
the derivatives through active order of lower jet partials and
the terminal equations of orders k through $k+j$ consequently fit
the same body $(k+4)\mathcal T$.

The rank and persistence proof of [higher variations](mca-higher-variation.md)
§§1–2 applies over K since $\Delta(f)<108A<p$. The extra equations
are graphs on the selected open. They do not remove any fixed-scalar
variation there. Work over K for the derivation, extending scalars
only to compute degrees. Common curves with varying scalar cost at
most $n-A+1$ and the scalar segment of the terminal body pays at
least $(k+4)(H-1)$. Any positive-dimensional component with constant
scalar costs at most one. The terminal body after scaling contains
the unit simplex in all eight coordinates.

## 3. Projecting the mixed volume

For cap vectors on the five base variables use brackets for the
polarization of $5!$ times Euclidean volume. With all six grades
take the slice polynomial of [the mixed graph](mca-mixed-graph.md)
§3 before integrating y, evaluated at $y=0$. With three grades
use $P_5/120$ as ordinary volume. Products within brackets denote
symmetric multilinear products. In particular $[v,U,E^3]$ has
three E directions. The open cost is at most $(k+4)^3$ times

    [v,U,E³] + [v,U,G₀, Q₂],                                      (1)
    Q₂ = E² + (E−ρ)(E+G/2)/2 + (E−ρ)(L−ρ)/6.

This section derives (1) and a limit on the savings from further
products.

### Why the same five-dimensional polynomial works

The base bounds remaining at projection vertices of the three
graph bodies and the terminal body are among

    G, G−ρ, E, E−ρ, L, L−ρ, 0, E−ρ/3, E−L/2.

They and U satisfy the closed chamber inequalities of the earlier
volume formula. In three grades this just requires height at least
degree at least index at least zero. For six grades, with coordinates
$(h,d,w,F,a,C)$, add

    F≥2w,    w≥F−d≥max(w/2,w−3a/4),    w≥C≥3a/2,    2a≥C.

Use the **closed** inequalities here. At indices 54 to 58 some
residual bodies have $w=C$. Positive multiples of U put the sum
in the interior. For every point of the projection the residual
bounds are convex combinations of those at its vertices. Base
bodies add by Minkowski sum throughout this chamber by the common
vertex maps. Therefore a sum of the projected bodies has the
Minkowski sum of the projections as its projection, and the fibre
at each point has the summed base caps minus the fixed cost
$q_1 E+q_2 L+r\rho$. This cost is independent of the decomposition
of the point.

Use the downwards hull of the actual exponents of f for the first
direction. The mixed Bézout argument of the earlier graph proof
bounds the cost by the product with U, the three graph bodies and
three copies of the scaled terminal body. A common complete toric
refinement can retain the affine chart since all polytopes are
downwards closed. Cut by f first, then the proper section, then
the three proper graph equations above the open. Extra components
over excluded boundaries can be dropped. The remaining cuts are
against nef classes. The same bounds apply if different components
use different equations within those bodies.

For precision about v, take positive coefficients on U and all
four enlarged bodies. In the first variation of their summed volume
each facet contributes its seven-volume times the support of the
first direction on its outward unit normal. Pure projection facets
and lower coordinate faces contribute zero. On the other faces use
the corresponding entry of v divided by the length of the defining
row. This gives the derivative obtained by moving the base caps
by v, leaving the projection unchanged. It is an upper bound
coefficient by coefficient. Each exposed face of the sum is a sum
of exposed faces and its seven-volume polynomial has nonnegative
mixed coefficients. The prism formula thus bounds the coefficient
with **one** arbitrary first direction. All other directions are
kept within the chamber. This argument permits an arbitrary actual
v without asserting that its own base volume equals the chamber
polynomial.

### Integrating over the three exponents

Here is a way to do the calculation without enumerating cones in
eight dimensions. Use formal symbols for base cap directions.
The degree-five part of the exponential of a cap vector X represents
the ordinary volume $[X^5]/5!$. Differentiate in v and U. We need
the degree-three part in the remaining symbols, with bracket against
v and U understood. This convention follows directly from the
multinomial expansion. Formal exponentials below are used only
through that degree. Equivalently one may insert a small real
linear functional on the cap space and extract the homogeneous
Taylor coefficients at zero.

To see where the saving stops, allow m additional product coordinates
of weights $A_i=G-iu$ for $1\le i\le m$. Here m is independent of
interpolation order. Each graph triangle has projection
$\operatorname{conv}(0,e_r,e_i)$ and base cap $A_i$. The terminal
projection has $\sum i q_i+(m+1)r\le1$ and base E. Apply the argument
whenever all the relevant residual caps lie in the same closed
chamber. For the actual calculation $m=2$, $A_1=E$, $A_2=L$.
No assumption about additional algebraic equations is needed for
this volume identity.

Give the first graph segment coefficient g, the triangles
coefficients $s_1,\ldots,s_m$ and the terminal body coefficient t.
The exponential to integrate over the summed projection is

    exp(gG + tE + Σ(s_i−q_i)A_i − rρ).

Differentiate once in g and each $s_i$ at zero. The degree-three
part that remains is a multiple of $t^3$ by homogeneity. Integration
in t from zero to infinity with weight $\exp(-t)$ extracts exactly
the third derivative at zero since the third moment is $3!$.
All integrals of formal coefficients converge. Thus this procedure
has precisely the normalization of the mixed product.

The g segment adds g to the upper r endpoint over every q.
Replacing r by $r+g$ before differentiating gives a bottom slice
at $r=0$ and the same integral at $g=0$ multiplied by $G-\rho=G_0$.
For the bottom slice put $z_i=s_i-q_i$. The projection condition is

    z_i ≤ s_i,    Σ i max(−z_i,0) ≤ t.

The integrand on this slice is independent of the $s_i$ in these
coordinates. Differentiating all upper limits puts $z_i=0$ for
every i and gives $E^3$ after extracting the cubic. This is the
first term of (1).

For the remaining integral put $p_i=\max(z_i,0)$ and
$h_i=\max(-z_i,0)$. A triangle can pay for $s_i$ units in total of
$r$ and $q_i$. Covering $q_i$ needs at least $h_i$ units from the
terminal projection. The first $\sum p_i$ units of r are then
free. For $r=\sum p_i+y$ with $y\ge0$, the least t required is

    Σ i h_i + κ(y).

Here κ is piecewise linear from zero with successive slopes
$1,2,\ldots,m,m+1$ on lengths $s_i-p_i$ for $i=1,\ldots,m$
and then infinite length. Indeed releasing one more unit of r
from triangle i costs i terminal units spent on $q_i$. Fill the
cheapest available release first. This is optimal by exchanging
any two out-of-order releases. Direct terminal r costs $m+1$ per
unit.

The region $0\le r\le\sum p_i$ contributes zero after differentiating
all $s_i$. In each orthant the $s_i$ of the negative coordinates
are absent and the all-positive orthant has r length zero when
every upper limit is zero. In the other region write $I$ for the
indices with $z_i<0$. For $i\notin I$, integration of $p_i$ from
zero to $s_i$ followed by differentiation at zero evaluates the
integrand at $p_i=s_i=0$. This holds also for its $s_i-p_i$
dependence by continuity. For $i\in I$ the integral over $h_i$
is from zero to infinity. Integrating t first gives the factor
$1/(1-E)$ and each such $h_i$ contributes $1/D_i$, where

    D_i = i(1−E)+A_i,    L_i = i(1−E)+ρ.

For the remaining y integral the available finite intervals now
have lengths $s_i$ for $i\in I$ only. Its value is

    Σ_{j∈I} exp(−Σ_{i∈I,i<j} s_i L_i) (1−exp(−s_j L_j))/L_j
      + exp(−Σ_{i∈I} s_i L_i)/L_(m+1).

For nonempty I only the last finite interval and the infinite
interval survive all remaining differentiations. With $j=\max I$
they give $\prod_{i\in I,i<j}(-L_i)(1-L_j/L_{m+1})$.
The empty set gives $1/L_{m+1}$. Summing over I and grouping by j,
put $W_0=1$, $W_j=\prod_{i\le j}(1-L_i/D_i)$. The resulting series,
before multiplication by $G_0$, is

    (1/(1−E)) · [ Σ_{j=1}^m W_(j−1)/D_j + W_m/L_(m+1) ].

This follows by telescoping $W_{j-1}L_j/D_j=W_{j-1}-W_j$.
Each factor $1-L_i/D_i=(A_i-\rho)/D_i$ has zero constant term.
Only degree two of this series is needed. For every $m\ge2$ it is
exactly $Q_2$ of (1), since $D_1=1$, $D_2=2-G$ and the next
denominator has constant term three.

For an independent form put $M'=3E-\rho$. The quadratic equals

    E²/3 + (M')²/6 + M'G/12 − EG/6.

Thus two products reach the limit of this particular extension.
Further gains require changing the supports, the weights or the
degree argument. For the stated parameters an independent direct
polarization in eight dimensions agreed with all 120 rational
coefficients across the 31 positive Individual indices.

## 4. Removing the other factors

Here h,d,w are actual height, jet degree and derivative index of a
factor or product. Use the ordinary sections below with caps on
$c+t,t,I,\ell,t+x$. The embedding only has to fit the factor missed
by the section. This distinction allows a much smaller embedding
when two factors remain. For example, if their total index is six,
each has index three.

| Step | m,H,V,W,L,F | Embedding | Net dimension at least |
|---|---|---|---:|
| B1 | 150,7300,203,87,23,257 | 4201,146,31 | 134794988173450722 |
| B2 | 240,14000,325,139,36,410 | 4201,62,19 | 18047269626792167960 |
| E1 | 450,65000,611,261,68,770 | 2300,44,14 | 1791167960490679421728 |
| E2 | 1500,300000,2037,870,225,2565 | 2300,30,9 | 606541156203181541673688 |
| M1 | 2600,800000,3531,1560,403,4420 | 2300,23,7 | 50142541042581073323601754 |
| M2 | 2600,800000,3531,1492,439,4446 | 2300,20,7 | 20546628716945260746410324 |
| I | 2800,650000,3802,1607,473,4788 | 2300,10,7 | 17471663938252255462859026 |
| P1 | 7100,2700000,9643,4004,760,12162 | 2300,19,3 | 9862167083388364223120333058 |
| P0 | 4000,1800000,5432,2260,420,6840 | 2300,9,3 | 192782346110190346434844578 |
| P2 | 9000,4600000,12223,5076,963,15417 | 2300,9,3 | 27983768805737287531498240908 |
| P3 | 13000,14600000,17656,7332,1391,22269 | 399,9,3 | 509970578814423425922384031248 |

After every removal recompute the pending product. Restart with the
first applicable rule in order.

1. Use B1 while $d\ge63$ or $w\ge20$. The Individual step already
   bounds each missed index by 31. Use B2 while $h\ge2301,d\ge45$
   or $w\ge15$. Freeze the product separant at $(2300,44,14)$ to
   pay for all singular assignments, including intersections. Drop
   factors without regular assignments. Every remaining factor
   now has a strict regular witness.
2. Use E1 while $d\ge31$ or $w\ge10$, then E2 while $d\ge24$ or
   $w\ge8$. Use M1 while $d\ge23$ or both $d\ge21,w\ge4$. If d is
   still at least 21 we have a single factor of index three and
   degree 21 or 22. Apply the signed section S3 below.
3. At $w=7$ use M2 if $d\ge8$ or two factors remain. Otherwise
   there is one factor with $3\le d\le7$. Write $\delta=\Delta(f)$.
   Use I with reduced tightening when $\delta<5D$. For $\delta\ge5D$
   use I at $h\ge700$ and the signed section S7 at smaller height.
4. At $w\le6$ any remaining pair has two index-three factors.
   Use P1 if $d\ge11$. Each degree is at most 19 since the total
   is at most 20. Otherwise each degree is at most nine. Apply P0
   to a single factor with $\delta<4.51D$, if present.
5. In a remaining pair both weights are at least $4.51D$. If their
   sum is below $9.54D$, each is below $5.03D$. Use P2 with reduced
   tightening on the product. For larger total weight use P2 with
   ordinary tightening at total height at least 400 and P3 otherwise.

### The smaller tightening

For an assigned strict regular factor f write s for its evaluated
last partial. At a mark y of chart order $m_y$ the
[third commutator](mca-third-quotient.md) §2 gives
$\operatorname{ord}_y s\ge m_y-1$ with order at least three at
every equality site. If there are j equalities, then

    Σ_marks ν_y(f) ≤ deg s + j ≤ δ−D+j,    3j ≤ δ−D.

In particular $\delta\ge4D$ by strictness and the excess of the
sum over δ is at most $(\delta-4D)/3$. For the pending product
every other factor is nonzero on this regular witness and its
orders sum to at most its weight. Thus only the assigned factor
pays excess. The integer tightening β can be $\lfloor bD/300\rfloor$
for $b=100,51,103$ in the reduced I, P0 and P2 cases respectively.
Use $\beta=\gamma$ everywhere else.

Here are the lower corners $(h_0,z,w_0,l_0,g_0)$ for height,
$\Delta/D$, index, last exponent and $t+x$. They follow from the
triggers and the inequalities $h\ge d\ge\lceil w/3\rceil$,
$\Delta\ge dD$ and $\max(t+x)\ge\max(d,2\lceil w/3\rceil)$.
A weight lower bound alone would give no corresponding bound on
$t+x$.

| Step | Corners in trigger order |
|---|---|
| B1 | (63,63,3,1,63), (7,7,20,1,14) |
| B2 | (2301,1,3,1,2), (45,45,3,1,45), (5,5,15,1,10) |
| E1 | (31,31,3,1,31), (4,4,10,1,8) |
| E2 | (24,24,3,1,24), (3,4,8,1,6) |
| M1 | (23,23,3,1,23), (21,21,4,1,21) |
| M2 | (8,8,7,1,8), (3,8,7,2,6) |
| I ordinary, reduced | (700,5,7,1,6), (3,4,7,1,6) |
| P1 | (11,11,6,2,11) |
| P0 | (1,4,3,1,2) |
| P2 reduced, ordinary | (2,8,6,2,4), (400,9.54,6,2,4) |
| P3 | (2,9.54,6,2,4) |

Apply the division proof from [the mixed graph](mca-mixed-graph.md)
§1, replacing γ by β. In division a deduct β times the population at

    H−a h₀, floor((mA−1−a floor(zD)−(a−1)β)/D),
    W−a w₀, L−a l₀, F−a g₀.

A negative cap gives zero. The last cut is valid by additivity of
the maximum of $t+x$. For each section use the ordinary chart rank
of [the pooled calculation](mca-pooled-degrees.md) §2 with this
extra cut on the outer space. It is the rank formula of the previous
proof with the two bounds on s replaced by the same two bounds on
$\min(s,F-t-x)$. All ordinary outer sections in this table satisfy $DV<mA$.

For clarity, the verifier sums the many division populations by
finite differences. Fix ℓ and $x=i+j+\ell$. The number of possible
j is $1+\min(x-\ell,W-2\ell-x)$ and the upper t endpoint is
$\min(V,F-x)$. Sum $H+1-t$ for t from x to that endpoint, capping V
also by H. Split x at the two switches and the endpoints. On
each parity of ℓ the switches and endpoints are affine. Between
their crossings the resulting sums have degree at most five in
the half-exponent. Six samples therefore suffice by Newton summation.

### Signed sections

Use the direct comparison (S) of
[the mixed graph](mca-mixed-graph.md) §6 with no F cap.
For S3 use $(m,H,V,W,L)=(2000,1500000,2720,1300,360)$ at
$w=3,d=21,22,h\le2300$. For S7 use
$(2000,2100000,2720,980,400)$ at $w=7,3\le d\le7,h\le700$.
Use the upper h endpoint for θ. Write $d_0=d$ for S3 and
$d_0=\max(5,d)$ for S7. Replace d by $d_0$ in the offset and
in the lower bound for $\delta/D$ only. The last exponent cap
of the S7 inner space is redundant even after subtracting two.
The minimum surpluses divided by $mM$ and rounded down are
1,666,460 and 1,726,417 for S3 and
974,121, 772,475, 369,860, 205,132 and 554,834 for S7 in increasing
degree. The embeddings are $(2300,d,3)$ and $(700,10,7)$.

The remaining regular factor, if present, has $h\le2300,d\le20$
and $3\le w\le6$. Apply the eight rows of the
[Newton and signed tests](mca-mixed-graph.md) §§4–6 at this A.
Subtract 7,061 times the positive slope of each surplus from its
value at 729,200,000. The 15,294 tests have respective minimum
margins in table order

    20308, 140442, 49226, 38464, 59053, 136742, 237239, 43464.

All remain strictly positive.

## 5. Counting the labels

Use $\tau=kn/A$, $B_1=2\tau+1$, $B_2=3\tau^2+B_1$ and
$C=4k^3+2B_2$. Take the polynomials $P_i$ of
[the mixed graph proof](mca-mixed-graph.md) §7, with

    J(Y,Z)·v = C D_v D_Z P₅(Y+(0,0,2))/20.

In these triples write $T=(2300,44,14)$ and $S_* = J(T,T)$.
Let M be the coordinatewise maximum over the following rows.

* Include $B_1\nabla P_2/2$, $B_2\nabla P_3/3$ and $C\nabla P_4/4$
  at $(H,146,64)$ for orders zero through two. The first has a
  zero index coefficient.
* Include $S_*$ for the singular assignments. For each removal in
  §4 use $J(Y,Z)$ with Y the embedding and Z the section triple
  of height, degree and index. Include the signed removals S3 and
  S7 here. Add $S_*$ to every removal row except B1 and B2.

The B1 removal gives the largest height and index entries. P3 with
the frozen cost gives the largest degree entry. This uses the
[ordinary degree calculation](mca-shared-price.md) §5 and the
[allocation by actual triples](mca-reserved-degree.md) §4. A factor
removed by B1 or B2 pays only once. For each factor still present
when the product is frozen, its share of the frozen cost remains
in the account even if it is subsequently removed. Each such
factor pays for at most one further removal.

At $e>0$ let p be the coefficient row in v of (1) multiplied by
$(k+4)^3$, plus the row

    (2B₂/C) J(b[:3],U[:3])

using the first three grades and padding by zeros. This last term
pays for the two exceptional boundaries by the original base degree
as in [the previous graph proof](mca-mixed-graph.md) §§2 and 7.
At $e=0$ set p to zero. Every entry is nonnegative. The cost before
the last regular factor is bounded by the ceiling of

    40H + H max(p₁,M₁) + 146 max(p₂,M₂) + e p₃ + (62−e) M₃
        + 184 p₄ + 34 p₅ + 57 p₆,

with absent entries zero. The scalar allowance covers both ends
at order three, the three lower orders and the pure scalar product
because $2\cdot17+3+1\le40$. The first three grades add over
disjoint factors. We use the actual index e even when we enlarged
the embedding to index 58. The last three terms are for the
Individual factor alone.

Without a survivor the maximum is attained at $e=62,H_e=4203$.
With a survivor we have $e\le59$. The respective prefix ceilings are

    154093407946446601496394075237470082239   (e=62)
    146465588158569385049700647444652525415   (e=59).

A survivor of index w has already paid only for the frozen row.
Reserve $\lfloor w(M_3-S_{*,3})\rfloor$ from the prefix. This
frees at least $3\cdot14\cdot10^{35}$. Use the eight terminal fees of
[the previous graph proof](mca-mixed-graph.md) §7, including its
locator count on the Newton rows. Only the two index-six fees
depend on A. At this A they become

    4600722578868349134112624934798088955   (2 ≤ d ≤ 15)
    9965998119053522738536406484626319130   (16 ≤ d ≤ 20).

Even the largest fee added to the second prefix ceiling minus
the minimum reservation fits within the first ceiling. Taking the
actual reservation in each of the 220 compatible cases gives
a maximum of 146768933178973831734261636633424080638, at
$e=54,w=6,16\le d\le20$.

For the smallest field considered, the allowed count is
$B=154095187621958656428822154526901524485$. The first ceiling
leaves 1779675512054932428079289431442246 below B. This proves
the stated safety through $n-A$ errors, including smaller radii
by monotonicity.

## 6. Checks and limitations

```sh
python3 -B scripts/probes/probe_mca_derivative_products.py
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.McaMixedGraph
./scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaDerivativeProducts.lean
```

The [exact verifier](../../../scripts/probes/probe_mca_derivative_products.py)
accepts `--only` with `intermediate`, `singles`, `terminal` or `prices`.
These check the ordinary dimensions and division losses, signed
comparisons, final comparisons, and the primary and Individual
heights, recurrence bounds, mixed coefficients and accounting.
At one fewer mark, $A=729192938$, H rises to 4202 and the same
calculation requires 154123509637436710687459233135731405717
at index 62. That refutes this numerical certificate at that
point. It leaves the actual threshold open.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaDerivativeProducts.lean)
checks the quadratic identity, dimension inequalities from supplied
counts, the pooled rows, the prefix ceilings from the mixed
coefficients, the terminal budget and the tolerance implication.
The rank formulas, geometric arguments and application of these
counts to MCA remain written proofs.
