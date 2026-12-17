# Pairing generators of the Taylor numerators at degree sixteen

For $k=2^{29}$, one equation of total jet degree at most 16, derivative
weight at most 8 and last degree one carries at most
$$
 \frac{19143}{8}k^4-\frac{4001}{6}(k-5)^4
 \ \le\ 143393933640286001336343377998452291923
$$
regular polynomial trajectories with independent Taylor tail
differentials. The leading coefficient is $41425/24$, below 1750.
This improves the [degree-sixteen charge](reduced-half.md#the-degree-and-base-point-calculations)
without further conditions on the coefficients. It is a written isolated
count. A list bound also needs the other populations.

Use $K=F(X)$ with $X$ transcendental, after scalar packing if necessary,
in the sponsor prime characteristics. Count distinct $f\in F[X]$ of
degree below $k$ satisfying $H(X,j_4 f)=0$ for the Hasse jet $j_4 f$.
Take $H$ over $K$, regular at the targets, meaning
$H_{Y_4}(X,j_4 f)\ne0$. The four Taylor coefficients $c_k,\ldots,c_{k+3}$
on the regular hypersurface must have independent differentials there.
For instance [saturated contact](saturated-contact.md) gives this if
the selected free contact sum exceeds $\Delta+4$ for a polynomial
representative of discounted degree $\Delta$ and
$p>\max(k+3,\Delta+4)$. The isolated calculation itself needs only
transversality and the indicated large characteristic.

## Presentations with two weight bounds

Write $z=Y_4$, $H=Sz-P_0$ with $S,P_0$ independent of $z$, and put
$$
 \mathcal L=\partial_X+\sum_{i=0}^3(i+1)Y_{i+1}\partial_{Y_i},
 \quad R=\mathcal LS,\quad B=\mathcal LH,\quad C=B_z,\quad
 U=R_z=4S_{Y_3},\quad \mathcal V=S\mathcal L-B\partial_z .
$$
Form everything over $K$ before extending scalars. Use the
[Taylor recurrence](taylor-base-points.md#weighted-vanishing-of-the-taylor-numerators)
$$
 c_{4+j}=N_j/S^j,\qquad N_1=-B/5,\qquad
 (j+5)N_{j+1}=(\mathcal V-jR)N_j .
$$

Use the three [degree caps](reduced-half.md#a-third-grading-for-the-whole-linear-case)
on total jet degree, derivative weight and derivative weight minus
positive-slot degree. The last grading has slot weights $(0,0,1,2,3)$.
A term of weight eight needs at least three positive slots counted
with repetition, since it contains at most one $z$. The third grading
is therefore at most five, also for terms of weight seven or less.

| Polynomial | Caps |
|---|---|
| $H$ | $(16,8,5)$ |
| $S$ | $(15,4,2)$ |
| $R,C$ | $E=(15,5,3)$ |
| $B$ | $(16,9,6)$ |
| $U$ | $(14,1,0)$ |
| $J=BU$ | $2E=(30,10,6)$ |

For the induction keep expressions as sums of nonzero terms
$f S^s R^r C^c B^b U^u$ with polynomial coefficients $f$ in the jet
variables. Track the two lower bounds
$$
 \omega_1=3s+r+c+2b,\qquad
 \omega_2=3s+r+c+2u-\deg_z f .
$$
Use the identities
$$
\begin{aligned}
 \mathcal VS&=SR, & \mathcal VR&=S\mathcal LR-BU,\\
 \mathcal VC&=S\mathcal LC-2BU, & \mathcal VB&=S\mathcal LB-BC,\\
 \mathcal VU&=S\mathcal LU .
\end{aligned}
$$
Indeed $B=zR-\mathcal LP_0$ has coefficient $U$ at $z^2$, so
$C_z=2U$. As $S$ has weight at most four, $U$ involves only $Y_0,Y_1$
besides $X$. Thus $\mathcal LU$ omits $z$. The coefficients of $z$
in $R,C$ and of $z^2$ in $B$ omit $Y_3$, so
$\deg_z(\mathcal LR,\mathcal LC,\mathcal LB)\le(1,1,2)$ componentwise.

On the right take the expressions $\mathcal LR,\mathcal LC,\mathcal LB,
\mathcal LU$ as part of the coefficient. Every replacement raises each
index by at least one. In particular in the second index the two
replacements of $R$ cost at least $3-1$ and $2$, and those of $B$
at least $3-2$ and $1$. On coefficients use
$\mathcal Vf=S\mathcal Lf-B\partial_z f$. The first term raises
$z$-degree by at most one in its coefficient and the second lowers it
by one. This again raises both indices by at least one. So does
multiplication by $R$.

Assign the displayed caps to each occurrence of a generator.
The operator $\mathcal L$ adds at most $(0,1,1)$ and a surviving
last partial saves $(1,4,3)$. Each replacement thus adds at most
$E$ term by term, including $BU$ in the replacements of $R,C$.
The initial indices are $2,0$. Induction by the product rule gives
a single presentation of each $N_j$ with every term satisfying
$$
 \omega_1\ge j+1,\quad\omega_2\ge j-1,\quad
 \text{caps}\le(1,4,3)+jE .
$$

Extract $J^{\min(b,u)}$ from each term and move the unpaired copies
of $B$ or $U$ into the coefficient. The remaining generator weight is
$$
 3s+r+c+2\min(b,u)=\min(\omega_1,\omega_2+\deg_z f)\ge j-1 .
$$
Caps are preserved exactly. Hence the four final numerators
$j=k-4,\ldots,k-1$ have fixed presentations at level $k$ (caps $kE$)
of weight at least $k-5$ in $S,R,C,J$, of weights $3,1,1,2$.
**Only now deform $J$ independently.** The equality $J=BU$ is needed
at the original endpoint only. This also works when the original $U$
vanishes.

## Interpolation on the moving hypersurface

For a cap vector $a$ let $P_a$ denote its nonnegative real exponent
polytope. Use generator names as subscripts for their caps. Normalize
mixed volumes to $5!$ times ordinary volume on a repeated argument.
The verifier gives
$$
 V=\operatorname{MV}(P_H,P_E,P_E,P_E,P_E)=19143/8,\qquad
 M=\operatorname{MV}(P_H,P_S,P_E,P_E,P_{2E})=4001 .
$$
It checks the [exact Minkowski sums](reduced-half.md#the-degree-and-base-point-calculations)
by decomposing every feasible basis vertex into feasible vertices
of the summands with integral coordinates after scaling by 36.
Triangulation and polarization then compute both volumes. In particular
$P_{2E}=2P_E$.

Use the [shifted cover and deformation](graded-volume.md#lifting-and-deforming)
$Y_i=\xi_i+Z_i^{36}$ avoiding the coordinate values of any finite
target set. Each target has $36^5$ transverse lifts. Scale the caps by
36, which accommodates all substitutions since the gradings are
nonnegative. Interpolate $H,S,R,C,J$ to independent generic polynomials
on their full scaled supports, keeping the lifted coefficients in the
presentations fixed. Each support contains the origin and all unit
vectors. By the [torus count](graded-volume.md#counting-simple-common-zeros)
the generic endpoint gives $36^5M=241925170176$ simple base points.
Both these points and the transverse targets at the original endpoint
persist over a generic parameter. The moving $S$ stays nonzero at
the latter, separating the sets.

At level $kl$ up to bounded shifts, the
[hypersurface calculation](reduced-half.md#the-degree-and-base-point-calculations)
gives dimension at most $36^5 V(kl)^4/24+o(l^4)$ on the moving $H$.
Here the directional volume derivative uses the full caps of $H$,
justified by the same vertex test on $P_E+P_H$.
At each base point the four moving parameters $S,R,C,J$ fit their
weights times one level. Monomials of weight below $(k-5)l$ therefore
provide $(k-5)^4l^4/(24\cdot6)+O(l^3)$ conditions per point. At
each lifted target use the four moving numerators $Q_i$ and products
$$
 Q^\alpha S^{(k-5)(l-|\alpha|)},\qquad |\alpha|<l .
$$
They fit the level and vanish to the required base weight. At the
target their initial forms give the ordinary jets of order below $l$
since $S$ is a unit and the $Q_i$ are parameters. Fixed point
separators give [simultaneous interpolation](graded-volume.md#simultaneous-interpolation)
by triangularity. Dividing the comparison by $36^5l^4/24$ and passing
to the limit gives $N\le Vk^4-M(k-5)^4/6$ for the target count $N$.

## Nearby degrees and the degree-seventeen obstruction

For the other weights in the table keep only the first two caps.
For each pair $(d,w)$ start with those caps on $H$, subtract $(1,4)$
for the last partial and add $(0,1)$ for $\mathcal L$. Thus
$E=(d-1,w-3)$ and $J$ still fits $2E$. Put $a=3$ at $w\le9$ and
$a=4$ otherwise. Use weight $a$ on $S$ in the second index.
At $w\le9$ the weight of $S$ is at most five, so $U$ still omits
$Y_3$. At higher weights use the unrestricted increase of one in
$z$-degree under $\mathcal L$. In either case the bounds for
$\mathcal LR,\mathcal LC,\mathcal LB,\mathcal LU$ are respectively
$a-2,a-2,a-1,a-3$. The same induction and pairing give weights
$a,1,1,2$. The resulting bound is $Vk^4-M(k-5)^4/(2a)$.

| $(d,w)$ | $V$ | $M$ | Leading coefficient |
|---|---:|---:|---:|
| $(30,7)$ | $20968/9$ | $11296/3$ | $15320/9$ |
| $(16,8)$ | $19143/8$ | $4001$ | $41425/24$ |
| $(10,9)$ | $4887/2$ | $8631/2$ | $6897/4$ |
| $(7,10)$ | $294709/144$ | $45031/12$ | $454325/288$ |
| $(6,11)$ | $33727/18$ | $31898/9$ | $51505/36$ |
| $(17,8)$ | $20631/8$ | $8619/2$ | $14885/8$ |

Only the last row exceeds $1750k^4$ at the specified $k$. At fixed
ambient volume and weight product six it would require more than
$2655/4$ additional normalized base points even in the leading term.

There is a **restricted degree-seventeen case** below the target.
Suppose $R,C$ omit both $Y_3$ and $z$. This holds, for example, if
$S$ omits $Y_2,Y_3$ and $P_0$ has $Y_3$-degree at most one, by
$C=R-4(P_0)_{Y_3}$ in this case. Then $U=0$ and
$\mathcal LR,\mathcal LC$ omit $z$. Keep $B$ as a symbol of weight zero during the
induction. Use the single index $2s+r+c-\deg_z f$, initially zero.
The coefficient of $z$ in $B$ is $C$, so $\deg_z\mathcal LB\le1$.
Thus both terms replacing $B$ raise the index by at least one.
The replacements of $S,R,C$ do likewise. On coefficients the
$S\mathcal Lf$ term gains two and loses at most one, while
$-B\partial_z f$ gains one from lowering the degree of the coefficient
alone. Finally absorb the powers of $B$ into the coefficient. This
leaves weight at least $j-1$ in $S,R,C$ with weights $2,1,1$.

Adjoin a fourth generic parameter of caps $E$ and weight one, unused
in the numerator presentations. The five generic base equations now
give normalized count $M/2$ and weight product two. The preceding
interpolation applies unchanged, giving ceiling
$124739743063754776930703141224876194225$ from
$Vk^4-M(k-5)^4/4$. This condition on $R,C$ is additional and need
not hold for an arbitrary last-linear factor.

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/sixteen_base.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/sixteen_base.py
