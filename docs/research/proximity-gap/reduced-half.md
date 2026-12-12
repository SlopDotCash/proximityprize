# Half rate without the second linear deletion

For $n=2^{30}$ and $k=2^{29}$, on every injective grid over a prime
field $p\ge P_{\rm BLS}$ and at every positive interleaving width,
at most $\lfloor p/2^{128}\rfloor$ words have **723,288,418 agreements**
or more with any fixed centre. Thus **350,453,406 errors** are safe
and the first failure is at least **350,453,407**. This improves
[the previous profile](stronger-half.md) by 2,643 errors.
This is a computer-assisted written proof. The exact crossing remains open.

Use the packed scalar argument and notation of [half cuts](half-cuts.md).
Put $A=723288418$, $D=k-1$ and $\gamma=A-D+4=186417511$.
We change the treatment of two cases from [the previous profile](stronger-half.md).
The linear case at degree sixteen and weight eight can always be retained.
The quadratic comparison uses a larger auxiliary and shorter excess intervals.

## A third grading for the whole linear case

Write $t$ for total jet degree, $x$ for positive-slot degree and $b$
for derivative weight of a monomial. In the case $(d,w,q)=(16,8,1)$
use the additive grading $u=b-x$, of slot weights $(0,0,1,2,3)$.
Every monomial satisfies $u\le5$. Weight eight needs at least three
positive slots counted with multiplicity since at most one can have
weight four. Weight seven needs at least two and weight six at least
one. This works for the entire range $3t+2x\le64$.

Apply [the numerator construction](graded-bases.md#taylor-numerator-presentations)
with $S=H_{Y_4}$, $R=\mathcal LS$, $B=\mathcal LH$, $C=B_{Y_4}$.
The caps on $(t,b,u)$ and local weights are

| Generator | Caps | Local weight |
|---|---|---:|
| $H$ | $(16,8,5)$ | |
| $S$ | $(15,4,2)$ | 3 |
| $R,C$ | $(15,5,3)$ | 1 |
| $B$ | $(16,9,6)$ | 2 |

Use $E=(15,5,3)$ as one level. The raising operator adds at most
$(0,1,1)$, and a last partial saves $(1,4,3)$. Thus
$\mathcal V=S\mathcal L-B\partial_{Y_4}$ adds at most one level.
Use $\mathcal VS=SR$, $\mathcal VB=S\mathcal LB-BC$ and the defining
expression for $\mathcal V$ on $R,C$ and other coefficients.
Each replacement adds at least one local weight and stays within the
claimed increment, also when the original generator uses its full caps.
Starting at $N_1=-B/5$, the recurrence
$(5+j)N_{j+1}=(\mathcal V-jR)N_j$ gives presentations of weight at least
$j+1$ in caps $(1,4,3)+jE$. The four final numerators for
$j=k-4,\ldots,k-1$ fit level $k$ with local weight at least $k-3$.
Fix these presentations before deformation.

### The degree and base-point calculations

For a cap triple $a$ let $P_a$ be its exponent polytope in the
nonnegative orthant, using the generator name as shorthand for its caps.
Use mixed volume normalized to $5!$ times Euclidean volume on a repeated
argument. The two numbers we need are
$$
 V=\operatorname{MV}(P_H,P_E,P_E,P_E,P_E)=19143/8,\qquad
 M=\operatorname{MV}(P_H,P_S,P_R,P_B,P_C)=3315.
$$

Use the shifted cover $Y_i=\xi_i+Z_i^{36}$ and
[the lifting and deformation argument](graded-volume.md#lifting-and-deforming).
All gradings are nonnegative, so the covered polynomials fit the caps
scaled by 36. Use the full scaled supports for the five independent
generic generators at the other endpoint. Each contains the origin
and all five unit vectors. Hence the values and derivatives are freely
prescribable in every sponsor characteristic, and
[the torus calculation](graded-volume.md#counting-simple-common-zeros)
gives $36^5 M$ simple base points. The regular targets lift separately
by their independent Taylor tails. Their moving $S$ is nonzero,
separating them from those base points.

For both mixed volumes the verifier enumerates all nonempty subsets of
the five summands, with repetitions labelled separately. For each sum
it adds the right sides of the eight common inequalities. The five
coordinate inequalities and three cap inequalities give an outer
polytope. For each independent five-row basis yielding a feasible
vertex, the same basis on each summand gives an integral feasible
vertex in scaled coordinates. These sum to the original vertex.
This proves exact Minkowski addition, including the singleton
integrality checks. The [determinant calculation](graded-volume.md#exact-polytope-check)
triangulates the outer polytopes and takes alternating sums of volumes
after dividing by $36^5$.

For clarity, the hypersurface subtraction producing $V$ uses the
direction of the full cap triple $a_H=(16,8,5)$. Multiplication by
the moving equation bounds the dimension at level $l$ by the lattice
count at $36lE$ minus that at $36lE-36a_H$. Each cap normal is primitive.
Removing a fixed number of successive lattice layers at one facet gives,
per layer, $(36l)^4$ times its four-volume in the facet lattice, up to
$o(l^4)$ by Riemann sums in that lattice. Intersections of two such
strips cost $O(l^3)$ since their normals are independent. Thus the
coefficient of $36^5 l^4$ is the directional derivative of volume
in direction $a_H$, also obtained by adding the strips. Bounded common
shifts of both counts give the same coefficient.

Indeed $P_{E+s a_H}=P_E+sP_H$ for $s\ge0$. The vertex test gives
equality for $s=1$. For any linear objective, an optimal dual vector
for the sum must attain both individual optima since its two costs
add to their sum. It therefore certifies equality for every $s$.
The volume derivative is consequently $V/4!$. Each generator fits
its local weight times $E$, so [simultaneous interpolation](graded-volume.md#simultaneous-interpolation)
on the moving hypersurface gives the isolated charge
$$
 I=Vk^4-\frac{M}{6}(k-3)^4,\qquad
 \lceil I\rceil=152892374322359333308114657281631539504.
$$
As in [saturated contact](saturated-contact.md), this applies after
the final Light cut on the solutions with $s_I\le\Delta+4$.

## Interpolation and the quadratic comparison

Use the supports and deletion order of [the previous profile](stronger-half.md),
omitting Linear 2 entirely and replacing Quadratic by
$$
 (m,W,v,c,C)=(6400000,4596480,8622269,595200,30188800).
$$
The primary cutoff is $1679296653716$ with margin
$298395989697184995144$. Keep the linear degree row
$(28,26,23,20,16,10,3)$ in weights four through ten, including the
two extra tests at $(10,9)$ that give $2t+b\le27$.
The degree-ten argument still works since
$7A+400000000\le10D-9+\gamma-3000000$.
The minimum Light, Middle and Linear margins are respectively
$7440629621384611304$, $86213389549150213110283140854$ and
$32435908158084839081860924564$.

For $(w,q)=(8,2)$ use $M_0=\deg_{Y_0}[Y_4^2]G$ and
$e=\Delta+8-12D$. For $M_0\le9$ use the Middle frequency comparison.
For $M_0\ge10$ and $e\ge1030000000$ use the first row below.
For $M_0\ge11$ and $e\ge941100000$ one can use the second row,
since $d\ge M_0+2$ and $\mu\ge3M_0+10$. Here $e_0$ is measured
from $d_0D-8$ and $\mu_0$ is a lower bound on $\mu$.

| $d_0$ | $\mu_0$ | $e_0$ | $N/M'$ | Margin |
|---:|---:|---:|---:|---:|
| 12 | 40 | 1030000000 | 9/4 | 20661026182718279216920779911701323866992 |
| 13 | 43 | 404229089 | 11/10 | 26739722872957098756539151197816106667 |

Use the signed source surplus $mAZ-DP+U-nR$ from the triangular
count, dropping any positive clipping correction. A charged jet
in quotient step $i\ge1$ requires
$Dt+i(d_0D+e_0+\gamma)\le mA+W+\gamma-1$ by the ordinary
positive width bound. Since $ND\le M'(e_0+\gamma)$, count all
nonnegative jet exponents and integer $i\ge1$ satisfying
$$
\begin{gathered}
 t+d_0i\le v,\quad b+8i\le W,\quad r+2i\le c,\quad
 3t+2x+\mu_0i\le C,\\
 M't+(M'd_0+N)i\le\lfloor M'(mA+W+\gamma-1)/D\rfloor,
\end{gathered}
$$
where $r$ is the last exponent. The six-dimensional counts are
$428146965821751414177565741513930578$ and
$428257654385015437813833282071107653$. Subtracting $\gamma$
times these counts gives the margins above.

The rest have $M_0=10,11$ and $e<2D$, hence $12\le d\le13$ and
$40\le\mu\le55$. Use [the same fixed sets and signed early steps](stronger-half.md#raising-orders-also-outside-the-chosen-set).
Starting at zero, the band upper endpoints in millions and their
respective early lengths are
$$
 (650,160),(850,100),(915,80),(925,80),(933,70),
 (938,70),(940,70),(941.1,70),(1030,70).
$$
Use $J=3$ through fixed-set size $\min(e_{\rm upper},800000000)$,
and $J=2$ from $800000000$ through $n$ whenever applicable.
Use $J=4$ through the penultimate band from size $3A-4D+8$ to
$e_{\rm upper}-D$, with the smaller sizes covered by Middle since
$2(3A-4D+8)\le\eta_F$. All 25 comparisons pass at both size
endpoints. The smallest margin is $5146090152904175151109842391$
on the penultimate band at $J=4$.

## Coupling to the initial weight

Use $V_j$ and the threefold charge $C_3$ of [half cuts](half-cuts.md#charges),
$B=kn/A$, $K_2=1+2B+4B^2$. Write $J_T(s,t)$ for the deletion charge
on aggregate caps $(s,t)$ with auxiliary $T$, including $4(k+80)^3$.
Use the ordinary charges of [the previous profile](stronger-half.md#accounting-by-terminal-weight)
for all isolated pairs other than $(16,8)$.

If $(16,8)$ survives, let $r$ be the weight of the initial squarefree
product, so $8\le r\le51$. Before counting outside this product,
divide the primary family by the actual minimum common powers of
all its exceptional factors as in [conditional counting](conditional-eighth.md#weight-left-for-words-outside-the-exceptional-product).
The divisor is a unit there, preserving multiplicities and linear
independence over the rational function field. The product contains
the retained factor, so the quotient family has simultaneous caps
$$
 X=3100-33\cdot16=2572,\qquad Y=\max(132,1714-33r).
$$
The floor $132=4\cdot33$ preserves the cylinder hypotheses.
No new interpolation is needed. Only Light can have deleted any
prior factor since Middle would leave weight at most seven, a
quadratic deletion at most four, and Linear would empty the product.
The earlier Light factors together have caps at most $(77,r-8)$.
Pay separately for the final Light cut. The total bound is
$$
 I+V_4(X,Y)K_2+C_3(155,\lfloor2Y/33\rfloor)+C_3(93,51)+52n^2
 +J_{\rm Light}(16,8)+\mathbf1_{r>8}J_{\rm Light}(77,r-8).
$$
The 44 residual pairs pass 79,080 cofactor checks. The maximum is at $r=8$.

Elsewhere retain the common outside, initial singular, exception and
Light charges with the original 4,424 cofactor checks. At weight at
least eight no other deletion is possible. At lower weights include
Middle on $(93,11)$ and Linear on $(39,11)$. Only at weight at most
four, including the empty product, add Quadratic on $(93,8)$.
Indeed the Adaptive and Quadratic steps both start at weight eight
and delete at least four, and Quadratic dominates both supports in
the two auxiliary degrees. This separation matters for the larger
support. The exception reserve $52n^2$ is unchanged because each
deletion uses at most one exceptional set and consumes at least
four units of weight.

| Branch | Population ceiling |
|---|---:|
| Empty or weight through four | 35027745330616074676804591517586131472 |
| Weight five through seven | 126796916221852974332941930118589086640 |
| Other retained weight at least eight | 153825157993326081372508970800609094913 |
| Retained $(16,8)$ | 153899247373460751499221292953795229016 |

The largest starting cap, including twice the primary caps, is
$8622269<k-2600$. The verifier checks $6A\ge n$, $10(A-k)\ge n$,
$n^2-11\ge n(A-D)$ and $150+300kn/A<n^2$. The characteristic exceeds
$k+1300$ and all selected cycle charges with their cut multipliers
as required by [differential cuts](differential-cuts.md#the-count).
The largest ceiling leaves $195940248497904929600861573106295469$
below the minimum budget. Run the [verifier](../../../scripts/probes/fourth_order_lists/reduced_half.py)
with assertions enabled.

~~~sh
python3 -B scripts/probes/fourth_order_lists/reduced_half.py
~~~
