# Polynomial witnesses on a constant cover

Fix an algebraically closed field $\kappa$, an indeterminate $X$, distinct constant labels $z_i$ and polynomials $P_i(X)$ of degree at most $D\ge1$. We work with one geometrically integral plane curve over $\overline{\kappa(X)}$ containing $M$ points $(z_i,P_i(X))$. Write $j$ for its total degree in $(Z,Y)$ and $d$ for its $Y$-degree, with $2\le d\le j$. Assume positive characteristic
$$
                              p>2d(d-1)D.
$$
This suffices for the prime-field application below. No bound on $j$ in terms of $p$ is required.

## 1. What many labels force

Suppose the curve contains more than $T$ of these points, where $T$ is defined below. The equation then descends to $\kappa(X)$. For its primitive polynomial representative $C(X,Z,Y)$ and generic root $y$, write $L=\kappa(X,Z)(y)$ and let $K$ be the relative algebraic closure of $\kappa(Z)$ in $L$. Then
$$
 \boxed{L=K(X),\quad [K:\kappa(Z)]=d,\qquad
 \delta=\max_c\big(\deg_X[Y^c]C+Dc\big)=d(D+q),\quad
 0\le q\le\left\lfloor\frac{D(j-d)}{M-2j+d}\right\rfloor .}        \tag{1}
$$
Here $q$ is an integer measuring excess degree. It does not denote the field size. Suppose also that on $n$ distinct sites $x$ with prescribed affine functions $L_x(Z)$ each row has at least $A>D$ hits $P_i(x)=L_x(z_i)$. Then
$$
                          \boxed{M(A-D)\le jn-dD.}                \tag{2}
$$
The proof of (2) uses no nonjointness. At a fixed relative gap $\gamma=(A-D)/n$ the unconditional bound per component is $O((d^2+1/\gamma)j)$. This separates the cost of the gap from the cost of the value degree in [the curvature estimate](mca-scalar-curvature.md).

Here is the explicit cutoff. Put $r=d-1,\ b=r(2j-d)$. Choose any integer $N_0\ge1$. Set
$$
 c_d=1+(1+1/N_0)
 \left(4r+\frac{d}{2r}\sum_{i=1}^{N_0}\frac1{i+1}\right),\qquad
 T=\max\left(\left\lfloor c_d b\right\rfloor,\
 \begin{cases}
 \max(8j-8,16j-26)&d=2,\\
 13dj-9d^2&d\ge3 .
 \end{cases}\right).
$$
For $d=2$ one can take $c_2=4$ instead.

The idea is to project onto the scalar coordinate. Each polynomial row supplies a rational component in a fibre. On a cover that really varies with $X$, such a component should meet the other components many times. Counting the discriminant of the original plane equation directly can overcount persistent singularities. We normalize the entire cover first. To detect a rational component even on a fibre where the vector bundle changes splitting type, we construct a functional on the whole algebra and use the determinant of its multiplication pairing. This gives a lower bound on the singularity cost that we can sum over fibres. Once the cover is constant in $X$, we count intersections in two directions at once. The cancellation at a hit is what gives (2). These are the changes from the earlier derivative argument. We do not assert priority for the general techniques.

## 2. Descent and height

A polynomial of total degree at most $h$ and value degree at most $e$ cutting the curve properly accounts for at most $dh+(j-d)e$ labels. Indeed its nonzero $Y$-resultant has at most this $Z$-degree by homogeneity in the two sets of coefficients and the index weight of the resultant. Use actual value degree if smaller. The bound for $(h,e)=(j,d)$ is $d(2j-d)\le T$. In that space the evaluation kernel is the one-dimensional span of the curve equation, hence is defined over $\kappa(X)$ by row reduction. Clear content in $X$ to obtain $C$. Gauss's lemma gives irreducibility.

Use
$$
 (h,e)=(9j-5d,4d)\quad(d\ge3),\qquad
 (h,e)=(\max(4,6j-9),4)\quad(d=2).
$$
The proper-cut bounds are the second entries in $T$. All relations in this space are multiples of $C$ from the smaller space $(h-j,e-d)$. Both spaces have first cap at least the second. Write
$$
 N(h,e)=(e+1)(h+1-e/2),\qquad
 W(h,e)=e(e+1)(3h+2-2e)/6
$$
for monomial count and summed value exponent, with primes for the smaller space. By the [complementary minor argument](mca-signed-minor.md),
$\delta N'\le D(W-W')$. In detail, take independent evaluation rows spanning the row space. Their maximal minors are proportional up to signs to the complementary maximal minors of multiplication by $C$. The common multiplier from multiplication to evaluation is polynomial because multiplication stays injective at every finite $X$ by primitivity. From input value exponent $a$ to output exponent $c$ an entry has degree at most $\delta+D(a-c)$. Taking the coefficients at these caps gives multiplication by the nonzero weighted leading form evaluated at $X=1$. It is injective. Some minor attains its summed degree bound, while the complementary evaluation minor costs at most $D$ times its column exponent sum. Cancelling the output weights proves the inequality.

For $d\ge3$ expansion gives
$$
 6(3dN'-2(W-W'))=d(72j+7d^2-33d+14)>0.
$$
For $d=2$ one gets $3N'-(W-W')=2(h-6j+9)\ge0$. In both cases $\delta\le3dD/2$.

## 3. The normalized algebra

Let $B=\mathbf P^1_X\times\mathbf P^1_Z$. Let $\pi:S\to B$ be the normalization in $L$ and $\mathcal A=\pi_*\mathcal O_S$. This is finite locally free of rank $d$. Normalization is finite for varieties over a field, a normal surface is Cohen–Macaulay, and parameters from the regular base are parameters upstairs, giving [flatness](https://stacks.math.columbia.edu/tag/00R3). The extension is separable as $p>d$. Write $\det\mathcal A=\mathcal O(-H,-J)$. The [trace discriminant](https://stacks.math.columbia.edu/tag/0BVH) is an effective divisor $\Delta$ of bidegree $(2H,2J)$.

The binary $Y$-discriminant of $C$ defines a section of bidegree
$$
 \big((2d-2)\delta-d(d-1)D,\ b\big).
$$
At infinity use $Y=X^DY'$ and divide by $X^\delta$, or $Y=ZY'$ and divide by $Z^j$, applying both changes at the corner. Use coefficient degree $2d-2$ and index weight $d(d-1)$. Its divisor dominates $\Delta$. At each base discrete valuation ring remove content and change the binary chart to make the leading coefficient a unit. The residue field is infinite. The monic order then has discriminant valuation equal to that of the normalization plus twice its index length. Removing content could only have decreased the original valuation. In particular $2J\le b$ and $2H\le2d(d-1)D<p$.

Call a label good if the binary discriminant is generically nonzero on its fibre. The binary order is then étale and already normal at that generic point. A row gives a degree-one field factor there. The fibre is reduced, since its algebra on the $X$-line is locally free and generically reduced. Let $\epsilon_z$ be the length of the fibre normalization quotient, including infinity. Remove the components $Z=\mathrm{constant}$ from $\Delta$, leaving bidegree $(2H,B_*)$. This leaves room for at most $b-B_*$ labels that are not good.

### The total defect

Assume $H>0$. We claim
$$
                  \sum_{z\ \mathrm{good}}\epsilon_z\le(4H-2)B_* .   \tag{3}
$$
At a point of a good fibre write $v$ for the discriminant order on the fibre, $s,s'$ for the number of points above it before and after fibre normalization and $\epsilon_{xz}$ for the local quotient length. Trace nullity is $\nu=d-s$ by reduction to Artin factors, since their lengths are nonzero in the field. Tame ramification and change of lattice give $v=d-s'+2\epsilon_{xz}$. Indeed in each completed normalized factor a uniformizer downstairs is a unit times the upstairs uniformizer to an exponent at most $d$. After absorbing the unit the discriminant exponent is that exponent minus one. Taking residues alone shows $\epsilon_{xz}\ge s'-s$, so $\epsilon_{xz}\le v-\nu$.

At a generic branch divisor of multiplicity $m$ the trace nullity is $m$ by the same tame formula with residue degrees. All residue extensions are separable since their degrees are below $p$. Specialization of minors gives $\nu\ge\max m$ over divisors through the point. For each positive integer $a$ take the reduced union of remaining divisors of multiplicity at least $a$, of bidegree $(h_a,b_a)$. The sums of these degrees are $2H,B_*$. Across these levels the sum of root multiplicities at our point is $v$, and subtracting one per distinct root on each level subtracts precisely $\max m$. Thus the lost distinct roots bound the defect.

Each level with $h_a\ge2$ has nonzero resultant of its two binary $X$-partials, of scalar degree $(2h_a-2)b_a$. Indeed its generic binary form is squarefree since the level is reduced, contains no scalar fibre and has degree at most $2H<p$. Euler's identity applies. Every specialized root of multiplicity $m'$ gives a common factor of order at least $m'-1$ in the partials. The Sylvester corank bounds the vanishing order of the determinant below by the total lost roots, by exposing zero columns modulo the local parameter. Linear levels lose no roots. Summing proves (3).

### A vanishing in positive characteristic

We need
$$
                     H^1(B,\mathcal A(-1,-1))=0.                 \tag{4}
$$
Inside rational differentials, derivatives of regular functions on $S$ belong to $\pi^*(\Omega^1_B\otimes\mathcal O_B(\Delta))$. Indeed the local determinant of the trace matrix kills the relative differentials. To see this, in the tensor square of the generic algebra write the diagonal idempotent in trace-dual bases. Multiplying it by the determinant clears denominators by the adjugate formula. The resulting integral tensor annihilates the kernel of multiplication and multiplies to the determinant. Reducing modulo the square of that kernel proves the assertion about differentials, the [Noether different](https://stacks.math.columbia.edu/tag/0BVK) argument. Now apply the exact sequence for relative differentials.

The kernel of differentiation consists of regular $p$th powers by perfection of $\kappa$, the differential criterion in the function field and normality. For absolute Frobenius $\Phi$, the quotient $\Phi_*\mathcal O_S/\mathcal O_S$ therefore injects into $\Phi_*\pi^*(\Omega^1_B\otimes\mathcal O_B(\Delta))$. Twist by $\pi^*\mathcal O(-a,-a)$ with $a\ge1$. The target has no global sections. By projection formula the two $X$-degrees before Frobenius pushforward are $2H-pa-2$ and $2H-pa$, negative on the generic $X$-line and still negative on its finite integral cover. Thus $H^1$ of the twist injects into $H^1$ with $a$ replaced by $pa$. The latter groups eventually vanish by finite pushforward, Serre duality on $B$ for the locally free algebra and [Serre vanishing](https://stacks.math.columbia.edu/tag/01XO). This proves (4).

## 4. Detecting degree-one components in the fibres

Still assume $H>0$. Split $\mathcal A=\mathcal O\oplus E$ using trace divided by $d$. The bundle $E$ has rank $r$. For integers $t\ge1$, $\ell\ge0$ satisfying
$$
                   (H-r(t-1))(\ell+1)>(t-1)J                       \tag{5}
$$
there is a nonzero functional $\lambda:\mathcal A\to\mathcal O(-t,\ell)$. Indeed
$\chi(E^\vee(-1,-1))=\chi(E(-1,-1))\ge0$ by duality and (4). Increasing the second twist to $\ell$ adds $H(\ell+1)$ by restriction to scalar fibres. Decreasing the first to $-t$ then subtracts $(t-1)(J+r(\ell+1))$ by restriction at fixed $X$. These differences use the Euler characteristic on a projective line. The second cohomology vanishes by duality since $E(t-2,-\ell-2)$ has no sections on the generic scalar line, by the negative degree after pullback to its finite integral cover. Hence there is a section of $E^\vee(-t,\ell)$, which we extend by zero on the unit summand.

The determinant of the pairing $(a,b')\mapsto\lambda(ab')$ on the **whole** algebra has bidegree $(2H-dt,2J+d\ell)$ and is nonzero. Over the generic point the algebra is a field, so multiplication by any nonzero element is invertible. The pairing remains perfect over the generic point of all but at most $2J+d\ell$ scalar fibres. On a good row fibre with this property take the idempotent $e$ for the degree-one factor. Then $\lambda_z(e)\ne0$ generically, since otherwise $\lambda_z(ea)=a_{\rm sheet}\lambda_z(e)=0$ for every $a$. The idempotent is regular in the fibre normalization. A local parameter raised to $\epsilon_{xz}$ annihilates the normalization quotient. Consequently $\lambda_z(e)$ is a nonzero meromorphic section of $\mathcal O(-t)$ with poles of total order at most $\epsilon_z$. In particular $\epsilon_z\ge t$.

Take $\theta_i=i/(i+1)$ for $0\le i\le N_0$. For $i\ge1$ choose $t_i=\lceil\theta_iH/r\rceil$, $\ell_i=\lfloor iJ/r\rfloor$. These satisfy (5) since $t_i-1<\theta_i H/r$ and $\ell_i+1>iJ/r$. Let $m_i$ count good rows with $r\epsilon_z/H\ge\theta_i$. We just proved
$$
                     m_i\ge M-b+B_*-2J-diJ/r .
$$
Sum these counts with weights $\theta_i-\theta_{i-1}$. This permits different exceptional fibres for every functional. Each good row contributes at most $r\epsilon_z/H$, so (3) gives
$$
 \theta_{N_0}(M-b+B_*-2J)-\frac{dJ}{r}\sum_{i=1}^{N_0}\frac1{i+1}
 \le\sum_i(\theta_i-\theta_{i-1})m_i\le4r B_*.
$$
Rearrange for $M$ and maximize at $B_*=2J=b$ to obtain $M\le c_d b$. When $d=2$, projection of $e$ to $E=\mathcal O(-H,-J)$ is nonzero on every good row fibre because $e$ is not scalar. The same pole bound gives $\epsilon_z\ge H$ there and $M\le b-B_*+4B_*\le4b$.

Thus $M>T$ forces $H=0$. Over $\kappa(Z)$ on the $X$-line the algebra bundle now has degree zero and no sections after twisting by $-1$. Riemann–Roch gives at least $d$ global sections and evaluation at any rational point is injective. Their evaluation determinant is nonzero there and has degree zero. This trivializes the bundle. Its multiplication has constant entries in $X$, and its global algebra is a finite domain, hence a degree-$d$ field. Adjoining $X$ recovers $L$. A field is relatively algebraically closed in its rational function field, proving $L=K(X)$.

## 5. Intersections in both directions

Let $f:T_0\to\mathbf P^1_Z$ be the normalization in $K$, with $F_\infty=f^*[\infty]$. Express
$$
 y=N(X)/Q(X),\qquad N,Q\in K[X]\ \text{coprime},\qquad
 q=\max(\deg Q,\deg N-D).
$$
The product of the $d$ conjugates of $QY-N$ equals $C$ up to a scalar in $\kappa(Z)^\times$. The $Y$-roots are distinct and both products are primitive over the polynomial ring in $X$ after extension of the coefficient field, by Gauss and Bézout. Weighted degrees add, so $\delta=d(D+q)$.

Let $v_a$ on polynomials denote the minimum valuation of their coefficients at $a\in T_0$. Put
$$
 R_a=-\min(v_a(N),v_a(Q)-(F_\infty)_a),\qquad R=\sum R_a[a].
$$
The coefficients of $N,Q$ are sections of $\mathcal O(R),\mathcal O(R-F_\infty)$ respectively, and $\deg R=j$. Indeed compare coefficient minima in the product at each finite scalar, and after $Y=ZY'$ at infinity. The product contributes $-\sum_{a\mapsto z}R_a$ by Gauss's lemma. In the valuation normalized downstairs a point of ramification index $e_a$ contributes $-R_a/e_a$ in each of $e_a$ conjugates, since residue degrees are one. The minimum on the $C$ side is zero at finite labels by primitivity and $-j$ at infinity by total degree. Summing cancels the scalar of proportionality.

At a finite $z$, reduce in local frames with minimum valuation zero. In the normal closure the product still has minimum zero, so its reduction agrees up to a unit with $C(X,z,Y)$ and is a product of $Q_aY-N_a$ with multiplicities $e_a$. Thus each row gives a point $a_i$ above $z_i$ with $Q_{a_i}\ne0$ and $N_{a_i}=Q_{a_i}P_i$. This includes ramified labels. Distinct labels give distinct points.

Homogenize in $X$ to degrees $D+q,q$. On $\mathbf P^1_X\times T_0$ the divisors of these sections have no common component. They have no common finite generic root by coprimality, one reaches its degree cap, and the choice of $R$ prevents a common scalar fibre. Their intersection length is
$$
                 C_0=qj+(D+q)(j-d).
$$
On each row fibre the homogeneous denominator divides the numerator because $\deg P_i\le D$, including at infinity. Hence $Mq\le C_0$, proving the bound in (1).

Call $x$ rich if $C(x,Z,L_x(Z))=0$ identically, and let $s$ be the number of rich sites. Every other site supplies at most $j$ hits. On a rich fibre $N(x)=L_x Q(x)$ by the conjugate product, and $Q(x)$ is nonzero by coprimality. Thus each rich fibre contributes $j-d$ to the intersection. Moreover $s\le D+2q$ by taking the nonzero cross product of two distinct conjugates of $N/Q$.

Let $E_0$ count misses at rich sites. We claim
$$
                 Mq+s(j-d)\le C_0+E_0.                            \tag{6}
$$
At a crossing of a rich fibre and a row fibre in the base locus use local parameters $u=X-x,v$ at $a_i$, and let $\alpha,\beta$ be the orders of $Q$ on the two fibres. Work in the completed ring $\kappa[[u,v]]$ using matching local frames at the finite label. Because $N$ is a multiple of $Q$ on both axes, $(N,Q)$ is contained in $(u^\alpha,v^\beta,uv)$ with the orders indexed by the corresponding variables. This gives length at least $\alpha+\beta-1$. At a hit we can do better. Subtract
$$
                   (P_i(X)+L_x(Z)-P_i(x))Q
$$
from $N$. The result vanishes on both axes and so is divisible by $uv$. Hence $(N,Q)\subseteq(Q,uv)$, whose colength is $\alpha+\beta$ by additivity of intersection with the two axes. At points off the crossings just use the individual fibre restriction. This proves (6), including for multiple zeros.

Finally $MA\le Ms-E_0+j(n-s)$. With (6) this gives
$$
 M(A-D)\le j(n-D)+(M-2j+d)(s-D-q).
$$
If $s\le D+q$ this already gives $j(n-D)$. Otherwise use $s\le D+2q$ and $(M-2j+d)q\le D(j-d)$ to obtain (2). [Lean checks the arithmetic implications](../../../ArkLib/Research/ProximityGap/Frontier/McaConstantCover.lean) from the intersection and hit inequalities. Descent and the geometry are written proofs.

## 6. Rank required of any counterexample

A nonlinear graph of value degree one and total degree $j>1$ costs at most $\max(2j-1,jn/(A-D))$. To check this, suppose $M>2j-1$. The same resultant argument descends the graph. Count its $s$ identity sites and $E_0$ misses on those sites. Every other site costs at most $j$ hits. At an identity site at most $j-1$ rows miss. The [smaller graph minor](mca-signed-hits.md) with unit weights gives
$$
 M(j-1)(s-D)\le(2j-1)E_0,\qquad E_0\le(j-1)s .
$$
Indeed any $2j-1$ graph rows give an invertible evaluation on the monomials through total degree $j-1$ and value degree one, by coprimality and the cross product in $Z$. At each identity site its order is at least $j-1$ less the number of selected misses. Average over these subsets and use the degree cap $(j-1)D$. For $s>D$ the inequalities give $(M-2j+1)(s-D)\le(2j-1)D$. Substituting the lower bound on $E_0$ in $M(A-D)\le j(n-D)+(M-j)(s-D)-E_0$ gives $M(A-D)\le jn$. For $s\le D$ this follows directly.

Let an equation of total degree at most $J_0$ and value degree at most $m\ge3$ cover chosen nonjoint witnesses. Assume $p>2m(m-1)D$. For a common choice of $N_0$ set
$$
       K_m=\max\left(13m,\ 2(m-1)c_m,\ \frac n{A-D}\right).
$$
Each nonlinear component of degree $j$ costs at most $jK_m$. Indeed $2(d-1)c_d$ increases with $d$, as seen by multiplying through in its defining formula. Vertical lines cost at most one. At most $m$ nonvertical lines occur. Interpolating any two rows on such a line gives an affine family of degree-at-most-$D$ polynomials. If its received line agrees identically at $a$ sites, every row needs at least $\max(1,A-a)$ further sites by nonjointness. Those sets are disjoint, giving at most $n-A+1$ rows on the line. Hence
$$
                         M\le m(n-A+1)+J_0K_m.                     \tag{7}
$$
This applies to arbitrary positive widths after [scalar projection](mca-plane-population.md#6-consequences-for-over-budget-ranks).

At the BLS scalar prime let $B=\lfloor p/2^{128}\rfloor$ and take $n=2^{30}$. A failure with $B+1$ distinct labels forces the columns $z_i^aP_i(X)^c$ for $a+c\le J_0,\ c\le m$ to be independent over the function field whenever the right side of (7) is at most $B$. Here are guaranteed $J_0$ rounded down to two significant digits, with $N_0=512$.

| Rate | Agreements | $m=3$ | $m=100$ | $m=10^6$ |
|---|---:|---:|---:|---:|
| 1/2 | 553650580 | $24\cdot10^{35}$ | $19\cdot10^{32}$ | $19\cdot10^{24}$ |
| 1/4 | 281018368 | $18\cdot10^{35}$ | $19\cdot10^{32}$ | $19\cdot10^{24}$ |
| 1/8 | 146800640 | $18\cdot10^{35}$ | $19\cdot10^{32}$ | $19\cdot10^{24}$ |
| 1/16 | 73400320 | $90\cdot10^{34}$ | $19\cdot10^{32}$ | $19\cdot10^{24}$ |

A low-degree relation for an arbitrary over-budget family at these agreements remains to be proved. The table alone gives no new first-failure threshold.

## 7. Why the excess cannot be dropped

Here is a family at quarter rate attaining the integer bound in (1) with unbounded $q$. Take powers of two $m\ge32$ and $1\le q<m$, set $k=mq,\ D=k-1,\ n=4k$ and work over $\kappa$ with $p>4D$. On $\mu_n$ the map $X\mapsto X^q$ has image $\mu_{4m}$. Choose the first $m$ positive powers of a primitive $4m$-th root. They avoid opposite pairs and $\pm1$. Let $S$ be the full inverse image of those values together with $q-1$ additional sites. Its product $G=\prod_{x\in S}(X-x)$ has degree $D+q$. For a nonzero scalar $c$ use
$$
 Z=t^2,\qquad y=1+cG\frac{1+t^3}{X^q-t},\qquad
 C=(X^q(Y-1)-cG)^2-Z((Y-1)+cGZ)^2.
$$
The two conjugates under $t\mapsto-t$ differ, and the coefficients of the square and constant terms in $Y-1$ are coprime over $\overline{\kappa(X)}[Z]$. Thus $C$ is geometrically integral of $d=2,j=3$ and primitive in $X$. Its generic denominator does not cancel, and $\delta=2(D+q)$.

Each selected $t$ gives a polynomial of degree $D$ by division by the block product. Add the three roots of $t^3=-1$, each giving polynomial $1$. The $m+3$ scalar labels are distinct since the three extra squares are the cube roots of unity. Now $M=m+3>22=T$ for the improved quadratic cutoff, and
$$
 \left\lfloor D/(M-4)\right\rfloor=q
$$
since $q-1<m-1$. When $q=1$ the unfloored bound is attained too.

Prescribe the received line $1$ on $S$. Each original row hits exactly $D$ of these sites and the extra rows hit $D+q$. Allocate disjoint fresh sites outside $S$, $2q$ per original row and $q$ per extra row. This fits since $D+q+2mq+3q\le n$. Choose a line through the prescribed value of each designated row with slope zero at its first fresh site for each original row and slope one at all other fresh sites. Fill unused sites arbitrarily. Each designated support has $D+2q$ hits. On it the slope vanishes at more than $D$ sites and is nonzero somewhere, proving nonjointness. This example has gap $(A-D)/n=1/(2m)$.

Run [the exact checks](../../../scripts/probes/probe_mca_constant_cover.py) with Python 3.10 or later and assertions on. They check the clipped monomial sums, twists, multiplication pairings including exceptional determinants, intersection arithmetic, the rank table and five finite instances with $q=1,2,4,8$. They also check coprimality of the distinct row polynomials in those instances. No test of particular fibres substitutes for the normalized-cover argument.

## 8. Lifting whole scalar fibres gives a sharp bound

For an already descended constant cover only $M>2j-d$ is needed in §5. In that range there is the stronger estimate
$$
                 \boxed{M(A-D)\le jn-\frac{dDM}{M-j+d}.}           \tag{8}
$$
Set $h=j-d$, $m=M-2j+d>0$, $u=s-D-q$ and $E=M(A-D)-j(n-D)$. We want $(m+j)E\le(m+h)Dh$. We may assume $E>0$, hence $0<u\le q$ by §5.

Write $r_i$ for the misses on rich sites of row $i$. Call a row exceptional if $r_i<u$. It has more than $D+q$ rich hits. At all those $x$, the coefficients evaluated in $X$ of $N-P_iQ$ satisfy
$$
             N(x)-P_i(x)Q(x)=(L_x(Z)-P_i(x))Q(x).
$$
This vanishes modulo the entire fibre $f^*[z_i]$ since $L_x(z_i)=P_i(x)$. Interpolation in $X$ through $D+q+1$ points works over the quotient by this fibre, including ramification. Thus **every coefficient** of $N-P_iQ$ vanishes there. At a point of the fibre of ramification index $a$, this is divisibility by $v^a$ for its local parameter $v$. In particular the reduced denominator there cannot vanish identically since the pair was normalized.

This row now contributes $dq$ to the intersection before counting rich sites. At a crossing in the base locus put $w=X-x$ and let $\alpha,\beta$ denote the orders of $Q$ modulo $v,w$ respectively. At a hit the corrected numerator in §5 is divisible by $w v^a$, giving at least $a\alpha+\beta$. At a miss write $N-P_iQ=v^a R'$. Modulo $w$ the factor $L_x(Z)-P_i(x)$ is a unit at the point, so $R'$ has order $\beta-a$ there. The intersection of $Q$ and $R'$ has length at least $\beta-a$ by restriction to $w=0$. Adding the intersection with $v^a$ gives at least $a\alpha+\beta-a$. Thus counting a whole scalar fibre loses at most $d$ per miss.

Let $b_0$ be the number of exceptional rows and $e_0=\sum_i(u-r_i)_+$. The new row and simultaneous bounds are
$$
 (m+(d-1)b_0)q\le Dh,\qquad
 (M+(d-1)b_0)q+sh\le C_0+E_0+(d-1)(b_0u-e_0).
$$
Combine the latter with the hit inequality in §5. Also $E_0\ge Mu-e_0$. These two estimates give
$$
 E\le mu-(d-1)(e_0+b_0(q-u)),\qquad
 E\le(m+h)q-ju+e_0.
$$
In particular $E+e_0\le mu$. Multiply this by $j$ and the second estimate by $m$. Since $e_0\le b_0 q$ and $(m+b_0)q\le Dh$, their sum gives
$$
 (m+j)E\le m(m+h)q+m e_0\le(m+h)Dh.
$$
This proves (8). The [Lean lemma `lifted`](../../../ArkLib/Research/ProximityGap/Frontier/McaConstantCover.lean) checks this last implication.

### Attainment with $j>d$

Take $d\ge2$, $q\ge2$, $M=dq+1$, $j=d+1$, $D=(M-d-2)q>0$. Use a field containing $\mu_{qM}$ in the stated characteristic range. Set
$$
 S=\mu_{qM}\setminus\mu_M,\qquad n=M(q-1)=D+2q-1,\qquad
 G=\frac{X^{qM}-1}{X^M-1},\qquad H=(X-Z)(G-1)/X^q .
$$
The last expression is polynomial since $G-1$ is divisible by $X^M$. Use received lines $H(x,Z)$ on $S$. Over the constant extension $Z=t^{-d}$ take
$$
 y=H-\frac{G(X)(X-Z)}{X^q-t}.
$$
The generic denominator does not cancel, and the numerator $-(X-Z)-tH$ has degree $D+q$. With $W=Y-H$ the plane equation is
$$
             C=Z(X^qW+G(X-Z))^d-W^d=0 .
$$
It has total degree $d+1$ and value degree $d$, since $X^qW+G(X-Z)=X^qY+X-Z$. Over $\overline{\kappa(X)}(Z)$ the root recovers $t$, whose degree is $d$. There is no scalar content, since a scalar root of the leading coefficient $ZX^{qd}-1$ cannot make $G(X)(X-Z)$ vanish. Thus the equation is geometrically integral.

Take labels $z\in\mu_M$ and specialize $t=z^q$, which gives $t^{-d}=z$. In the block $X^q=z^q$ the point $z$ is the only member of $\mu_M$ since $\gcd(q,M)=1$. Hence $X^q-z^q$ divides $G(X)(X-z)$ and each row is polynomial of degree at most $D$. The quotient is nonzero at the other $q-1$ points of the block by simplicity. These are exactly its misses, so every row hits $A=D+q$ sites. The slope of $H$ has degree $n-q=A-1>D$. It cannot agree with any polynomial of degree at most $D$ on those $A$ sites. All labels are therefore bad.

Direct substitution gives equality in (8). For fixed $d$, $M$ can exceed $T$ by taking $q$ sufficiently large. The grid is an injective grid with a subgroup removed, and the rate is $(M-2)/M$. This is a sharpness result outside the four prize rates. The same verifier as in §7 checks six instances by polynomial division and simple-root cancellation, including $d=3$, $q=40$, $p=62921$.
