# A third derivative in MCA interpolation

Let $n=2^{30}$, let $k$ be the dimension at the indicated rate and
let $p$ be any prime at least the BLS12-381 scalar prime. On every
injective length-$n$ grid over $\mathbb F_p$, at every positive
interleaving width, we obtain the following lower bounds on the MCA
first failure at tolerance $2^{-128}$. The improvements are relative
to [second-order interpolation modulo the remaining factors](mca-quotient.md).

| Rate | Agreements $A$ sufficient for safety | First failure at least | Improvement |
|---|---:|---:|---:|
| 1/8 | 325,200,000 | 748,541,825 | 1,136,848 |
| 1/16 | 217,000,000 | 856,741,825 | 2,208,651 |

The exact first failures remain open.

The [rank and degree verifier](../../../scripts/probes/probe_mca_third_quotient.py)
uses exact integers and fractions. Lean checks the
[third-order polynomial tangent argument](../../../ArkLib/Research/ProximityGap/Frontier/McaThirdTangent.lean),
[quotient linear algebra](../../../ArkLib/Research/ProximityGap/Frontier/McaQuotient.lean),
[height reduction and numerical budget](../../../ArkLib/Research/ProximityGap/Frontier/McaThirdBudget.lean).
The interpolation and local-rank proofs, algebraic geometry, degree-pair
enumeration and application to MCA are written arguments or computations
outside Lean.

## Why the extra variable can pay for itself

Allowing an extra derivative makes interpolation easier. But every new
initial condition in the differential equation usually costs another
factor of about $k$ in the count. At this length, one such factor is
more than 67 million. We need almost all solutions to lie on a second
equation, and the remaining first equation must have very small degree.

Three observations make this possible here.

1. When the third derivative carries exponent $j$, we can reuse a
   second-order kernel on the remaining monomials. Different $j$ give
   independent subspaces in the input. Their images may overlap.
2. The second equation need only cut one factor at a time. On the
   regular part, three independent fixed-challenge constraints allow
   three cuts on each removed locus, with a separate argument for an
   affine family on the last curve. This saves the repeated loss from
   averaging over agreement sites.
3. For the product that survives, track the scalar, initial value and
   derivative index separately. A power substitution converts the last
   weight into ordinary degree, giving a count with a small coefficient
   at low derivative index. The competing quotient cost can then be
   checked at one scalar height per degree pair.

These steps combine [the two-profile argument](mca-quotient.md),
[the fixed-scalar proof](mca-fixed-scalar-tangents.md) and
[component descent](mca-component-descent.md). The extra derivative
here already appears in the interpolation. A fourth derivative will
be added to the graph. The argument for the small surviving product
uses multihomogeneous Bézout and an elementary finite cover. Our
specific use of these tools differs from the preceding calculations
in the repository. We make no broader priority claim.

## 1. The interpolation and its rank

Set $D=k-1$, $\gamma=A-D$, $\theta=kn/A$, $K=\mathbb F_p(X)$.
It suffices to treat scalar rows by
[interleaving stability](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean).
For each distinct bad label $z$, fix one witnessing polynomial $P$ of
degree at most $D$. Use any $A$ of its agreements for contact estimates
and keep the full witness set for excluding joint explanations. Write
$L_x(Z)=u_0(x)+Zu_1(x)$.

The profile $(m,w,v,h)$ consists of
$X^a Z^c\prod_{j=0}^3 U_j^{b_j}$ with
$$
 t=\sum b_j,\quad I=\sum j b_j,\qquad
 a+Dt<mA,\qquad I\le w,\quad t\le v,\quad c+t\le h .
$$
The jets denote ordinary derivatives. Write $\Delta$ for degree in the
first weight $a+Dt$. At $x$ use the substitution
$$
\begin{aligned}
 X&=x+T,& U_0&=L_x(Z)+TV-T^2B+T^3C-T^4E,\\
 U_1&=V,& U_2&=2B,\qquad U_3=6C .
\end{aligned}
$$
It is injective after allowing $T^{-1}$. Its $T$-order $\nu_x$ is
therefore additive on products of nonzero polynomials. At an agreement
this substitution can realize the actual jet by Taylor expansion
backwards from $x+T$, with $E$ a polynomial. Translate $U_0$ by $L_x$
and $X$ by $x$ before counting. The caps are preserved.

Let $C_r(t,j)$ count degree-$t$ monomials in $r+1$ variables with
index strictly below $j$ for weights $0,\ldots,r$. It is zero for
$j\le0$. For local images with arbitrary $X$-degree, split the
translated monomials by $c,t$ and $y=I-a$. A term of output weight
$J$ for $(V,B,C,E)$ of weights $(0,1,2,3)$ has $T$ power $t-y+J$.
Absorb the nonzero constants $2,6$ by scaling columns. In each block
the map now substitutes
$$
           (u,v_1,w_2,z_3)=(V-B+C-E,V,B,C)
$$
and keeps the terms of output weight below $b=m+y-t$. Only
$t-m+1\le y\le w$ matters. Upper bounds for the rank are
$$
 \text{columns}=C_3(t,w+1)-C_3(t,y),\qquad
 \text{rows}=C_3(t,b)-C_3(t,y-t).
$$
The lower row cutoff is needed because the original powers of $T$ are
nonnegative. These counts need not give the exact rank.

### A kernel inside each slice

Fix $b_3=j$. The remaining degree is $t'=t-j$, with input index in
$[y-3j,w-3j]$. The removed factor $z_3^j$ contributes output weight
$2j$. If $2j\ge b$ the whole slice vanishes. For the other slices
use the second-order substitution
$$
                  (u,v_1,w_2)=(V-B+E_2,V,B)
$$
with output weights $(0,1,2)$. Substituting $E_2=C-E$ cannot decrease
output weight. Every second-order kernel for threshold $b-2j$ thus
gives a third-order kernel after multiplying by $z_3^j$. Distinct
slices use disjoint input columns, so the nullities add.

Here is the exact choice of lower bound used in the
[C++ verifier](../../../scripts/probes/probe_mca_third_rank.cpp).
Put $W=w-3j$, $a'=\max(0,y-3j)$, $b'=b-2j$ and
$n'=\min(t',W)$. The decrease from $t'$ takes out powers of $u$,
of input index zero. Return zero if either $a'$ or $b'$ exceeds
$\min(W,2n')$. Otherwise use powers
$$
 l=\max(0,2a'+b'-2W,\lceil(2a'+b'-2n')/3\rceil),\qquad
 e=\max(0,a'+2b'-2W)
$$
of $w_2$ and $u(v_1+w_2)-v_1^2$, respectively. The first has input
index two and output weight one. The second has input indices one and
two and minimum output weight two, since its image is
$-B^2+E_2(V+B)$. Subtracting the degrees and index costs gives
$$
          W'=W-2(l+e),\qquad t''=\min(n'-l-2e,W').
$$
An invalid negative degree gives zero. With any extra degree again
paid by $u$, multiplication embeds a space of dimension at least
$$
 \max\big(0,C_2(t'',W'+1)-C_2(t'',a'-2l-e)-C_2(t'',b'-l-2e)\big).
$$
Indeed there are at most $C_2(t'',b'-l-2e)$ low output coefficients
to kill in the remaining ternary form. This proof works for any
valid factor choices, whether or not the factors are forced.
The helper skips $j>w-b$ among the nontrivial slices, where $b'>W$,
and sums the complete tail starting at $j=\lceil b/2\rceil$ at once
by factoring out that power of $z_3$.

Subtract the summed lower bound from the column count, then take the
minimum with the row count. Let $R_t$ be the sum of these bounds over
$y$. The three input moments and the surplus are
$$
 (C_*,J_*,R_*)=\sum_{t=0}^v(h+1-t)
       \big(C_3(t,w+1),tC_3(t,w+1),R_t\big),\qquad
 \Sigma=mAC_*-DJ_*-nR_* .
$$
Here $Dv<mA$. As in [the second-order count](mca-quotient.md#1-spaces-and-the-first-equation),
$\Sigma>0$ supplies a nonzero interpolant of contact at least $m$
at every site. Both profiles at each rate have positive surplus.

## 2. Strict factors and fixed-scalar variations

Factor the primary interpolant in $\mathbb F_p[X,Z,U_0,\ldots,U_3]$.
Each witness with chosen $A$-set $I_P$ can be assigned an irreducible
factor $f$ with
$$
                   \Delta(f)<\sum_{x\in I_P}\nu_x(f).
\tag{1}
$$
Otherwise additivity, with multiplicity, contradicts the strict cutoff.
Specializing to the witness gives zero identically. A factor of $X$
alone cannot satisfy (1). After allowing for pure scalar factors,
group the distinct jet-dependent factors by their highest active
order into squarefree products $G_0,G_1,G_2,G_3$. Primitivity preserves
irreducibility over $K$.

Consider a witness assigned to $G_3$ where its highest partial does not
vanish. Exactly one factor vanishes and it is regular there. Its
linearization at fixed scalar has the form
$$
           \mathcal L(Q)=aQ+bQ'+jQ''+S Q''',\qquad S\ne0,
$$
with coefficients the evaluated partial derivatives of $f$.
Fix $x\in I_P$, put $t=X-x$, $m_x=\nu_x(f)$. Replacing $P$ by
$P+\epsilon tU$ preserves agreement at $x$. The coefficient of
$\epsilon$ gives $t^{m_x}\mid\mathcal L(tU)$ for every polynomial $U$.
The triple commutator gives
$$
 \mathcal L(t^3Q)-3t\mathcal L(t^2Q)+3t^2\mathcal L(tQ)-t^3\mathcal L(Q)=6SQ.
$$
If $\mathcal L(Q)=0$, the full contact power divides $SQ$ at every
site. A nonzero $Q$ of degree at most $D$ is impossible since
$\deg S\le\Delta(f)-D$ and (1) holds. Taking $Q=t$ in the identity
gives order at least $m_x-1$ for $S$. Call a site simple if its order
is exactly $m_x-1$. There are at least $k$ simple sites by summing
orders and using (1). Taking $Q=1$ gives $6S+t^3a\equiv0$ modulo
$t^{m_x}$. Thus at simple sites $m_x\ge4$ and $a$ has order $m_x-4$.
These implications are [proved in Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaThirdTangent.lean).

### Rank three and the last curve

Let $G$ be any subproduct of $G_3$ still containing the assigned factor.
Put $R=P^{(4)}$ and
$$
 \mathcal D=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1}
                +U_3\partial_{U_2}+R\partial_{U_3}.
$$
On $G=\mathcal D G=0$ with $S_G=G_{U_3}\ne0$ the regular graph is
smooth of dimension four over $K$. Its étale local coordinates are
$Z,U_0,U_1,U_2$ by the triangular Jacobian. Write $Y_i$ for successive
derivatives on the graph. The derivation is
$\mathcal D-(\mathcal D^2 G/S_G)\partial_R$. In particular $Y_4=R$.
At the witness the ratios of the lower partials of $G$ to $S_G$
equal those for $f$. Let $r_i$ be the row of three partial derivatives
of $Y_i$ in the initial values at fixed $Z$, evaluated on the witness.
The chain rule gives the three initial coordinate rows and
$$
 r_{i+1}=r_i'+r_i
 \begin{pmatrix}
 0&1&0\\0&0&1\\-a/S&-b/S&-j/S
 \end{pmatrix}.
$$

If $r_k,r_{k+1},r_{k+2}$ were dependent, the span up to the first
dependence would be stable under this row operation by the product
rule. This includes the zero span when $r_k=0$. Some nonzero column
$u\in K^3$ would annihilate every $r_i$ with $i\ge k$. In a new variable
$Y$ form $Q(Y)=\sum_{i<k}(r_i u)(Y-X)^i/i!$. Its first three Taylor
data are $u$. Repeatedly applying the row operation to the identity
$a r_0+b r_1+j r_2+S r_3=0$ shows that every derivative of
$\mathcal L_Y(Q)$ vanishes at $Y=X$. Its degree is below
$m_0A<p$ where $m_0$ is the primary multiplicity, so it vanishes
identically. This contradicts the commutator argument over the
extended constant field. Hence the three equations have rank three.

Work on the open graph where this minor is nonzero. The first three
equations $Y_k=Y_{k+1}=Y_{k+2}=0$ cut smooth curves. If also
$Y_{k+3}=0$ identically on such a curve through a chosen point,
the graph derivation descends to its function field. The first three
equations generate the ideal locally at the generic point and their
derivatives vanish there. Work over $K$ for this argument. A
$K$-rational witness on the smooth locus lies on a unique geometric
component there, and the corresponding component over $K$ suffices.
No extension of the derivation to an algebraic closure is needed.

As in the [second-order curve proof](mca-fixed-scalar-tangents.md#4-if-the-last-equation-vanishes-along-a-curve),
$P_*(Y)=\sum_{i<k}Y_i(Y-X)^i/i!$ now solves
$f(Y,Z,P_*,P_*',P_*'',P_*''')=0$ identically. Indeed $f$ vanishes
in the function field since all other factors are nonzero at the
chosen point. The derivation fixing $Y$ kills $P_*$ by telescoping
and kills $Z$. Repeated differentiation of the identity at $Y=X$
gives all ordinary derivatives, and the degree is below $p$.
For a simple site, the coefficient of $(Y-x)^{m_x-4}$ in this
equation on arbitrary polynomial inputs is divisible by
$P_*(x)-L_x(Z)$ by eliminating the constant coefficient using contact.
The quotient is nonzero at the chosen point since differentiation in
that coefficient gives the nonzero term of order $m_x-4$ of $a$.
Thus all $k$ simple agreements persist on the curve. They determine
one affine polynomial family of messages.

If this family explains the two rows jointly on $c$ sites, each bad
label needs at least $\max(1,A-c)$ additional sites, disjoint across
different labels. This uses the original witness set when $c\ge A$.
At most $n-A+1$ labels result. If $Z$ is constant there is at most one.

## 3. Removing factors with an auxiliary equation

Use the following primary $(m_0,w_0,v_0,h_0)$ and auxiliary
$(m,W,V,H)$ profiles. The parameter $\lambda$ pays for the auxiliary
degree and $b_0^*$ is a floor for the scalar height used only in the
last count.

| Rate | Primary | Auxiliary | $\lambda$ | $b_0^*$ |
|---|---|---|---:|---:|
| 1/8 | $(49,46,118,2028)$ | $(600,570,1453,30000)$ | 15 | 6 |
| 1/16 | $(54,58,173,3794)$ | $(1200,1308,3880,48000)$ | 23 | 13 |

Start with $G_3$.
For each remaining nonempty subproduct $G$ use its actual degrees
$(h,d,w)$ in $(c+t,t,I)$, respectively. Thus
$$
          1\le d\le v_0,\qquad d\le h\le h_0,\qquad
          3\le w\le\min(3d,w_0).
$$

The [quotient argument](mca-quotient.md#2-a-second-equation-on-a-regular-product)
works here with one additional jet. To check its contact premise,
differentiate the substituted $G$ in $C$ and $E$. The results are
$6G_{U_3}+T^3G_{U_0}$ and $-T^4G_{U_0}$, each of order at least
$\nu_x(G)$. Hence $T G_{U_3}$ has that order as well.
On the assigned regular witnesses $G_{U_3}$ is nonzero of degree
at most $\Delta(G)-D$. This gives
$\sum_{x\in I_P}\nu_x(G)\le\Delta(G)+\gamma$.

More explicitly, at stage $i$ subtract $i(h,d,w)$ from the auxiliary
caps $(H,V,W)$. Set the strict global weighted cutoff to
$mA-i(\Delta(G)+\gamma)$, and at site $x$ truncate at
$(m-i\nu_x(G))_+$. Keep arbitrary powers of $X$ in the local images.
Multiplication by $G$ injects each next local image into the preceding
one. A polynomial whose local images are all in these embedded spaces
vanishes on every assigned regular witness by the preceding inequality.
Using the primitive product for global division, the dimension of
multiples at stage $i-1$ exceeds the stage-$i$ source dimension by
at most the number of monomials in a strip of $\Delta$-width $\gamma$.
A monomial with jet degree $t$ contributes to this strip only if
$$
                D(t+id)< mA-(i-1)\gamma ,
$$
since $\Delta(G)\ge Dd$. This restriction saves a substantial part
of the count.

Let $N(H',V',W')$ count monomials in the scalar and four jets under
the three caps, zero for any negative cap. Define
$$
 \begin{aligned}
 V_i&=\min\left(V,\left\lfloor
                 \frac{mA-1-(i-1)\gamma}{D}\right\rfloor\right),\\
 \mathcal L(h,d,w)&=\gamma\sum_{i\ge1} N(H-ih,V_i-id,W-iw).
 \end{aligned}
\tag{2}
$$
Each unit in the sum counts at most $\gamma$ choices of $X$ power.
The [telescoping dimension lemma](../../../ArkLib/Research/ProximityGap/Frontier/McaQuotient.lean)
therefore gives a polynomial of at most the auxiliary caps, vanishing
on every remaining regular witness and not divisible by $G$,
whenever $\mathcal L(h,d,w)<\Sigma_{\rm aux}$. The stages terminate
since $d\ge1$. Choose one factor not dividing this polynomial and
remove it. Its assigned witnesses now lie on a proper intersection.
The test in section 6 ensures this is possible each time the current
regular product is too large for the remaining budget.

## 4. Exceptional solutions and the cost of removal

Use the base embedding with all nonnegative lattice monomials
$$
           c+t\le h_0,\qquad t\le v_0,\qquad I\le q=w_0+2 .
$$
The constant and coordinate monomials are present. In particular
the affine chart retains zero coordinates. This polytope has the
integer decomposition property. For a lattice point of a multiple,
distribute $b_3$ greedily, filling copies up to index $q$. At most
one index remainder is odd, so the $b_2$ capacities sum to the
floor of half the remaining index. Then distribute $b_1$. The
total-degree bound does not interfere so far since $v_0\ge q$.
Finally distribute $b_0$ and then $c$ in the remaining capacities.
The same proof works for fewer jets. The divisibility of $q$ by
both two and three is used here.

Denote the normalized volumes for order $3,2,1,0$ by $P_3,P_2,P_1,P_0$.
For $h=h_0$, $v=v_0$ these are
$$
\begin{aligned}
216P_3&=360(2hv-v^2)q^3-330h q^4+85q^5,\\
P_2&=3q^2[h(2v-q)-v^2]+7q^4/8,\\
P_1&=3q[h(2v-q)-v^2]+q^3,\qquad P_0=2hv-v^2.
\end{aligned}
$$
For example integrate over $b_1+2b_2+3b_3\le q$. With
$u=b_1+b_2+b_3$, the remaining area is
$h(v-u)-(v^2-u^2)/2$. The simplex has volume $q^3/36$ and averages
of $u,u^2$ equal to $11q/24,17q^2/72$. Multiply the integral by
$5!$. The lower-order formulas follow by the same integration with
fewer coordinates. The degree of the projective closure is bounded
by normalized volume, either by the monomial degree theorem or by
comparing Hilbert functions with counts in dilated polytopes.

### Descent on singular loci

The original scalar-only factors cost at most $h_0$. The intersection
of $G_3$ with its highest partial is proper by squarefreeness and
positive last degree of each factor below the characteristic. It has
dimension at most three and degree at most $P_3$, since both equations
are hyperplanes of this embedding. For $G_2,G_1,G_0$ use their own
spaces from the start, dropping unused jets but retaining the scalar.
Their zero loci have dimension at most $3,2,1$ and respective degree
at most $P_2,P_1,P_0$.

On each of the four loci start the [component descent](mca-component-descent.md#3-paying-for-dimension-decreases)
with the separant of $G_3$ or the corresponding lower-order product.
Differentiate in the highest active jet until reaching a nonzero
scalar polynomial over $K$. The terminal roots cost at most $h_0$
per chain. On each component skip equations that vanish identically
until a proper hyperplane cut is available. The preceding equation
is regular off that cut, and on the cut dimension decreases without
increasing the sum of degrees. Retain the initial coordinates even
if the order drops. Use only derivatives of the primary products over $K$ in this chain.
Their vanishing at an actual jet point means a trajectory identity
in $X$. Work with reduced components throughout. Positive intersection
multiplicities can only increase the degree upper bounds.

For a regular piece of dimension $b$ and degree $e$, add the next
derivative of its actual order in a separate projective line. If
that order is $j$, the new variable represents $P^{(j+1)}$ even
when a copy is already retained. Form the total derivative equation
using only the active variables and this new one. It is linear in
the new variable with nonzero coefficient and of base degree at
most one. The Segre graph therefore has degree at most $(b+1)e$.
Indeed taking a product with a line multiplies the degree by $b+1$
and the new equation is a hyperplane there.

For any such equation the same recurrence as for order three applies.
For clarity, in order three put $J=\mathcal D^2 G$ and
$\mathcal T=S_G\mathcal D-J\partial_R$. Then
$$
        Y_{4+i}=M_i/S_G^i,\qquad M_0=R,\qquad
        M_{i+1}=\mathcal T M_i-i M_i\mathcal D S_G .
\tag{3}
$$
In order $j$ replace 4 by $j+1$. Two shifts increase the base index
by at most two, which is why the embedding permits $w_0+2$. The base
degrees and degrees in the added variable of $J$ are at most $(1,2)$.
The coefficients $S_G U_l$ for shifts to the next retained jet and
$\mathcal D S_G$ have base degree at most one. Partial differentiation
preserves this bound on each factor by downward closure. Thus $M_i$
has bidegrees at most $(i,i+1)$.

When $a<k$ agreements are common on a component, the
[shortened Taylor argument](mca-prolonged-jets.md#2-the-graph-and-the-taylor-cut)
expresses another agreement using the first $k-a$ derivatives including
order zero. After clearing denominators the equation has Segre degree
at most $k-a$. Averaging over sites costs at most
$(k-a)(n-a)/(A-a)\le\theta$. With at least $k$ common agreements
the affine-family count applies and $h_0\theta\ge n-A+1$ covers it
on a varying-scalar component, whose degree is at least $h_0$.
Dimension zero and constant scalars cost at most one per point or
component. Thus the regular piece costs $(b+1)e\theta^b$.
Only base degrees pass to the next singular cut. Set
$$
        B_1=2\theta+1,\qquad B_2=3\theta^2+B_1,\qquad B_3=4\theta^3+B_2 .
$$
The resulting total, before removed factors, is at most
$5h_0+(P_3+P_2)B_3+P_1B_2+P_0B_1$.

### Regular factors removed by the quotient argument

The closures of the removed factor loci have total base degree at
most $P_3$ since all are components of one hyperplane. Each corresponding
auxiliary polynomial has degree at most $\lambda$ in that same
embedding, since $(H,V,W)\le\lambda(h_0,v_0,q)$ and integer decomposition
holds. Intersect each factor with its own auxiliary equation **before**
taking a product with the extra line. Each intersection is proper
by coprimality, and the sum of the degrees is at most $\lambda P_3$.
Their dimension is at most three, so the regular graphs together
have degree at most $4\lambda P_3$. Use the equation of the original
regular product to recover the graph and its successive jets. Even if
the auxiliary intersection is everywhere nonreduced, this needs no
derivative of the auxiliary equation or derivation on the intersection.

Use the four cleared Taylor equations of orders $k$ through $k+3$,
each of Segre degree at most $k$ by (3). On the open graph of the
original product, section 2 gives a simultaneous base locus of
dimension at most one. On the removed loci a generic linear combination
therefore cuts every component of dimension at least two properly.
Repeat on the remaining surfaces. On curves, use a further generic
combination on each curve where some equation is nonzero. The other
curves are contained in the full base locus. Each such curve through a
selected point is a component of the smooth first-three-equation locus,
so the affine-family proof applies. Its degree pays for the labels
since $kh_0\ge n-A+1$ on varying-scalar curves. All generic choices
avoid only finitely many proper linear subspaces over the infinite
field $K$. Only affine components meeting the regular open set need
be kept, and their projective closures give the degree bounds.
This argument never requires the restriction of three independent
differentials to a hypersurface to be independent.

Thus the full exceptional allowance is
$$
 \mathcal E=5h_0+(P_3+P_2)B_3+P_1 B_2+P_0 B_1+4\lambda P_3 k^3 .
\tag{4}
$$

## 5. Counting the remaining regular product

Put $h_*=\max(h,b_0^*)$. Now work on the original regular graph of
the remaining product $G$ over $K$, retaining $R$ as a fourth derivative
coordinate. Give $U_1,U_2,U_3,R$ weights $1,2,3,4$ and other variables
weight zero. Record separate degrees in $Z,U_0$ and this weight.
The two graph equations have bounds $(h_*,d,w)$ and $(h_*,d,w+1)$.
The operator $\mathcal D$ increases index by at most one and does not
increase either separate degree. The weights of $S_G,J,\mathcal D S_G$
are at most $w-3,w+2,w-2$, respectively. In (3), the middle term
also loses four by $\partial_R$. Induction gives bounds
$(ih,id,4+i(w-2))$ for $M_i$. Consequently the four numerators of
orders $k$ through $k+3$ all have bounds
$$
               (kh_*,kd,T),\qquad T=k(w-2)+4 .
$$
The numerators need no common denominator on the regular open set.

Make a finite cover by replacing the four derivative coordinates
by $\alpha_i+y_i^i$ for $1\le i\le4$, respectively. Choose each
$\alpha_i\in K$ different from the corresponding coordinate at all
the finitely many selected witnesses. Every selected point has exactly
$24$ distinct geometric lifts. The cover is étale on an open set
containing these lifts since $p>3$. We use it only to count points.
All differential identities and curve classifications are established
on the original graph before base extension.

The index bound is now an ordinary total degree bound in the four
$y$ variables. Homogenize to the displayed bounds on
$\mathbb P^1\times\mathbb P^1\times\mathbb P^4$, with hyperplane
classes $L,M,U$. Count on the open set where the cover is étale,
the graph is regular and the fixed-scalar minor of section 2 is
invertible. At every selected point the graph equations followed by
the first three Taylor equations cut properly in sequence. Indeed,
their joint differential has rank five by section 2. Retain only
components meeting this open locus at selected points. At each step
their closures occur with positive multiplicity in the proper
hyperplane-section or divisor intersection on the preceding retained
components. The class of any omitted effective cycle has nonnegative
intersection with the remaining globally generated divisor classes.
This permits iteration even if the full homogenized equations have
components at infinity.

On each resulting curve a proper last cut charges its points to
the degree of $kh_*L+kdM+TU$. If that equation vanishes identically,
the image is a curve since the cover is finite on the affine chart.
It lies on the first-three-equation locus through the original
selected point. There the smooth curve is unique and section 2 applies.
The projection to $Z$ is nonconstant since its differential is
nonzero by the invertible fixed-scalar minor. On the normalization
of the lifted curve each label has at most $\deg L$ preimages, counting
geometric points. The affine family of section 2 thus contributes at
most $(n-A+1)\deg L\le kh_*\deg L$. This charges the **lifts** even
if several over a single witness lie on the same curve.

It follows that 24 times the number of selected regular labels is
bounded by the coefficient of $LMU^4$ in
$$
 (h_*L+dM+wU)(h_*L+dM+(w+1)U)(kh_*L+kdM+TU)^4 .
$$
This coefficient is $h_* F(d,w)$, where
$$
 F(d,w)=d\left(2T^4+8k(2w+1)T^3+12k^2w(w+1)T^2\right).
\tag{5}
$$
The subtraction of two in $T$ matters when $w$ is small. It comes
from tracking four derivative weights through the recurrence.

## 6. Exhaustive degree tests and reproducibility

Let $B=\lfloor P_{\rm BLS}/2^{128}\rfloor$ and
$R_{\rm left}=B-\lceil\mathcal E\rceil$. If $h_*F(d,w)\le24R_{\rm left}$
the remaining product fits. Otherwise, putting
$z=\lfloor24R_{\rm left}/F(d,w)\rfloor$, the smallest height to test
is $d$ when $z<b_0^*$ and $\max(d,z+1)$ otherwise. The loss in (2)
is nonincreasing in $h$ by inclusion of supports. Test just this height
if it is at most $h_0$. The dichotomy is
[proved in Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaThirdBudget.lean).
The verifier enumerates every $(d,w)$ in section 3 and supplies the
largest loss of the required tests. Strictly positive margins below
show we can always remove a factor when the product is too large.
There are finitely many factors. Adding the exceptional and final
regular contributions gives at most $B$ bad labels. The same estimate
holds for every larger required agreement since its witnesses are
among those covered. This proves first failure at least $n-A+1$.

### Exact counts

The generating series for $C_3(t,j)$ is the Gaussian binomial for
partitions in a $t$ by $3$ rectangle, with one extra partial sum.
Equivalently $C_3(t,j)$ is the coefficient of $x^{j-1}$ in
$$
 \frac{(1-x^{t+1})(1-x^{t+2})(1-x^{t+3})}
      {(1-x)^2(1-x^2)(1-x^3)} .
$$
Indeed the fixed-degree monomials correspond to at most $t$ parts
of sizes one, two and three, padded with zeros. The product follows
by splitting on whether a part of size three occurs, and recursively
doing the same for smaller rectangles. The two-variable-index version
has the same interpretation and a direct count by symmetry about
index $t$. For $1\le j\le t+1$ it is $\lfloor(j+1)^2/4\rfloor$.

For nonnegative caps,
$N(H,V,W)=\sum_{t=0}^{\min(H,V)}(H+1-t)C_3(t,W+1)$.
To evaluate quickly, expand the numerator in the last display.
Write $c(j)$ for the denominator's reciprocal coefficient of degree
$j-1$, zero for $j\le0$. For each step $s=1,2,3$ tabulate
$a_s(j)=\sum_{t\ge0}c(j-st)$ and $b_s(j)=\sum_{t\ge0}t c(j-st)$.
These obey $a_s(j)=c(j)+a_s(j-s)$ and
$b_s(j)=a_s(j-s)+b_s(j-s)$. Subtract the shifted tail after the last
allowed $t$. This gives the population formula in the verifier.

Run from the repository root with Python 3 and a C++17 compiler.

```sh
python3 -B scripts/probes/probe_mca_third_quotient.py
```

The C++ helper bounds $m,w\le6000$ and $t\le20000$. The sum of
layer ranks is bounded at each $t$ by
$12000\binom{20003}{3}<2^{63}$. Even the eight terms in a coefficient
expansion fit since each $c(j)$ counts at most $\binom{12004}{3}$
choices. The other products in the slice counter use 64-bit integers.
Python uses unbounded integers and exact fractions for the moments,
volumes and degree tests. It compares 2,304 small populations with
direct enumeration and every primary rank with a separate sum of
second-order kernel bounds.

| Rate and profile | $C_*$ | $J_*$ | $R_*$ | $\Sigma$ |
|---|---:|---:|---:|---:|
| 1/8 primary | 644861954 | 44394926592 | 4020660507 | 8780618158848 |
| 1/8 auxiliary | 182139646794008 | 154704833717529312 | 13073634346671976 | 737248755262480807561952 |
| 1/16 primary | 3514135120 | 347921054790 | 16605504168 | 24601654473798 |
| 1/16 auxiliary | 9410706685639666 | 20824842288677659464 | 935615086017604582 | 48407483770633886282333000 |

| Rate | $P_3$ | $P_2$ | $P_1$ | $P_0$ | $R_{\rm left}$ |
|---|---:|---:|---:|---:|---:|
| 1/8 | 69303582720 | 2543698944 | 53007552 | 464684 | 119029266033306761367089327785478412186 |
| 1/16 | 386991000000 | 11407014000 | 190143900 | 1282795 | 84985277296114960582354878982951066111 |

| Rate | Pairs | Worst $(h,d,w)$ | Maximum loss | Auxiliary surplus minus maximum loss |
|---|---:|---|---:|---:|
| 1/8 | 4862 | $(191,8,5)$ | 732360876762469862024457 | 4887878500010945537495 |
| 1/16 | 9156 | $(203,15,7)$ | 47172431896912092870751091 | 1235051873721793411581909 |
