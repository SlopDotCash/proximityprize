# Mixed cuts at combined dimension 134

For [#4783](https://github.com/SlopDotCash/proximityprize/issues/4783), the following are **necessary conditions** on an over-budget marked list at $A=549453955$ hits on the BLS scalar smooth grid of size $n=2^{30}$, with degree bound $D=2^{29}-1$. They apply at every positive finite width. Write $B=154095187621958656428822154526901524485$, $g=A-D=12583044$ and $e=n-A=524287869$.

**Conclusion.** The affine message and complementary locator dimensions cannot sum to 134. This is a written argument together with the [nonconcurrent case](mixed-five-nonconcurrent.md). The previous sum-133 bound therefore raises their sum to at least 135. Larger dimension sums remain open.

Independently of the last two steps, any putative overrun at sum 134 must satisfy
$$
 64\le r\le70,\qquad R(3,3)=9,\qquad R(4,3)=R(3,4)=12,\qquad R(3,5)=15,\qquad R(5,5)=19 .
$$
Also $R(4,4)=15$ and $R(4,5)=R(5,4)=17$. In particular the rank-22 branch, which survives the single-seed count in the issue, cannot occur. The proposed inverse theorem $R(5,5)\ge23$ only follows vacuously after excluding the entire dimension layer. No such rank assertion is made for arbitrary polynomial spaces.

## Inputs and the actual word

Mark any $A$ hits for each of $M>B$ labels. Pack interleavings by powers of an indeterminate. The [combined 133 bound](combined-133-ceiling.md) excludes any drop of the message dimension. Extend constants to an algebraic closure. Translate the messages and word by a list member. Let $U$ be the span of the translated messages $f_i$ and $V$ the span of the monic locators $L_i$ vanishing on the complements of the marked sets. Write $r=\dim U,\ m=\dim V=135-r$. Use [field rigidity](pp26-fieldrigidity.md), the [quartic omissions](quartic-locator-descent.md) and [Schwarzian height bound, §6](schwarzian-fibres.md). We have $55\le r\le79$, a common ratio field $k(t)$ with $h=\deg_X t\le2^{22}$, and normalized degrees $d\ge r+6,\ c\ge m+10$. Work with both spaces up to fixed rational factors in the common parameter, harmless for all dimensions below.

For generic shortenings to dimensions $i,j$, cut $U,V$ by independent sets of $r-i,m-j$ simple point conditions, respectively. Let $R(i,j)=\dim U_iV_j$ before evaluation and $\kappa_{ij}=ij-R(i,j)$. Let $W_a(E,G)$ denote the space of tensors in $E^{\otimes a}\otimes G$ symmetric in the first $a$ slots and vanishing on each diagonal between one of those slots and the last. Write $F(E,G)=\sum_a\dim W_a(E,G)$. The list enters through
$$
 H(L_i)=f_i L_i,\qquad M\le F(U,V),
$$
where $H$ is multiplication by the translated word modulo the grid vanisher. The first identity holds by the marked hits and $\deg f_iL_i\le D+e<n$. The second follows by filtering linear combinations of $f_i^{\otimes a}\otimes L_i$ by first nonzero degree as in the [diagonal rank proof](locator-product-rank.md). The common-word identity forces the vanishing diagonals, and separating products terminate the filtration. Only the original pair uses this input. One must not reapply the [fixed-word prolongation](fixed-word-prolongation.md) to shortened subspaces without further hypotheses.

## Two-sided evaluation and descent

Think of $K_{ij}=W_1(U_i,V_j)$ as a space of bivariate polynomials in $x,y$. Put $\kappa=\kappa_{ij}$ and take
$$
 a=\kappa-\kappa_{i,j-1},\qquad b=\kappa-\kappa_{i-1,j}.
$$
For positive $\kappa$ both are positive, since evaluation at a fresh generic point cannot kill a nonzero polynomial. The dimension of the rational span over $k(y)$ in the $x$-slot is $a$, since evaluation at generic $y$ has precisely this rank. Constants here and below include the cuts already imposed.

**Two-sided bound.** We have $\kappa\le ab$. Indeed $a$ fresh generic $x$-values distinguish the whole $a$-dimensional space over $k(y)$ by successive evaluation. Their joint evaluation is therefore injective on $K_{ij}$ after adjoining these values to the constants. Each individual evaluation has image of dimension $b$ over the enlarged constant field. This proves the bound, also for $\kappa=0$.

An additional compatibility check, valid when $\kappa>0$, is
$$
 \kappa\ \ge\ \kappa_{i-1,j}+\kappa_{i,j-1}-\kappa_{i-1,j-1}+1 .
$$
The sum of the two singly cut subspaces has intersection term given by the simultaneous cut and lies in the kernel of evaluation at the fresh pair. The latter kernel has codimension one.

**Descent at any positive plateau.** For fixed $i$ write $a_j=\kappa_{ij}-\kappa_{i,j-1}$. Suppose $a_j=a_{j+1}=a>0$. Use an $i$-tuple of polynomials in $y$ for each syzygy in $K_{ij}$. Its rational span $S$ has dimension $a$. Removing any one locator cut leaves the same rational span by the equality of dimensions and inclusion. Thus a normalized nonzero Plücker chart of $S$ is independent of every locator cut separately. The coordinates lie in the intersection of the fields omitting one independent variable at a time, which is the original coefficient field with $y$ and the message-cut constants. This proves descent.

Now let $T=S\cap V^i$, as a vector space over constants before locator cuts. The intersection commutes with extension of constants by clearing denominators in linear equations. With the $m-j$ cuts imposed its dimension is exactly $\kappa$. Indeed all its vectors satisfy the syzygy equation, and conversely the cut kernel lies in $S$. Each generic point costs exactly $a$ dimensions, since the final space already spans $S$ rationally, so every preceding space spans $S$ too. This proves
$$
 \dim T=\kappa+a(m-j).
$$
Set $a-1$ pivot components to zero in $T$. There remain at least $m-aj+\kappa$ scalar multiples of a fixed rational direction. When this lower bound is positive, two nonzero components have a nonconstant ratio $\rho$, since a constant direction cannot be a syzygy among independent basis elements. Project to the denominator component. This embeds the remaining space into $\{v\in V:\rho v\in V\}$, proving
$$
 \delta_V(\rho)=\dim(V+\rho V)-m\le aj-\kappa.
$$
The same statement holds with the two roles interchanged. The plateau condition is needed for this descent.

## A contraction using two slots on one fibre

Suppose $\rho\in k(t)$ is nonconstant and $\delta_V(\rho)\le2$. By [field rigidity, §5](pp26-fieldrigidity.md) its original height is at least $g$ and below $2g$. For $K=k(\rho)$, $KV$ has dimension two over $K$, every $K$-line meets $V$ in at most 42 dimensions over constants, and all such $\rho$ generate one field, also after scalar extension. The proof of that section uses only the locator degree, the common height inequality and the separation bound for this step. Here the degree $q=[k(t):K]$ is at least four since $3h<g$. All fibres used next are generic and separable.

**Claim.** If $\dim_K KU\le3$ as well, the overrun is impossible.

At a node of the recursion write $E\subset U,G\subset V$ for the current spaces, of dimensions $i,j$. Keep the invariant that a $K$-line meets $G$ in dimension at most $(j+28)/2$, after allowing extensions of constants. Initially $m\ge56$ and $42\le(m+28)/2$. Consider a new cut of $G$ at one or two points of a fresh generic $\rho$-fibre, dropping dimension by $b\le2$. All lines meeting the old space in at most $j/2$ dimensions satisfy the new bound automatically. There is at most one line meeting the old space in more than $j/2$ dimensions, since distinct lines are disjoint off zero. If it exists after adjoining the fresh point, it already exists over the earlier algebraically closed constants. For example, choose a $K$-basis of $KV$, clear denominators in its coordinates on $G$ and require a tuple of more than $j/2$ independent vectors of $G$ with all pairwise two-by-two minors identically zero. This is a finite system of polynomial equations and inequations. Existence after extension implies existence before extension by algebraic closedness. The unique line thus loses at least one dimension at the fresh point, proving the invariant since $b\le2$.

If $j>30$, the space $G$ still has rank two over $K$. At any two distinct points of that generic fibre its evaluations are independent. In fact the projective evaluations of $V$ on the fibre are pairwise distinct because its ratios generate $k(t)$, and span a plane in vector coordinates. The restriction to $G$ retains both dimensions, so no pair becomes proportional. The identification of fibre rank with rational rank follows by evaluating a field basis on the $q$ conjugates, as in [whole-fibre descent](pp26-distinctfields.md).

Assume $i>3,j>30$. The evaluations of $E$ on the fresh fibre have rank $a$ with $1\le a\le3<q$. Select a basis of these evaluations and choose one further nonzero evaluation. Order the basis so that this further evaluation has nonzero coefficient in the last basis direction. Cut $E$ successively by these $a$ evaluations. At each step contract one symmetric slot at the chosen point. In positive order the kernel consists of the tensors with all symmetric slots in the new cut. The image loses one order and its last slot vanishes at that point by the diagonal condition. At the **last** step the additional evaluation is a nonzero multiple of the chosen one on the current $E$, so the last slot also vanishes at the additional point. This costs two independent $G$ conditions. The order-zero space passes only to the fully cut $E$ branch. The fibre is fresh relative to $G$ in every such branch because earlier cuts in this sequence affect only $E$.

This proves $F(E,G)\le T(i,j)$ by induction using the following upper bounds. Use the ordinary Pascal bound $\binom{i+j-1}i$ if $i\le3$ or $j\le30$. Else use
$$
 T(i,j)=\max_{1\le a\le3}\left(
 T(i-a,j)+\sum_{b=0}^{a-2}T(i-b,j-1)+T(i-a+1,j-2)
 \right).
$$
The ordinary bound follows by contracting at fresh points, starting from $F(1,j)=j$ and $F(i,1)=1$. The probe gives
$$
 \max_{55\le r\le79} T(r,135-r)
 =97380146815413768636670825659500523483<B
$$
at $r=66$. This proves the claim.

### Application at three dimensions

Suppose $R(3,3)=8$. As verified below the pencil bounds and concavity force $R(3,3)\ge8$ and $R(3,4)\ge10$. Thus $\kappa_{33}=1,\ \kappa_{34}=2$ by positivity of the next increment. Apply the rank-one plateau with $i=j=3$. Every nonconstant ratio of linear combinations of the syzygy coordinates has $\delta_V\le2$, so generates the same $K$ by the uniqueness result. Those coordinates span exactly two dimensions over constants. Otherwise there would be independent $1,R,S$ after dividing by one coordinate, with $S$ a non-affine fractional linear function of $R$. Then $R+S$ has degree two in $R$, contradicting uniqueness applied to $R+S$.

Consequently the syzygy exhibits $u,\rho u$ in $U_3$ for some nonzero $u$. Fix the field and a generator from one instance, then choose fresh generic cuts over the enlarged constants. Uniqueness applies over the common extension, and a fractional linear change preserves the existence of a pair by taking two linear combinations of the pair. The subspace $\{u\in U:\rho u\in U\}$ now loses one dimension per generic cut until exhausted, since the required pair of zeros is one scalar condition. It has dimension at least $r-2$. Therefore $\delta_U(\rho)\le2$, giving $\dim_K KU\le2$ by restriction to a generic fibre. This contradicts the claim. Hence $R(3,3)=9$.

In fact the same contradiction applies to a rank-one plateau at $i=4,j=3$ with $\kappa_{43}=1,\kappa_{44}=2$, now giving $\delta_U(\rho)\le3$. In particular $R(4,3)=11$ requires $\kappa_{44}=3$, since positivity gives at least two and the rank floor below gives at most three.

## A message line of codimension one is impossible

We now use $61\le r\le73$, obtained by the three-by-three row of the table below. Let $P\subsetneq k(t)$ be a nonconstant subfield containing the constants. Write $P=k(z)$ by Lüroth. Assume there is a codimension-one subspace $U'$ in a single $P$-line. Here all spaces can be multiplied back by their original common factors, so in the original variable $U'=u E$ for $E\subset P$ of dimension $r-1$. We allow arbitrary extensions of algebraically closed constants. The original height of $z$ is at most $D/(r-2)$ by the [pullback degree inequality](secant-rank.md) applied to $E$ in the parameter $z$. This only uses the base-point-free normalization, even if the induced series does not generate $P$. In particular generic fibres are separable.

### When every $P$-line misses at least nine locator dimensions

Write $\rho(a)$ for the rank on $a$ independent whole fibres of $z$ on $V$. Then
$$
 \rho(a)\ge\min(m,a+\min(a,9)).
$$
Indeed the increments are positive until exhaustion. A unit increment at step $l+1$ strictly before exhaustion yields a $P$-line of codimension $\rho(l)-l$ by [unit-increment descent](pp26-distinctfields.md). If the bound first failed in the first nine steps, the violating step would be such an increment with $\rho(l)-l\le8$. Subsequent steps need only positivity.

The [whole-fibre contraction](pp26-distinctfields.md) now gives
$$
 \dim W_a(U',V)\le\binom{r+a-3}a(m-\rho(a)).
$$
For the original $U$, fix a complementary vector $w$ and filter $W_j(U,V)$ by allowing at most $b$ copies of $w$ in the first $j$ slots. In each successive quotient take the coefficient at $b$ specified copies of $w$. Symmetry makes this map injective into $W_{j-b}(U',V)$. The diagonal equation on any remaining slot holds because a further copy of $w$ would exceed the filtration bound. This works without dividing by factorials. Summing over $j<m$ counts each term at most $m$ times. Hence
$$
 M\le m\sum_{a=0}^{m-1}\binom{r+a-3}a(m-a-\min(a,9))_+
 \le109497850402454963281427176645601009472<B.
$$

### When a $P$-line contains a locator subspace of codimension at most eight

Put $W=V\cap P v$ with $b=\operatorname{codim}_V W\le8$. We have $b\ge1$ since $V$ generates $k(t)$ by ratios. The labels inside $W$ cost at most $C_{133}=152898657406538036626065937717686053889$ by the [sum-133 bound](combined-133-ceiling.md), using a rounded-up value. For the others adapt the [exceptional locator charts](pp26-distinctfields.md). Retaining the coordinates of the message gives a smaller Bézout estimate here than clearing a product of interpolation denominators.

Choose a $P$-linear functional $\pi:k(X)\to P$ annihilating $Pv$ and nonzero on each outside label. There are only finitely many labels, so a generic choice suffices. Cover the outside locator lines by $b$ charts in each of which one complement coordinate is one. Write the locator as $L=B(\lambda)+L_W(x)$ with $b-1$ variables $\lambda$ in the affine complement and $m-b$ variables $x$ in $W$. Write the message as $u p+\eta w$ with $p\in E$ described by $r-1$ coordinates and one scalar $\eta$. Every label satisfies
$$
 H(L)=(u p+\eta w)L,\qquad
 \pi\big((H(L)-\eta w L)/u\big)=p\,\pi(B(\lambda)).
$$
These use the original polynomial equation, with no shortening. Choose $r-1$ values of $z$ interpolating $E$, avoiding all poles of the coefficient functions and all zeros of the right-hand multiplier for the finitely many actual outside representatives. This supplies $r-1$ scalar equations. On the open set where those multipliers are nonzero the equations solve uniquely for the $r-1$ coordinates of $p$. Before substitution, the system of these equations on this open is a graph of dimension $m$ over the remaining coordinates.

Impose also all coefficients of the first equation. Solutions on the open are a finite disjoint union of relatively closed open parts of affine linear spaces, one per possible message. Indeed $L\ne0$ determines the message, and every such message has at least $A$ hits by evaluation and $\deg L\le e$. There are only finitely many possible messages by interpolation on $D+1$ hits. For a fixed message the remaining equations are linear in the locator. For each of the at most $m+1$ possible dimensions, cut by that many generic affine hyperplanes to obtain one isolated point per component of that dimension on the open.

Now replace each of the $m-b+r-1$ variables in $x,p$ by a seventh power plus a generic shift. Leave $\eta,\lambda$ unchanged. Each selected point has $7^{m-b+r-1}$ distinct isolated lifts. The projected equations have degree at most eight because $\pi(B(\lambda))$ contains no $x$ variables. All remaining equations have degree at most fourteen. The first $r-1$ equations still cut out a set of dimension $m$ on the open by finiteness of the power substitution. Applying affine Bézout there gives at most $8^{r-1}14^m$ isolated points upstairs. Explicitly, take closures of the components meeting the open after each of the first $r-1$ cuts. The intermediate graph before substitution has the expected dimension at every step, using interpolated values as coordinates. The finite coordinate substitution preserves the dimension bound. Then apply at most $m$ generic combinations of the other equations, retaining any components already in their common zero set and cutting every other component properly as in the cited chart proof. This only counts isolated points on the open, so components supported on the discarded denominator locus are irrelevant.

Consequently the outside labels cost at most
$$
 \left\lfloor\frac{b(m+1)8^{r-1}14^m}{7^{m-b+r-1}}\right\rfloor
 \le197093394029010024744980753742328248<B-C_{133}.
$$
This proves the codimension-one exclusion in both cases.

## No ternary product with just three extra dimensions

For either $Z=U,V$ write $N=\dim Z$. First, $\delta_Z(t)>3$. Otherwise $Z+tZ+t^2 Z$ has dimension at most $N+6$, since multiplication by $t$ takes the first successive quotient onto the second. Enlarge each row on that side by the three quadratic monomials in the numerator and denominator of $t$. No nonzero combination erases more than $2h<g$ sites. For messages use the error rows, allowing three more dimensions from the common word. The [separation of subspaces](shared-locator-rank.md) gives
$$
 M\binom{s+2}2\le\binom{142}s \quad(Z=U),\qquad
 M\binom{r+2}2\le\binom{140}r \quad(Z=V),\qquad s=m-1.
$$
Both contradict the budget even using upper index 142 for both binomials. The maximum integer quotient is $143765831240169598872748338722085158787$.

**Ternary obstruction.** There is no three-dimensional space $J$ of rational functions with a space $A_0$ of dimension $a=N-3$ such that $A_0 J\subset Z$. Here and below a product of spaces means its linear span. After rescaling $J$ by a nonzero member and $A_0$ inversely, $1\in J$, $A_0\subset Z$, and $J\subset k(t)$ by the ratios of $Z$. Put $P=k(J)$.

We use two elementary product estimates.

* If $Q$ has rank $l$ over $P$ then $\dim QJ\ge\dim Q+2l$. Choose a $P$-basis from $Q$ for its rational span and filter by the initial basis segments. Each of the $l$ nonzero scalar coordinate quotients multiplies by $J$ with growth at least two by the ordinary leading-degree estimate on the rational line. These products inject into the corresponding quotients for $QJ$.
* Choose $A'\subset A_0$ nonzero minimizing $\alpha=\dim(A'J)/\dim A'$. For any finite-dimensional rational space $C$, $\dim(CA'J)\le\alpha\dim(CA')$. Add a basis of $C$ one element $c$ at a time. If the part of $A'$ whose $c$-multiple was already in the preceding sum has dimension $d_0$, its product by $J$ has dimension at least $\alpha d_0$ and already occurs in the preceding product sum. Thus the increase is at most $\alpha(\dim A'-d_0)$. Iterating with $C=J^{i-1}$ gives $\dim(A'J^i)\le\alpha^i\dim A'$. The leading-degree estimate gives $\dim J^i-1\le a(\alpha^i-1)$.

The first estimate forces $A_0$ onto a single $P$-line. If $P$ is proper, $\dim A_0J=N-1$, since $Z$ itself cannot be on that line. For $Z=U$ this contradicts the codimension-one exclusion. For $Z=V$, the second estimate with $\alpha\le1+2/a$ gives $\dim J^2\le5$ since $(a+2)^2<a(a+5)$. Therefore $J$ parametrizes a conic. In its own ratio parameter $\rho$ it is a common multiple of $\langle1,\rho,\rho^2\rangle$. Growth by two powers from $A_0$ to $A_0J$ is exactly two, so each step adds one and the next step adds at most one. Adjoining the single remaining locator direction gives $\delta_V(\rho)\le2$. This contradicts the 42-dimensional line bound of [field rigidity, §5](pp26-fieldrigidity.md) since $m-1>42$.

If $P=k(t)$ use $\alpha\le1+3/a$. We have $(a+3)^5<a^4(a+17)$ throughout $52\le a\le77$, giving $\dim J^5<18$. The plane image of $J$ therefore has degree at most three. Indeed a plane curve of degree at least four has at most three quintic relations, all multiples of its irreducible equation, out of 21 quintic monomials. In both plane arguments the image is nondegenerate and the degree in the ratio parameter equals the plane degree by birationality, or by intersecting with a generic line. Thus in the present case $J$ lies up to a common factor in the binary forms $S_d$ of degree $d=2$ or 3 and contains a multiple of $S_1$. For $d=3$, seek a quadratic whose two coordinate multiples lie in the given hyperplane of cubics. These are just two linear equations in three coefficients. Consequently $Z$ contains at least $N-3$ independent starting points for multiplication by $t$, contradicting $\delta_Z(t)>3$. This finishes the proof.

## Three relations in the four-by-four space

We prove $R(4,3)=12$. Suppose it is 11. Then $\kappa_{43}=1,\ \kappa_{44}=3$ by the first plateau exclusion. The three-by-three profile below gives the floors
$$
 R(3,4)\ge11,\quad R(3,5),R(5,3)\ge13,\quad
 R(4,5),R(5,4)\ge15 .
$$
Convexity of the nullities gives $\kappa_{45},\kappa_{54}\le5$ by the floors and $\kappa_{54}\ge 6-\kappa_{34}$. Hence $\kappa_{34}=1$ and $\kappa_{45}=\kappa_{54}=5$. Likewise $\kappa_{35}=\kappa_{53}=2$. Thus we have two rank-one plateaus at the neighbouring cells and two rank-two plateaus at the central cell.

Put $T=K_{44}$ of dimension three. At a fresh $x$ the line of tensors in $T$ killed by evaluation in the first slot is a copy of $K_{34}$. Its nonzero generator has matrix rank exactly two. Rank one cannot give a nonzero syzygy. For rank three, the three independent components on the locator side form a space $J$ with $m-3$ independent multipliers landing in $V$, by the plateau from $\kappa_{34}=1$ to $\kappa_{35}=2$. This contradicts the ternary obstruction. Interchanging the two sides gives the same matrix rank for the line killed at a fresh $y$.

### The two moving lines lie in planes

Consider the two-dimensional rational span $S(y)$ of evaluations of $T$ in $U_4$ at variable $y$. By the plateau $\kappa_{43},\kappa_{44},\kappa_{45}=1,3,5$, this family is defined independently of all locator cuts. We show the smallest constant subspace $H_0\subset U_4$ containing it has dimension three.

Work projectively. Each line $S(y)$ lies in the evaluation hyperplane at $y$ by the syzygy condition. No fixed point belongs to all the lines, since the basis of $U_4$ is independent. Let $B_x$ be the projective line of the first-slot column space of the rank-two tensor killed at a fresh $x$. It lies in the evaluation hyperplane at $x$ and meets every generic $S(y)$ by evaluating that tensor at $y$. In particular the $B_x$ vary with $x$.

If two generic $S(y)$ are skew, take three pairwise skew members. Identify the underlying four-dimensional space with $P_0\oplus P_0$ for a two-dimensional space $P_0$ so that these are the two summands and the graph of the identity. This is possible since both projections from the third line are invertible. Every $B_x$ meeting all three has the form $\ell_x\oplus\ell_x$ for a one-dimensional $\ell_x\subset P_0$. A further generic $S(y)$ is the graph of an invertible map preserving infinitely many $\ell_x$, hence the graph of $\lambda(y)$ times the identity. But then
$$
 T=\{(a,b,\lambda a,\lambda b):a,b,\lambda a,\lambda b\in V_4\}
$$
in this basis, since the rational span consists of syzygies and any vector in it with entries in $V_4$ is in $T$. This gives even dimension, impossible. The change of basis used fixed specializations of $y$ and can be made over enlarged constants.

The lines thus meet pairwise. Two distinct meeting lines span a projective plane. Any line outside that plane meeting both must pass through their common point. In that case every line of the family in the plane must also pass through that point, which is impossible. These incidence arguments may be made on a dense open parameter set, since meeting is closed. This proves the assertion about $H_0$. It is independent of the locator cuts by taking the smallest constant span, for example using the coefficients of a cleared rational basis for $S(y)$.

Interchanging the roles gives $G_0\subset V_4$ of dimension three independent of the message cuts. Consequently $T\subset H_0\otimes G_0$ and $\dim H_0 G_0=6$, since every relation of this smaller product is already in $T$.

### Two independent planes cannot have product dimension six

Write $P$ for the ratio field of $H_0$. The flag estimate from the ternary argument gives $\dim H_0G_0\ge3+2\dim_P(P G_0)$, after normalizing $H_0$. Thus $G_0$ lies in one $P$-line. Interchanging the roles shows the two ratio fields coincide. In particular, when taking fresh generic message cuts we may fix $P$ using $G_0$, which depends only on the locator cuts. All statements here are after extending constants.

If $P$ is proper, a $P$-line contains three dimensions of a generic $U_4$. It then contains at least two dimensions of the corresponding $U_3$ after one further generic cut. Such a line is unique, since two two-dimensional subspaces of a three-dimensional space intersect nontrivially. For each of the $r-3$ message cuts omit that cut and construct $H_0$ in the resulting $U_4$. All the resulting lines are the same by uniqueness. To see descent explicitly, use a $P$-basis for $k(t)$ after fixing the locator cuts and normalize one nonzero coordinate of the line to one. Every coordinate belongs to the rational function field omitting each cut in turn, since the kernel, spans and choice of a nonzero vector of $H_0$ are obtained by linear algebra over the remaining cut variables. Thus the line is defined without these cuts. Its intersection with $U$ has dimension at least $r-1$ since each generic cut costs one scalar condition until exhaustion. This contradicts the codimension-one exclusion.

We may therefore take $P=k(t)$. Neither of $H_0,G_0$ has normalized degree below four. Otherwise the binary-form observation above would give a pair $v,tv$ in the corresponding four-dimensional cut. The starting-point space before cuts would have codimension at most three, contradicting $\delta_Z(t)>3$.

Take bases $\mathbf h,\mathbf g$ of these two planes, as columns of three functions. Write the three independent relations as $C(\mathbf h)\mathbf g=0$, where $C$ is a three-by-three matrix of linear forms in three indeterminates. Its determinant vanishes identically, since it vanishes at $\mathbf h$ and that plane curve has degree at least four. Its generic rank is two. Indeed every nonzero row has at least two independent entries as linear forms, since a decomposable relation is impossible. The entries therefore have no common factor, so another proportional row over the fraction field would be a constant multiple. A nonzero two-by-two minor stays nonzero at $\mathbf h$ by the same plane degree argument.

Cross two independent rows and remove all common factors, giving a column $Q$ of forms of degree at most two with $Q(\mathbf h)$ proportional to $\mathbf g$. Its entries are linearly independent. If they have degree two, the cross product of any pair of rows is a **constant** multiple of $Q$ by coprimality and degree. Expressing the third row in terms of the first two over the fraction field, these cross products show both coefficients are constants, contradicting the independence of the relations. The entries of $Q$ must be independent linear forms. Thus $H_0$ and $G_0$ agree up to a common rational factor.

Finally fix $G_0$ and take generic message cuts. The space of scalar multipliers carrying $G_0$ into $U$ now has dimension at least $r-3$. Indeed it survives $r-4$ message cuts by the preceding proportionality, and each fresh cut imposes exactly one scalar zero until exhaustion. This contradicts the ternary obstruction. We have proved $R(4,3)=12$.

### Excluding the transpose as well

Suppose $R(3,4)=11$. The proved $R(4,3)=12$ gives $R(4,4)\ge14$ by the profile below. Thus $\kappa_{34}=1,\kappa_{35}=\kappa_{44}=2$. Both neighbouring steps are rank-one plateaus. The unique nonzero relation up to scale again has matrix rank two by the ternary obstruction. Write it as $u_1\otimes v_1+u_2\otimes v_2$. Then $\rho=u_1/u_2=-v_2/v_1$ is nonconstant. The two descents give $\delta_U(\rho)\le2$ and $\delta_V(\rho)\le3$. Indeed projection to either component gives the growth bound for any basis of the respective pair.

The [short pencil theorem](short-pencil-growth.md) rules out every such $\rho$ of degree at most three in the common parameter. Hence for $P=k(\rho)$ we have $q=[k(t):P]\ge4$. As before, growth at most two implies rank at most two over $P$ by restricting to a generic whole fibre. The message rank over $P$ is exactly two since the ratios generate $k(t)$. Separability holds since $\rho$ is a ratio of actual series elements in the cut, of height at most $D$ in the original variable. Extension of constants is allowed throughout.

**First case.** Suppose every $P$-line meets $V$ in codimension at least four. Repeat the fibre contraction on the current spaces $E,G$ of dimensions $i,j$, keeping a lower bound $b\le4$ on the codimension in $G$ of every intersection with a $P$-line. If $j>10$, a cut by one fresh fibre point preserves this lower bound, and a cut by two independent evaluations on the same fresh fibre leaves at least $b-1$. Indeed a line meeting the previous space in more than half its dimension is unique and loses at least one dimension, as proved in the first fibre contraction. Every other line misses at least six dimensions before cutting.

If $b>0$, $G$ has rank at least two on the new fibre. Choose two points where its evaluations are independent. If $E$ has rank one, all evaluations are proportional, so the image of a contraction at the first point costs both conditions on $G$. Otherwise $E$ has full rank two, and any pair of its evaluations is independent since the original $U$ separates the conjugates. Cut first at a third point, then at the first of the chosen pair. After the third-point cut both evaluations of the chosen pair on $E$ are proportional and nonzero. Thus the price starts at $\binom{i+j-1}i$ for $i\le2$, $j\le10$ or $b=0$, and elsewhere is bounded by
$$
 T(i,j,b)=\max\begin{cases}
 T(i-1,j,b)+T(i,j-2,b-1),\\
 T(i-2,j,b)+T(i,j-1,b)+T(i-1,j-2,b-1).
 \end{cases}
$$
The maximum of $T(r,135-r,4)$ over $62\le r\le72$ is $95067645057532223697405143635195663305<B$.

**Second case.** Suppose $W=V\cap Pv$ has codimension $1\le b\le3$. In the original variable the height of $\rho$ is at most $e/(m-b-1)<g$, by normalizing $W$ in $\rho$. Thus the ordinary two-dimensional row enlargements by $\rho$ work on **both** sides, applied separately. Their gains give
$$
 (r+1)M\le\binom{137}r,\qquad (s+1)M\le\binom{137}s.
$$
These require $66\le r\le68$. The inside labels in $W$ cost at most the sharper sum-133 bound $150469827954098399851709981857327777419$.

To count the remaining labels we give an interpolation argument in which the scalar denominators involve only the $b-1$ outside locator parameters. Normalize using one generic linear functional vanishing on $W$ and nonzero on all actual outside locators. One affine chart therefore covers every outside label. Write $L=v(x+e_0)$, where $x\in P$ varies in $m-b$ scalar coordinates and $e_0=e_0(\lambda)$ varies affinely in $b-1$ scalar coordinates and lies outside $P$. Write the message as $u(a+c w)$ with $a,c\in P$, choosing $u,uw$ as a basis from $U$ over $P$ for its rational span. Thus $P(w)=k(t)$ because the ratios generate that field. Set
$$
 Y=H(L)/(uv),\qquad Y=(a+cw)(x+e_0).
$$
The two operations of evaluating the linear map $H$ and dividing by the **fixed** factors $u,v$ are performed on the original variable. The second equality is required as the full equation for a label.

Choose a $P$-linear functional $\pi$ killing $1,w$ such that $\alpha=\pi(e_0),\ \beta=\pi(w e_0)$ are not both zero at any actual outside label. If $e_0$ and $we_0$ were both in $\langle1,w\rangle_P$, a nonzero coefficient of $w$ in $e_0$ would imply $w^2\in\langle1,w\rangle_P$, contrary to $q\ge4$. Thus the choice is possible by avoiding a finite union of proper subspaces. Put $d_0=\beta-\alpha w$. Choose two more fixed $P$-linear forms $l_1,l_2$ and put
$$
 \psi(z)=l_1(d_0)l_2(z)-l_2(d_0)l_1(z).
$$
They can be chosen so $\psi(d_0 e_0)\ne0$ at all actual outside labels, since $e_0\notin P$ and $d_0\ne0$ there. Applying $\pi,\psi$ to the full equation gives a two-by-two system in $a,c$. Its determinant is
$$
 \alpha\psi(w(x+e_0))-\beta\psi(x+e_0)=-\psi(d_0e_0),
$$
independent of $x$ and of degree at most three in $\lambda$. Both Cramer numerators have total degree at most three and degree at most two in $x$, since $\pi(Y)$ is affine linear, $\psi(Y)$ is affine linear in $x$ with an extra linear factor in $\lambda$, and the same bounds apply to the columns as appropriate.

Interpolate the pair $(a,c)$ in the $r$-dimensional message space using $r$ scalar evaluations, each of one component at a constant $\rho$-value. Such evaluations span the dual even after discarding any finite set of poles and determinant zeros of actual labels. On that open chart, the $r$ Cramer equations determine the message coordinates uniquely. Impose also the full equation $H(L)=fL$. As in the first chart proof the solutions are a finite disjoint union of open parts of affine spaces, with message coordinates fixed on each. Slice the locator coordinates by $k$ generic affine linear equations for each component dimension $0\le k\le m-1$.

Use shifted powers 52 on the $r$ message coordinates and 27 on the $m-b$ inside locator coordinates, leaving $\lambda$ unchanged. The projected equations have degree at most $55=\max(52+3,2\cdot27+1)$, the slicing equations degree at most 27 and the full equations degree at most 79. On the open take the projected equations first, then the slices, then the full equations as in the preceding chart proof. The first two sets have the expected dimension by interpolation, generic affine slicing in the locator coordinates and finiteness of the substitution. The resulting outside count is at most
$$
 \left\lfloor
 \frac{55^r\sum_{k=0}^{m-1}27^k79^{m-1-k}}{52^r27^{m-b}}
 \right\rfloor
 \le2280207383580213067568502445396394410.
$$
Added to the sharper sum-133 bound this is below $B$. Both cases contradict the overrun, proving $R(3,4)=12$.

### Every message pencil gains at least three dimensions

The transpose argument gives a stronger result independent of the locator growth. For **every** nonconstant $\rho$, $\dim(U+\rho U)\ge r+3$. Indeed if $\delta_U(\rho)\le2$ then a nonzero pair $u,\rho u\in U$ puts $\rho$ in $k(t)$ and bounds its height by $D$. The short pencil theorem again gives $q\ge4$. Use $62\le r\le72$ from the four-by-three test. The first case of the transpose proof works unchanged. In the second case the message enlargement alone restricts $r$ to $64,\ldots,68$. The outside count is unchanged as a function of $r,b$.

For this wider interval sharpen the inside count to
$$
 \min\left(150469827954098399851709981857327777419,
               \binom{133-b}{r-1}\right).
$$
Indeed for $W\subset Pv$ all locator cuts stay on the line. Generic message cuts down to dimension two preserve rank two over $P$. To see this, at any earlier dimension choose a nonzero $P$-linear dependence among a basis over constants. Applying the fresh point evaluation to the basis, while retaining the coefficients as rational functions in the independent parameter variable, does not kill that dependence vector. The new point is independent, so this follows by linear independence of the basis functions over constants, preserved after adjoining that parameter variable. Thus the evaluation hyperplane still maps onto the rational span. At dimension two multiplication against any scalar locator subspace on the line is injective, so every positive diagonal order vanishes. Pascal induction with that boundary gives $F(U,W)\le\binom{r-2+m-b}{r-1}$, as claimed. The maximum of the improved inside and outside costs added at each split is
$$
 151116104724472780777427150118930177568<B.
$$
This excludes growth two without any restriction on the original height. In particular $\kappa_{35}=1,\ \kappa_{45}=2$ is impossible. The plateau on the message side at $i=3,4$ would give a gain of at most $3-1=2$.

## Exact propagation

The [generic-root proof](secant-rank.md) gives the simultaneous floors
$$
 L(2,j)=j+\min(j,8),\qquad L(i,2)=i+\min(i,12)
$$
from $d-r+2\ge8,\ c-m+2\ge12$. Start at $L(i,j)=i+j-1$ elsewhere on each actual $r$ by $m$ rectangle, adding the indicated seeds. Raise toward the least profile increasing by at least one in each direction and at least the ceiling of each pair of adjacent axial neighbours' mean. These rules follow from positivity and concavity by using generic Lagrange bases on either side. The probe checks $L(i,j)\le ij$, the two unchanged pencil floors and the fixed point in every case.

Use the [pencil multiplicity bound](pp26-bundles.md) with eight residual roots to set the degree-$a$ majorant to $(j-8a)_+$ on row two. On column one use weight one at degree zero only. Elsewhere, use $w_0(i,j)=j,\ w_1(i,j)=ij-L(i,j)$ and in degrees $a\ge2$ use
$$
 w_a(i,j)=w_a(i-1,j)+w_{a-1}(i,j-1).
$$
Indeed evaluate one symmetric slot at a fresh point, costing one condition on the last slot in the image. In the kernel all symmetric slots belong to the shortened message space. Each child sees independent point sets. Orders $a\ge j$ vanish, as in the [graded calculation](pp26-sandwich.md). Summing these **majorants** over degrees gives
$$
 F(i,j)=F(i-1,j)+F(i,j-1)-L(i,j)+L(i-1,j)+1.
$$
No inequality between differences of actual ranks and differences of rank floors is needed. The probe checks both recurrences at each cell and compares the result to
$$
 \sum_{a=0}^9\binom{133-8a}{r-1}
 -
 \sum_{i=3}^r\sum_{j=2}^m
       (L(i,j)-L(i-1,j)-1)\binom{135-i-j}{r-i}.
$$
For the edge term first take the degree-zero pencil profile $j$, giving $\binom{133}{r-1}$ by Pascal. For each positive order the shifted row $(j-8a)_+$ has zero contribution on column one. The same calculation starts $8a$ columns later. The defect term counts paths from each charged cell. The Lean formula sums constant tails of rows using the hockey-stick identity. Terms with lower index greater than upper index vanish.

| Additional lower bounds | Largest count | Maximizing $r$ | Remaining $r$ by this test |
|---|---:|---:|---|
| none | 381139408127959994576915257514963384170 | 67 | 60–74 |
| $R(3,3)\ge9$ | 289661301575787650856223455891044407315 | 67 | 61–73 |
| $R(4,3)\ge12$ | 246413452675512470046284770939236626785 | 67 | 62–72 |
| $R(4,3),R(3,4)\ge12$ | 225574069702023862513151050866086619160 | 67 | 62–71 |
| $R(5,5)\ge22$ | 175369318505947579922841130463055561367 | 67 | 64–69 |
| $R(5,5)\ge23$ | 129189667602752608204275745688943347416 | 67 | none |
| $R(5,5)\ge22,\ R(5,3)\ge15$ | 152772334474804874410932324422610352216 | 67 | none |
| $R(5,5)\ge22,\ R(4,5)\ge20$ | 148769184416014610362970619411104392567 | 67 | none |
| $R(5,5)\ge21,\ R(4,5),R(5,4)\ge19$ | 148352499367414114174312217059403622997 | 67 | none |

The least additional one-unit condition, ordered by $i+j$ away from $(5,5)$ within the five-by-five rectangle with $R(5,5)\ge22$, is $R(5,3)\ge15$. The transpose and $R(4,4)\ge16$ leave caps above budget at the balanced split. The probe prints every surviving split cap for the three-by-three and four-by-three seeds.

**Eliminating rank 22.** If $R(5,5)=22$, then $\kappa_{55}=3$. The $R(5,3)\ge15$ test forces $\kappa_{53}\ge1$, hence $\kappa_{54}\ge2$ by the strict increase of a positive kernel. The two-sided bound gives
$$
 3\le(3-\kappa_{54})(3-\kappa_{45})\le 3-\kappa_{45}.
$$
Thus $R(4,5)=20$, contradicting the corresponding joint test. Higher ranks were already excluded by the $R(5,5)\ge23$ test. The last row gives the further condition at rank 21.

## Census using the strengthened pencil bounds

For the final test use the [shift count](shift-growth-budget.md), which gives $w=c-(m-1)\ge13$ and $k_0=d-r+1\ge7$. Thus the second pencil floor rises from 12 to 14. For the first pencil we claim $R(2,m)\ge m+9$. This is immediate by residual roots unless $k_0=7$. In that case [one extra unit of growth, §2](pp26-secantgain.md) applies with the same proof, extending the parameter range in its statement. Here are the numerical hypotheses and the contradiction explicitly. The shortened message series used there has dimension $i=k_0+2=9$ and degree $l=2k_0+1=15$. Its Lagrange basis sections have $l$ jointly generic residual roots since $l\le r-1$, and the first jets there are independent on $V$ since $2l\le m$. Also $c\ge2l-1$. Thus equality at $m+8$ would force coincident contracted annihilators and the commuting-operator gluing of that proof, giving $R(9,m)\le m+15$. But $R(9,2)=18$ by the opposite pencil, giving $R(9,m)\ge m+16$. Concavity and positive growth starting from $R(2,1)=2$ now give $R(2,j)\ge j+\min(j,9)$. This improves the order-one weight only. The actual pencil multiplicity bound continues to use eight roots. Equivalently subtract $\binom{124}{r-2}$ from the original edge term, by first exit at each row-two column $j\ge9$.

There are only six free nullities left on the five-by-five square. The entries in each string below are
$$
       \kappa_{35},\quad\kappa_{44},\quad\kappa_{45},\quad
       \kappa_{53},\quad\kappa_{54},\quad\kappa_{55}
$$
in that order. The other entries are zero. The probe takes the Cartesian product of the six ranges from zero to the simultaneous nullity ceilings. It tests convexity and both mixed inequalities inside the square. There are 148 candidates at that stage. For each candidate with $\kappa_{55}\ge4$ it fixes the entire square as rank seeds, propagates the stronger floors on each actual rectangle, rejects any rank forced above its specified value and tests the resulting path price against $B$. Sixteen strings and 84 pairs of a string and a dimension pass the numerical tests. The unrestricted message pencil result removes the four strings beginning with 102, leaving **12 strings and 67 pairs**. These are necessary conditions. No realization by polynomial series or lists is asserted.

| Nullities | Remaining $r$ | Nullities | Remaining $r$ |
|---|---:|---|---:|
| 001124 | 66–68 | 013036 | 64–69 |
| 002025 | 66–68 | 013136 | 64–70 |
| 002125 | 65–69 | 113025 | 64–69 |
| 012024 | 67 | 113036 | 64–70 |
| 012025 | 65–69 | 113136 | 63–70 |
| 012135 | 64–70 | 124147 | 63–71 |

This eliminates $r=62$ and leaves only 124147 at $r=71$. In particular $R(4,4)=15$ remains to be excluded at this stage of the census. The strings 012024 and 012025 force a common $\rho$ with $\delta_U(\rho),\delta_V(\rho)\le3$. Indeed the unique relation at $(4,4)$ has a rank-one plateau in each direction, and any three independent components would violate the ternary obstruction. Its two component ratios therefore give a common pencil as in the transpose argument. Here the message rank over the pencil field can be three, so the two-dimensional projected system alone does not finish these strings.

## The three-by-five product has full rank

The joint floor in the census already confines $r$ to $63,\ldots,71$, hence $64\le m\le72$. We use that interval in this section.

**Uniform rank over proper subfields.** If $P\subset k(t)$ has index at least three, then $\dim_P PU\ge3$. Rank one is impossible by the ratio field. In rank two the transpose proof still applies. It used only three distinct points of a generic fibre, and the chart requires only $w^2\notin\langle1,w\rangle_P$, where $1,w$ normalize the two basis elements. Using the improved inside count for every $63\le r\le71$ gives a maximum of $152257642750528000419283131499524855660<B$ without needing the plane test. Generic shortening preserves the rational rank until the constant dimension reaches that rank, by the dependence argument for the improved inside count. In particular $U_3$ cannot satisfy a relation over any such field **fixed before its cuts**.

For clarity, even a purely inseparable part cannot cause an exception in the uniform rank statement. If $k(t)/P$ is inseparable then $P\subset k(t^p)$ in characteristic $p$ by the derivative criterion applied to a Lüroth generator. All the normalized polynomials in $U$ have degree below $p$, so a basis independent over constants stays independent over $k(t^p)$ by the power basis. Only the separable case could have rank two.

Suppose $\kappa_{35}=1$, the only positive possibility. The nine-root and fourteen-root profile with the two full rectangular seeds gives $R(3,6)\ge16$. Thus $\kappa_{36}=2$, since $\kappa_{35}>0$. The plateau gives a nonzero three-component syzygy direction on $U_3$, independent of locator cuts, with component span $J$ and a space $A_0$ of $m-4$ multipliers satisfying $A_0J\subset V$. Normalize $1\in J$. Let $P$ be its ratio field. Every nonconstant ratio of two components or their linear combinations has locator growth at most four and therefore degree at least four by the short pencil theorem.

### Three independent components

Suppose $\dim J=3$. The flag estimate above gives $\dim_P PA_0\le2$. If it is two, the product exhausts $V$ and equality holds in both scalar flag estimates. One of the two coordinate quotient spaces has dimension at least $(m-4)/2\ge30$ and growth just two under $J$. The product estimate at power two gives $\dim J^2\le5$ since $(a+2)^2<a(a+5)$ for $a>4$. Thus $J$ is a conic in its own parameter $\sigma$. We have $V=A_0\langle1,\sigma,\sigma^2\rangle$ up to constant rational factors, with total growth four in two shifts. The third increment is at most two by concavity. Consequently $\delta_V(\sigma)\le2$. By [field rigidity, §5](pp26-fieldrigidity.md) this fixes $P=k(\sigma)$ independently of the cuts and its index is at least four. The syzygy among the three messages contradicts the uniform rank statement.

If $\dim_P PA_0=1$ and $P=k(t)$, normalize $J$ as a plane series. Here growth is at most four rather than three. A separate argument avoiding this case is supplied below by the quartic pencil test. If $P$ is proper, $A_0J$ lies in one $P$-line of dimension at least $m-2$ over constants. Its growth over $A_0$ is at most three. The power-five estimate gives plane degree at most three in the ratio parameter of $P$, since $m-4\ge60$. Thus $J$ contains a pair realizing a generator of $P$, of degree at least four in $t$.

In this last case we need not assume uniqueness of $P$. Take 29 independent copies of the generic message cuts, obtaining fields $P_i$ and locator spaces on $P_i$-lines of codimension at most two in $V$. Work over common extended constants. For each $j\le29$ their first $j$ spaces intersect in dimension at least $m-2j\ge6$. Ratios of this intersection lie in $F_j=\bigcap_{i\le j}P_i$. Hence $[k(t):F_j]\le e$, using a ratio of two independent locators of original degree at most $e$. We must have $F_j=F_{j-1}$ at some step, starting from $F_0=k(t)$, since $2^{29}>e$. Choose a nonconstant ratio $z$ from the intersection of the first $j-1$ locator spaces, before adjoining the fresh cuts. Then $z\in F_{j-1}=F_j\subset P_j$. The field $P_j$ is one of the finitely many intermediate fields above the fixed $k(z)$. Indeed finite separable extensions of rational function fields over algebraically closed constants acquire no new intermediate fields under constant extension. Take the finite normal closure. It remains a field of the same degree after extension, since an irreducible curve over algebraically closed constants is geometrically irreducible. Its finite Galois group, hence its intermediate fields, stay unchanged. Thus the syzygy contradicts uniform rank over each candidate $P_j$.

### Two quartic pencils

For any two functions $\rho,\tau$ with locator growth at most four, put $F=k(\rho)$. The rank over $F$ of $V$ is at most four. The chain of $v\in V$ with $v,\tau v,\ldots,\tau^4v\in V$ has dimension at least $m-16>0$, by the [chain inequality](pp26-fiberrank.md). Hence $[F(\tau):F]\le4$. If together they generate $k(t)$, then both have degree exactly four by the short pencil theorem and the same argument in reverse order. In this case both fibre ranks of $V$ are four, since the first four powers times the chosen nonzero vector are independent over the other field.

We show this last case is impossible. Let $P_1,P_2$ be the two binary pencils in $t$ of degree four. Write $G=P_1^{10}P_2^3$, of degree 52. It is base-point-free and birational. It has dimension 44, since $1,\tau,\tau^2,\tau^3$ are independent over $k(\rho)$ and each is multiplied by eleven powers of $\rho$. In particular it misses nine dimensions in the full series.

For a generic member $D_i$ of either pencil the four fibre evaluations on $V$ are independent. Consequently if a member of $V$ is divisible by $D_i$, replacing that factor by any other member of that pencil keeps it in $V$. Indeed the codimension of permissible starting points for the ratio equals the growth, at most four, and divisibility is necessary by coprimality. Take $D_0$ the product of ten such factors from the first pencil and three from the second. Put
$$
 W=\{w\in S_{c-52}:D_0w\in V\}.
$$
It has dimension at least $m-52\ge12$ and $WG\subset V$ by successive replacements. Moreover $W$ contains a multiple of each pencil. Impose one extra denominator factor from that pencil, at cost at most four, and apply the same replacement. Thus $W$ is birational after removing any common factor.

Take a generic section $g$ of $G$. Its 52 roots are distinct and any 43 are jointly generic over a field of definition of $W$ by the [generic-root lemma](secant-rank.md). Evaluation of $G$ there has rank 43 with any 43 independent. The products $WG$ separate all 52 points. For a specified root make a section of $G$ vanish on 42 other roots and be nonzero there, and use a section of $W$ to kill the remaining nine while staying nonzero there. Hence
$$
 m\ge\dim WG\ge52+\dim W\ge m
$$
by counting also $gW$ in the kernel. Thus $WG=V$, so $W$ has no base point.

Reverse the argument with a generic section of $W$, of degree $e_0=c-52$. Its $e_0$ roots are simple, and any ten are jointly generic. The span $G$ evaluates there with rank at least $\min(e_0,53)-9$ by codimension. Including the 44-dimensional kernel contribution gives $m\ge44+\min(e_0,53)-9$, hence $e_0\le53$ since $m\le72$. At a chosen root start an evaluation basis for $G$ with that root, possible by base-point-freeness. Choose a section supported only there on the basis. There are at most nine other roots outside the basis, and $W$ can kill those while remaining nonzero at the chosen root. Thus $m\ge44+e_0=c-8$, contrary to $c\ge m+12$. This proves that no two such small-growth functions generate $k(t)$.

### Fixing a proper field

Fix one function $\rho$ of locator growth at most four from one instance. For fresh message cuts, every ratio $\tau$ from the new $J$ lies in one of the finitely many proper intermediate fields between $k(\rho)$ and $k(t)$ by the quartic test. Fix a denominator among the nonzero components. Their normalized linear span lies in one such field, since a vector space over an infinite field cannot be covered by a finite union of proper subspaces. This argument uses the same persistence of finite separable intermediate fields as above. It rules out $P=k(t)$ in the three-component argument. If any of the fixed candidate fields carrying the syzygy has index at least three, uniform rank rules it out as well.

### Two independent components in a quadratic subfield

It remains that the three-dimensional generic cut $U_3$ contains a pair on one $P_*$-line for a fixed field $P_*$ of index two. Since there are only finitely many candidates, one may work with generic cuts and the same $P_*$ throughout. Existence of such a pair is a rank condition. Three vectors of rank two over $P_*$ have a pair of independent constant combinations proportional over $P_*$ exactly when the three pairwise determinants are linearly dependent over constants. Indeed a nonzero bivector in dimension three is decomposable. This also proves persistence under replacing a cut by a fresh generic cut.

Use a generic $U_4$ and consider in its dual projective three-space the lines joining the two evaluations on each generic $P_*$-fibre. The evaluations are independent by preservation of rational rank. After projection from the evaluation at another generic point $x$ we see precisely the evaluations of the cut $U_3$. The projected lines are concurrent, since the two independent sections on a single $P_*$-line give proportional values on each fibre and the annihilator of their span in the dual projective plane is one point.

If the original lines meet pairwise, they cannot be coplanar by nondegeneracy. They are therefore concurrent. Their common point annihilates a three-dimensional subspace of $U_4$ whose evaluations have rank one on a generic fibre. This gives a $P_*$-line containing three dimensions of $U_4$, which descends to the excluded codimension-one line in $U$ as in the two-plane proof.

Otherwise choose three pairwise skew members. For each generic $x$, the inverse image of the projected common point is a line through the evaluation at $x$ meeting every generic member. These transversals vary since the evaluations span four dimensions. The same graph argument as in the four-by-four proof puts all the fibre lines in the form of graphs of $\lambda$ times the identity in a fixed decomposition. Here $\lambda$ is a nonconstant rational function in $P_*$ since the joins are defined over that field. Thus the basis functions of $U_4$ can be taken to be
$$
              d_1,d_2,\lambda d_1,\lambda d_2 .
$$
The cut at $x$ contains a pair $v,\lambda v$, by choosing $0\ne v\in\langle d_1,d_2\rangle$ vanishing there. This pair spans the unique two-dimensional subspace of $U_3$ on a $P_*$-line, by the intersection argument used before. Therefore the reduced pencil of the pair is independent of $x$. Here the reduced pencil means the binary two-space obtained by dividing the common factor out of any basis of the pair. Its normalized Plücker coordinates can be computed over the cut field by taking the kernel of the determinant relation, followed by polynomial gcd. In particular the argument applies separately to every omitted cut, so this pencil descends away from all message cuts. A fixed generator of its ratios consequently has $\delta_U\le2$, since its starting-point space survives $r-3$ fresh cuts. This contradicts the unrestricted growth bound.

This proves $\kappa_{35}=0$, or $R(3,5)=15$.


## Final degree test

Use the [five-site omission bound](five-site-omissions.md) $k_0+w\ge24$ together with
$$
 \binom{140+k_0}s>B\binom{s+3}3 .
$$
The latter is the first growth test with the full message degree allowance. For $k_0=7,8,9,10,11$ use first pencil floor $k_0+2$ and second floor $\max(14,25-k_0)$. Indeed the same secant argument used at seven applies through eleven. We have $w\ge k_0+1$, $2k_0+1\le23\le r-1$, $2(2k_0+1)\le46\le m$, and $c\ge2(2k_0+1)-1$. Keep multiplicity $k_0+1$ with the extra unit at order one only. The last case also bounds every $k_0\ge12$ by residual roots alone, using the conservative multiplicity 12 and the same two pencil floors.

Replaying the actual rectangles for the eight remaining strings after $R(3,5)=15$ gives **six strings and 24 pairs of a string and a dimension**. The code prints the surviving degree classes as well.

| Nullities in the same order | Remaining $r$ |
|---|---:|
| 001124 | 67 |
| 002125 | 66–68 |
| 012025 | 67 |
| 012135 | 64–69 |
| 013036 | 64–69 |
| 013136 | 64–70 |

Thus $r=64$ requires $k_0=7$ except possibly in 013136, and $r=70$ requires 013136. Four of the remaining strings have $R(4,4)=15$.

## Four more exclusions

### The second-order term in 001124 and 002125

These strings have $\kappa_{53}=1,\ \kappa_{54}=2$. Thus the rank-one plateau supplies a direction on $U_5$ with $m-2$ multipliers in $V$ and growth at most two on $V$ for every nonconstant ratio of its coordinates. As in the three-by-three step the coordinates span exactly two dimensions and give a single pencil field $P=k(\rho)$. Fix its generator before the locator cuts. Both $K_{53}$ and $K_{54}$ have the same rational direction. Its nonconstant component ratio can be taken to be the fixed $\rho$, by a constant change of basis of the two-dimensional component span.

Write $V^{[a]}=\{v:v,\rho v,\ldots,\rho^a v\in V\}$. Then $\dim V^{[1]}=m-2$, since $V$ has rank two over $P$. Also $\dim V^{[2]}\le m-4$. Indeed $V^{[1]}$ still has rank two over $P$ by the 42-dimensional line bound. Its growth by $\rho$ is therefore at least two, and taking its own starting-point space gives $V^{[2]}$. In a generic $V_4$ there can consequently be no nonzero chain through the second power, since its $m-4$ independent cuts impose those same scalar zeros on $V^{[2]}$.

Now $W_2(U_5,V_4)=0$. Every first-slot contraction is in $K_{54}$ and thus in the fixed direction over the rational function field in the locator variable. By symmetry the tensor over that field is a scalar multiple of the tensor square of the direction. In the basis with component ratio $\rho$, any nonzero such tensor would put $v,\rho v,\rho^2 v$ in $V_4$ for some $v\ne0$, which we just excluded.

The generic first pencil argument in the **opposite** direction also strengthens. By the lower height bound of field rigidity, $\deg_t\rho\ge4$. Repeated multiplication gives a nonzero chain in $V$ through order $\lfloor(m-1)/2\rfloor$, at cost at most two dimensions per step. Therefore $c\ge4\lfloor(m-1)/2\rfloor$ by clearing the coprime numerator and denominator in this parameter. For the remaining splits $w\ge60$, so use the conservative second pencil floor 60. In the degree recurrence $w_2(5,4)$ had been one because $w_2(4,4)=0$ and $\kappa_{53}=1$. Set that term to zero, removing exactly $\binom{126}{r-5}$ paths from the total. Higher steps propagate the saving by Pascal, since its order always stays at least two and below the column index. The maxima over the remaining splits and degree classes are
$$
 147881834979647667086487734341922570811,\qquad
 153916769415409073792914758994969792411,
$$
respectively, both below $B$.

### The degree obstruction for 012025

This string required $r=67,\ k_0=8$. Its rank-one plateau on the message side from $\kappa_{44}=1$ to $\kappa_{54}=2$ gives a nonconstant $\rho$ with $\delta_U(\rho)\le3$. The [short pencil theorem](short-pencil-growth.md) forces $\deg_t\rho\ge4$. The chain through order $\lfloor(r-1)/3\rfloor=22$ requires $d\ge88$, contrary to $d=74$.

### Extending the proper-field line exclusion to codimension two

For $64\le r\le70$, even a codimension-two subspace of $U$ cannot lie on a line over a proper nonconstant $P$. In the first branch of the previous line exclusion, assume each $P$-line misses at least eight locator dimensions. Use the same proof with eight whole fibres, filtering by the number of slots in a fixed two-dimensional complement. At $b$ such slots the leading coefficient now has $b+1$ possible multiplicity patterns, one for each monomial of degree $b$ in two variables. Summing over $b$ through $m-1-a$ gives
$$
 M\le \sum_{a=0}^{m-1}\binom{r+a-4}a
 (m-a-\min(a,8))_+\binom{m-a+1}2
 \le102648954184670236845469855346194324732<B .
$$

If a $P$-line misses $1\le b\le7$ locator dimensions, keep two outside message coordinates in place of $\eta$. The same projected chart proof now has $r-2$ interpolated message coordinates and $m+1$ remaining variables. The products of either outside parameter with $L$ still have degree at most eight after the seventh-power substitutions. The outside count is therefore at most
$$
 \left\lfloor\frac{b(m+2)8^{r-2}14^{m+1}}{7^{m-b+r-2}}\right\rfloor
 \le54810734339496121167175600088342712<B-C_{133}.
$$

It follows that if $A_0J\subset U$ with $\dim J=3,\ \dim A_0=r-4$, the ratio field $P$ of $J$ must be the full $k(t)$. Indeed the flag argument gives $P$-rank one or two on $A_0$. In rank one a proper $P$ gives a line containing at least $r-2$ dimensions of $U$. In rank two the equality argument for the three independent components above, with $U$ in place of $V$, gives a conic and $\delta_U\le2$, already excluded.

### The three-dimensional kernel in 012135

The relevant nullities are
$$
 \kappa_{44}=1,\quad\kappa_{45}=2,\quad\kappa_{53}=1,\quad
 \kappa_{54}=3,\quad\kappa_{55}=5,\quad\kappa_{64}=5 .
$$
Here the last equality follows by convexity and the pencil profile, which gives $R(6,4)\ge19$. The generator at $(4,4)$ has matrix rank two. Its plateau toward $(4,5)$ gives $m-3$ multipliers on $V$, so any three independent components would violate the ternary obstruction.

Use $T=K_{54}$. Its two rational spans have dimension two and descend separately by the two rank-two plateaus.

Cutting $U_5$ at a fresh point $x$ gives the rank-two generator of $K_{44}$. Its first-slot image is a projective line $B_x$ in $U_5$, contained in the evaluation hyperplane at $x$. It meets the projective line of evaluations of $T$ at every generic locator point $y$. Thus the earlier argument applies in projective four-space with one modification. If two generic evaluation lines are skew, every $B_x$ lies in their common projective three-space. No point lies in every $B_x$ since their containing evaluation hyperplanes have empty common intersection. Every further generic evaluation line must then lie in that same three-space, since otherwise its single possible intersection point there would lie on all $B_x$. The graph argument again gives even dimension, impossible. The pairwise meeting case gives a fixed three-dimensional $H_0\subset U_5$ containing all first-slot images, independent of the locator cuts.

In fact the ratio field $P$ of $H_0$ is proper. For generic $x$ the line $B_x$ is the two-dimensional subspace of $H_0$ vanishing at $x$. Its ratios have growth at most three on $V$ by the $(4,4)$ plateau. Fix one such nonconstant ratio $\rho$. Its degree is at least four by the short pencil theorem. Every other such ratio $\tau$ lies in a proper intermediate field above $k(\rho)$, since $\dim_{k(\rho)} k(\rho)V\le3$ and the chain through order three of $\tau$ has a nonzero member. There are only finitely many intermediate fields. Thus for a generic $x$ the ratios of $B_x$ land in one fixed proper field, also for independent generic choices of $x$. Explicitly the pair can be chosen rationally in $x$ by evaluation on $H_0$, and membership in a fixed intermediate field is tested by vanishing of rational coordinates in a field basis. Two such planes in the three-space $H_0$ have a common nonzero vector and span $H_0$. Hence the ratios of all of $H_0$ belong to this proper field.

The generator of $K_{53}$ cannot have matrix rank three. Otherwise its first-slot image would equal $H_0$. The plateau $\kappa_{53}=1,\kappa_{63}=2$ would then give $r-4$ multipliers for a three-space proportional to $H_0$ into $U$, contradicting the preceding proper-field result. Here $\kappa_{63}=2$ follows from the symmetric pencil profile and positivity. Thus the generator has rank two. The moving-line argument on $V_4$ now gives a fixed three-dimensional $G_0$ independent of the message cuts. As for $(4,4)$, the product $H_0G_0$ has dimension six and the two ratio fields coincide.

If $[k(t):P]\ge3$, fix $P$ from $G_0$ before the message cuts. The $P$-line containing $H_0$ gives at least two dimensions of intersection with a further cut $U_4$. This line is unique. Two such distinct lines would give two disjoint two-spaces exhausting $U_4$, which has rational rank at least three over $P$. Omitting each cut defining $U_4$ in turn, the same field-intersection descent as above gives a $P$-line meeting $U$ in at least $r-2$ dimensions, impossible.

Finally suppose $[k(t):P]=2$. Fix $P$ from $H_0$ before the locator cuts. The plane series $G_0$ in its own parameter has degree at least four. Otherwise it contains a pair realizing a generator of $P$, so the fresh locator cuts to $V_4$ show that a fixed degree-two rational function has locator growth at most three, contrary to the short pencil theorem. Now the three-by-three matrix argument above, applied on the $G_0$ side, shows $H_0$ proportional to $G_0$. Only the degree of the plane used for the matrix entries needs to be at least four. Fixing $H_0$ before the locator cuts would give $m-3$ multipliers carrying it into $V$, contradicting the ternary obstruction. This eliminates 012135.

The remaining strings are **013036** and **013136**, with respective intervals $64\le r\le69$ and $64\le r\le70$. In both, $R(4,4)=15,\ R(4,5)=R(5,4)=17,\ R(5,5)=19$. They differ only at $R(5,3)$, which is 15 and 14 respectively. Neither is claimed realizable.

## The concurrent case at five by five

The following argument applies to **either** 013036 or 013136. It uses only
$$
 \kappa_{44}=1,\quad \kappa_{45}=\kappa_{54}=3,\quad \kappa_{55}=6 .
$$
The pencil profile gives $\kappa_{64}\le5,\ \kappa_{65}\le9$. Both are equalities by convexity, so there are two plateaus on the message side.

Fix $V_5$. Evaluate $K_{55}$ in the message variable $x$, keeping the five locator coordinates as a vector. The rational span $S(x)$ of these vectors has dimension three over $k(x)$ and is independent of all message cuts, by plateau descent. Its annihilator is a projective line in $\mathbb P(V_5^*)$ containing the evaluation at $x$. Here we rule out **concurrency**, meaning one point belongs to all these lines. Equivalently a four-space $H_5\subset V_5$ contains all the rational three-spaces $S(x)$ after extension of scalars. Such a hyperplane would be unique, as a fixed three-space cannot lie in the evaluation kernel for every $x$. It is determined over the locator cut constants by taking the span, equivalently the coefficient span after clearing denominators.

### Two consequences of the plateaus

By descent the space $T=S\cap U^5$ has dimension $6+3(r-5)=3r-9$. Since $T$ consists of syzygies in $U\otimes H_5$,
$$
                         \dim UH_5\le r+9 .
$$
On cutting $V_5$ at a fresh $y$, the two-dimensional rational span from $K_{54}$ is contained in $S$. Its own descent gives a subspace of $T$ of dimension $3+2(r-5)=2r-7$ with locator slot vanishing at $y$. Take two independent such points. The two subspaces intersect in dimension at least $2(2r-7)-(3r-9)=r-5$. This gives that many syzygies on the pencil obtained by cutting $H_5$ at those two points. Thus for its ratio $\rho$,
$$
                            \delta_U(\rho)\le5 .
$$
The intersection uses the common $T$ before the message cuts. It does not assume that the descent of an arbitrary shortened syzygy is unique.

### Gluing a hyperplane before all the locator cuts

Omit one locator cut, working in a fixed $V_6$. For two generic points $y_1,y_2$ the four-spaces $H_5(y_i)$ in the respective $V_5(y_i)$ have intersection of dimension at least three. Indeed the locator support of the kernel $K_{54}$ for the double cut belongs to both, by inclusion in both copies of $K_{55}$. Its evaluation in the message variable has rational rank two. Its locator support over the constants must therefore have dimension at least three, since no fixed two-space can vanish on every evaluation. This comparison takes place over a common field containing the same generic message cuts for both copies.

The two four-spaces are distinct by their moving zeros. Their sum is a five-space $H_6$ carrying every generic member of the family. Indeed an additional member outside the sum would meet the sum in at most three dimensions, and hence its intersections with the original two would have to coincide with their common three-space. A further generic member cannot contain such a fixed nonzero space since it vanishes at a fresh point. These incidence statements are tested on rational bases in the cuts. The span is defined independently of the omitted point by taking coefficients after clearing denominators. Thus $H_5(y)$ is exactly the generic point cut of $H_6$.

Continue inductively. Given $H_j$ of dimension $j-1$ in a generic $V_j$, for $j\ge6$, two such spaces inside $V_{j+1}$ meet in at least $j-2$ dimensions because both contain $H_{j-1}$ for the double cut. Here the construction is symmetric in all earlier cuts, since it takes the span over one further independent point. The identical argument gives a hyperplane $H_{j+1}$ cutting to $H_j$. Consequently there is a hyperplane $W=H_m$ in $V$ whose generic cut is $H_5$.

Let $P=k(z)$ be the ratio field of $H_5$, $b=[k(t):P]$, and $E$ its normalized degree in $z$. The ratio field of $W$ is also $P$, and its normalized degree in $z$ is $E+m-5$. Indeed in the ratio parameter of $W$ each generic point cut down to four dimensions preserves birationality by the secant lemma and lowers degree by one. Here $bE\le c$ so all the fields involved are separable. In $z$ the pencil has degree $l=E-2$ by the secant lemma. On a generic $\rho$-fibre the $l$ values of $z$ are jointly generic over the constants defining $U,W$ in tuples of size at most $m-2$. Indeed the pencil is obtained from $W$ by $m-3$ generic cuts. Selecting a generic section of it gives a generic section of $W$ since the cuts are algebraic over the section. Its residual roots in $z$ have the stated property by the generic-root lemma. The use of $W$ here is important because $H_5$ alone would only guarantee triples.

### A bound on the normalized degree

If $b\ge3$, the rational rank of $U$ over $P$ is at least three by uniform rank. Multiplying by $H_5$ adds at least three dimensions per flag quotient, so the rank is exactly three and all three quotients have growth three. Some scalar quotient of dimension $a\ge r/3$ has this growth. The minimizing expansion estimate yields
$$
 \dim H_5^2-1\le a((1+3/a)^2-1)<7.
$$
A birational four-space of degree at least four has square of dimension at least eight. On four distinct roots of a generic section, any three evaluations are independent. Products separate the four by killing two other roots with one factor and the third with another. There are also four dimensions in the kernel from the chosen section. Thus $E=3$ and $H_5$ is a complete cubic in $z$, up to a fixed factor.

If $b=2$, then $l\le2$. Otherwise the first three generic whole $z$-fibres would give rank at least six on $U$. The first has rank two. A unit second or third increment would give a $P$-line of codimension one or two by unit-increment descent, both already excluded. These three fibres lie in one $\rho$-fibre, contrary to $\delta_U(\rho)\le5$. Hence $E\le4$ in this case.

Finally suppose $b=1$. If $l>5$ then six jointly generic residual roots lie in one $\rho$-fibre. Their evaluations on $U$ are independent, again contradicting $\delta_U(\rho)\le5$. Thus $E\le7$.

### The contradiction on the locator side

If $b\ge3$, then $E=3$ so $W$ is complete of degree $m-2$ in $z$. Adjoining the single outside vector gives $\delta_V(z)\le2$, contrary to the 42-dimensional line bound. For $b=2$ the degree of $W$ in $z$ is at most $m-1$, hence $\delta_V(z)\le3$, impossible by the short pencil theorem.

For $b=1$ the degree of $W$ is at most $m+2$ and
$$
                        \dim VS_3\le(m+2)+4+4=m+10 .
$$
Here $S_3$ is the complete cubic system in $t$. The degree-three locator enlargement preserves all crossings since $3h<g$. Subspace separation gives $M\binom{r+3}3\le\binom{144}r$, impossible for $64\le r\le70$. This finishes the concurrent case.

The [nonconcurrent proof](mixed-five-nonconcurrent.md) excludes the complementary case at the same two patterns. Together these results exclude combined dimension 134 under the stated hypotheses.

## Controls and proof boundary

A degree-only proof would fail badly. Take the cuspidal spaces $\langle1,X^{b+1},\ldots,X^{m+b-1}\rangle$ with dimensions 67 and 68, respectively, and $b=7,11$. After cutting to five dimensions, each contains the cut vanisher times $X^{b+1}$ times all polynomials of degree below four. Their sixteen products span seven dimensions. Thus the rank is at most sixteen, attained in the probe. The [nodal controls](pp26-castelnuovo.md) reproduce $R(3,3)=8,\ R(3,4)=9$ at specified cuts of the earlier parents. A small actual list over $\mathbb F_{97}$ checks the common-word identity independently. On the order-16 grid use $y=x^6-1/x$ with product-one seven-subsets. The 715 different messages have dimensions $r=6,m=9$ and the indicated specialized five-by-five rank is ten. None of these controls meets all the production hypotheses.

~~~sh
python3 -B scripts/probes/probe_mixed_five_cuts.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/MixedFiveCuts.lean
~~~

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/MixedFiveCuts.lean) checks all sufficient numerical path implications, the intervals under the three-by-three, four-by-three and strengthened joint seeds, the line and weighted chart counts, the ternary growth comparisons, the quartic product and field-intersection arithmetic, the conditional rank-22 contradiction and the local contraction, plateau and line arithmetic. It also verifies the intersection bound for the two descended subspaces in the concurrent case, the growth comparison for the four-space and the cubic enlargement price. The [probe](../../../scripts/probes/probe_mixed_five_cuts.py) checks the profiles, recurrences, fibre calculation, final $64\le r\le70$ test and finite controls. The geometry, the identification of the profiles with their compressed charges and the application to lists are written arguments.
