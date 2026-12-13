# Using the discriminant of the third-derivative coefficient

At $n=2^{30}, k=2^{29}$, for every prime $p$ at least the BLS12-381
scalar prime, every injective grid and every positive interleaving width,
**342,360,224 errors are safe** for Grand MCA at tolerance $2^{-128}$.
The written lower bound on first failure rises from
[342,275,874](mca-paired-removal.md) to **342,360,225**. This leaves a gap to
the known examples. Only selected parts of this argument have Lean proofs.

## 1. Why another polynomial is available

A message hitting a received line gives contact at the marked sites.
The hard case in [the previous division argument](mca-pooled-degrees.md)
is a differential equation linear in the third derivative. The coefficient
of that derivative, called the separant, has to specialize with unexpectedly
many roots whenever the contact is large. Its *distinct* factors then
consume discriminant degree across the entire grid. Its *repeated* factors
consume degree along each message separately. Keeping these two accounts
separate lets us change the interpolation order locally. In particular
the coefficient pricing the whole grid can be chosen independently of
the number of hits. This also explains why applying a discriminant directly
to the equation in its highest derivative would miss the gain. That
equation has degree one in this variable.

Put $D=k-1$, $A=731381600$, $\gamma=A-D$. Use the
[bad labels](grand-challenge-theory.md) of a fixed received pair.
Retain one witness per distinct bad label, keeping its original nonjoint
support and marking $A$ hits inside the support. As in
[mixed orders](mca-mixed-orders.md), project simultaneously to width one.
Each original support excludes a proper linear subspace of projections.
At most $p$ such subspaces cannot cover the nonzero vectors, by counting.
Use the full projected supports whenever a joint explanation is at issue.

Write $X$ for the site variable, $Z$ for the label and $Y_i$ for the
divided jets of a message, $0\le i\le3$. At $y$ use $T=X-y$ and
$$
 Y_0=L_y(Z)+Tv-T^2w_2+T^3C-T^4E,\quad
 (Y_1,Y_2,Y_3)=(v,w_2,C).
$$
Here $L_y$ is the received line and $\nu_y$ denotes $T$-order with the
chart variables free. For exponents $(c,u,i,j,\ell)$ on $Z$ and the
four jets put $x=i+j+\ell$, $t=u+x$, $I=i+2j+3\ell$. Use the caps
$$
 (c+t,t,I,\ell,j+2\ell,j+\ell,2j+3\ell,t+x)
 \le (H,V,W,L,U,K_0,M_0,F).
$$
Omitted bounds are infinite. The first three actual maxima are $(h,d,w)$.
Write $\Delta$ for maximum degree in $X$ plus $Dt$ taken termwise.
Work with primitive representatives over $\mathbb F_p[X]$.

Apply [pooled degrees §2](mca-pooled-degrees.md#2-the-primary-equation-and-successive-divisions)
with the following rows. Dividing the jets by unit factorials preserves the ranks.
The last column already deducts the largest applicable division loss.

| Round | $(m,H,V,W,L)$ | Extra caps | Lower corners | Net dimension at least |
|---|---|---|---|---:|
| Primary | $(68,2100,92,38,10)$ | $(21,18,35,116)$ | none | 966238064949658 |
| Bridge | $(84,2250,114,46,12)$ | $(26,22,43,143)$ | $(1401,1,3),(60,60,3),(6,6,17)$ | 1965540355529598 |
| Early | $(170,5100,231,94,23)$ | | $(661,1,3),(26,26,3),(3,3,9)$ | 444126288721377 |
| Middle | $(1400,400000,1907,784,196)$ | | $(2,2,5),(14,14,3)$ | 933775345555202849680410 |
| Last | $(6000,30000000,8173,3360,840)$ | | $(8,8,4),(12,12,3)$ | 109489659759595673136245162554 |

In detail $V=\lfloor(mA-1)/D\rfloor$. From $mAN-DJ-nR(m)$, where $N$
counts the monomials, $J$ sums their $t$ and $R$ is local image dimension,
deduct $\gamma$ per remaining monomial at each division. For corner
$(h_0,d_0,w_0)$, at division $a\ge1$ subtract $a(h_0,w_0,1)$ from
$(H,W,L)$ and $a(2,1,3,d_0)$ from the extra caps, and use
$$
 V_a=\left\lfloor\frac{mA-1-aDd_*-(a-1)\gamma}{D}\right\rfloor,
 \quad d_*=\begin{cases}\max(4,d_0)&\text{Bridge},\\d_0&\text{otherwise}.\end{cases}
$$
Keep the site content in the Primary factorization. It cannot be strict
since each marked order is paid by degree. Additivity therefore assigns
each witness a permanent irreducible factor $f$ with
$\delta=\Delta(f)<\sum_{\rm marks}\nu_y(f)$. This forces identical
vanishing by degree. Separate scalar and lower-order assignments.
On a regular assignment the separant of the current squarefree product
evaluates nontrivially. For that product the sum of orders at the marks is
at most its weight plus $\gamma$. This follows by differentiating in the
chart, losing at most one order and saving weight $D$. Thus each division
followed by lowering the weight cutoff by $\gamma$ preserves vanishing
on regular assignments. For their strict factor, the
[triple commutator](mca-two-stage.md) gives $3(\delta+1)\le4(\delta-D)$,
justifying the stronger Bridge deduction. In particular, for a regular
strict factor and $g_y=\nu_y(f)$,
$$
 \delta\ge\max(4,d)D,\qquad \sum_{\rm marks}g_y\le\delta+\gamma.       \tag{1}
$$

At a positive Bridge step include singular assignments by multiplying
by the current separant within the freed caps. If all are singular use
the separant alone. It is coprime to each factor by squarefreeness and
the small positive last degrees. Freeze the Bridge exit product and
charge **its** separant for the remaining singular assignments, including
shared points, before discarding factors with no regular assignment.
Regularity persists under passage to the remaining subproducts.
The exit caps through Middle are $(1400,59,16),(660,25,8),(660,13,4)$.
Since each order-three factor has index at least three, only one can
reach Last. Failure of both Last corners leaves $w=4,2\le d\le7$
or $w=3,1\le d\le11$.

We will use $0\le g_y\le d+w$. After centering $Y_0$ the equivalent
forward chart sends it to $TV_0$ and $Y_i$ to $V_{i-1}+TV_i$ for $i>0$.
The change to the backward chart is invertible over the local ring.
Forward substitution preserves jet degree and weakly lowers index.
Each inverse $V_i$ is a signed sum of centered jets with powers
$T^{j-i-1}$ for $j\le i$. Inversion thus loses at most $d+w$ orders.
Primitivity supplies a unit coefficient before substitution.

## 2. Contact at one fibre

For $w=3$, $d\le8$ write
$$
 f=S(X,Z,Y_0)Y_3+R_0(X,Z,Y_0,Y_1,Y_2).
$$
We have $S\ne0$, $a=\deg_{Z,Y_0}S\le659$ and $s=\deg_{Y_0}S\le d-1$.
Over $\mathbb F_p(Z)$ let $\mu_y$ be ordinary multiplicity at $(y,L_y)$.
For a polynomial in $X,Y_0$ this is chart order since the initial
homogeneous form is evaluated at $(1,v)$ with $v$ free.
Applying $T\partial_C+\partial_E$ to the chart gives $TS$, whence
$\mu_y(S)\ge g_y-1$.

In fact $S(y,Z,Y_0)$ is divisible by $(Y_0-L_y)^{g_y}$, allowing zero.
For each $1\le j\le g_y$ take total centered jet degree $j$, set
$w_2=E=0$ and write $u=Y_0-L_y=Tv+T^3C$. Terms free of $C$ before
substitution have shape $u^{j-i}v^i$, $i\le3$. If $j\ge3$, the coefficient
of $T^{j-3}v^j$ forces the $i=3$ coefficient to vanish at $y$. Hence
none of these terms can contribute to $T^{j-1}v^{j-1}C$, since replacing
$Tv$ by $T^3C$ costs two orders. For $j=1,2$ no such $i=3$ term exists.
The surviving contribution, the coefficient of $u^{j-1}Y_3$ at $y$,
must vanish as well.

Factor over $\mathbb F_p(Z)[X,Y_0]$ as $S=C_0(X)P Q$. Take the content
in $X$ as $C_0$, one copy of every distinct primitive factor of positive
$Y_0$ degree as $P$, and the excess copies as $Q$. Put
$$
 r=\deg_{Y_0}P,\quad c_y=\operatorname{ord}_y C_0,\quad
 e_y=\mu_y(P),\quad b_y=\mu_y(Q),\quad \Delta_Q=\Delta(Q).
$$
Then $e_y\le r,\ b_y\le s-r$ by primitivity. Additivity and regularity give
$$
 \deg C_0+\Delta(P)+\Delta_Q\le\delta-D,\qquad
 \sum_{\rm marks}b_y\le\Delta_Q.                                      \tag{2}
$$
For the second assertion take primitive lifts in $\mathbb F_p[Z]$ by
Gauss's lemma. Their product divides $S$ in the polynomial ring. Clearing
scalar denominators preserves weight and the identities of vanishing
Taylor coefficients. These identities still hold after specializing the
label. The lifted $Q$ stays nonzero along a regular witness since the
evaluated $S$ is nonzero. Now apply the ordinary root count.

Suppress $y$. We have $g\le1+c+e+b$. If $c=0$ and equality holds,
the special fibre of $P$ has multiplicity strictly greater than $e$ at
the received value. Every primitive factor has specialized multiplicity
at least its ordinary multiplicity. The specialization of $S$ forces
one of them to gain, and $P$ contains it.

For $r\ge1$ the binary discriminant of $P$ is nonzero by squarefreeness
and $r<p$. Its degree in $X$ is at most $(r-1)(2\Delta(P)-rD)$ by the
two homogeneities $2r-2$ and $r(r-1)$ in ordinary degree and coefficient
index. We claim
$$
 d_y:=\operatorname{ord}_y\operatorname{Disc}(P)
 \ \ge\ e(e-1)+[c=0,\ g=1+e+b].                                      \tag{3}
$$
Translate the point to zero. A constant fractional linear change fixing
zero can move a nonroot of the specialized binary form to infinity,
since $\mathbb F_p(Z)$ is infinite. This preserves both multiplicities
at zero and changes the discriminant by a nonzero constant. The leading
coefficient is now a unit. For coefficients $A_i$ in ascending order,
$\operatorname{ord} A_i\ge e-i$. In the indicated strict case $A_e$
vanishes at the site and $1\le e<r$. If $e=0$ the value of $P$ at the point is nonzero, so the strict case is impossible.

Here is a direct assignment of costs to the Sylvester determinant of
$P$ and its derivative. A nonzero term uses once each offset
$0,\ldots,r-1$ in the derivative rows and $1,\ldots,r-1$ in the polynomial
rows. Column $j$, starting at zero, uses coefficient index $j+1-a_j$
where $a_j$ is its assigned offset. Its order $v_j$ satisfies
$$
 v_j+(e-a_j)_+\ \ge\ (2e-1-j)_+
              +[j=2e-1]\,[c=0,\ g=1+e+b].
$$
Indeed $v_j\ge e-1+a_j-j$. At the extra column an offset below $e$
already pays a unit, an offset above $e$ gives positive order, and an
offset equal to $e$ uses $A_e$. Summing subtracts $e^2$ on the left
from $e(2e-1)$ on the right, leaving $e(e-1)$ plus the bonus.
Division by the leading unit preserves the estimate.

## 3. The coefficient for the whole grid

Write $\mathbb E$ for the uniform average over all $n$ sites. For the
following choices we prove
$$
 \delta-\Delta_Q\ \ge\ D+C_*\mathbb E(g-b-1+\eta_r).                  \tag{4}
$$

| $r$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $\eta_r$ | .20 | .20 | .20 | .20 | .18 | .17 | .135 | .13 |
| $C_*$ | $A$ | $A$ | $A$ | $A$ | $A$ | $A$ | 734500000 | $A$ |
| $j$ | – | 1 | 1 | 2 | 2 or 3 | 3 | 4 | 5 |

For positive integer $j$, use $e(e-1)\ge2je-j(j+1)$ in (3) to obtain
$$
 2j(g-b-1)\le d_y+j(j+1)-1+2jc+[c>0].
$$
When $c=0$ and equality in $g\le1+e+b$ fails, the integer slack
already supplies the unit. Put $x=\Delta(P)/D-r\ge0$,
$z=\deg C_0/n$, $\rho=D/C_*$. By (2), $D/n<1/2$ and the sum of (3),
the difference $(\delta-D-\Delta_Q)/C_*-\mathbb E(g-b-1)$ is at least
$$
 \rho(r+x)-\frac{(r-1)(r+2x)+2j(j+1)-2}{4j}
             -\max(0,1+1/(2j)-2\rho).                              \tag{5}
$$
Here $(2\rho-1)z-\min(1,z)/(2j)$ gives the last lower bound since
$2\rho\ge1$. If $r=0$, $b=0$ and $\mathbb E g\le1+\deg C_0/n$, giving
at least $\max(3\rho,zn/A)-z\ge3\rho(1-A/n)>3(\rho-1/2)$ by (1). In the positive degrees the indicated
slopes in $x$ are nonnegative except at $r=4,j=2$. There use $j=2$
up to the intersection $x=1/3$, then $j=3$. At this intersection (5)
is $396887443/2194144800>.18$. The content penalty vanishes for both
quartic choices. For $r=6$ the minimum is $49800233/367250000>.135$.
The other entries follow by substituting zero. Since (5) increases
with $\rho$, at $C_*=A$ the weaker $\eta=.13$ holds for every $r$,
including six. No change is made to the number of marks.

## 4. Comparing complementary determinants

Use two monomial spaces $U,U'$ over $\mathbb F_p(X)$ with
$U\cap(f)=fU'$. Denote the counts, total jet degrees and total indices
by $N,J,I$ and $N',J',I'$, now summed over the respective spaces.
Put $B=N-N'$. Suppose there is no section in $U$ vanishing on the
regular assigned witnesses except multiples of $f$. Then the evaluation
kernel is $fU'$. Fewer than $B$ witnesses would already give a larger kernel by rank-nullity. Take $B$ independent evaluation rows. As in
[signed minors](mca-signed-minor.md), the maximal evaluation minors are
one common nonzero ratio times the complementary multiplication minors
up to sign, by the kernel identity over the function field. The ratio
is polynomial since the primitive $f$ remains nonzero modulo every
finite irreducible in $X$, and multiplication there is injective.

The degree of the ratio is at most
$$
 D(J-J')-N'\delta-2(I-I'-wN').                                      \tag{6}
$$
For details extend the [reciprocal jets](mca-infinity-determinant.md)
to order three. On $X^a$ the new divided jet of index $j$ gives
$\binom{D-a}j X^{a-j}$. Its Laurent degree is at most $D-2j$ because
the highest $j$ possible coefficients vanish. Expanding in
$\binom ai$ for $i\le j$ gives a triangular change with diagonal
$(-1)^j$ and coefficients constant times $X^{i-j}$. The inverse also
has only nonpositive Laurent powers. Both spaces are closed under
lowering indices, so the two basis determinants are constant units.
By applying the inverse, the transformed equation has maximum Laurent
degree plus $Dt$ at least $\delta$, hence maximum Laurent degree plus
$Dt-2I_{\rm monomial}$ at least $\delta-2w$. Multiplication by its top
part is injective. Take a maximal minor of that top multiplication.
In the full multiplication matrix **in reciprocal coordinates** that
minor attains the degree obtained by summing the weight differences,
because its leading determinant is nonzero. Use the complementary
evaluation minor in those same coordinates. Its degree is at most
the sum of its column weights. The common ratio changes only by
constant determinants under the two basis changes. Subtraction gives
(6) for the original ratio, even if individual minors have changed.

At a site with $m_y$ marked rows among the chosen $B$, every integer
cutoff $q\ge0$ gives ratio order at least
$$
 m_y q-\big[R_U(q)-R_{U'}(q-g_y)\big],                             \tag{7}
$$
with zero ranks at nonpositive cutoffs. Indeed multiplication embeds
the smaller chart image with this shift by additivity of order, and
marked evaluation kills those multiples. Use a unit multiplication
minor at the site. Smith reduction bounds the loss from $m_y q$ by
the dimension of the marked image modulo $T^q$. In particular one
can average any two **whole inequalities** (7). No convexity of a
difference of ranks is required.

## 5. High jet degree and index four

Use $m=20000,H=10^9$ and the exact local ranks from §1. Subtract the
actual maxima of $f$ from each cap to obtain $U'$ from $U$.
Additivity gives the kernel identity. Apply the exact formula of
[pooled degrees §2](mca-pooled-degrees.md#2-the-primary-equation-and-successive-divisions)
at both the original and reduced caps. The third exponent is one,
and when used the actual $j+2\ell$ maximum is two.

| Case in order | $(V,W,L,U,F)$ in cap notation | $b_0$ | $\sigma$ |
|---|---|---|---|
| $w=4,d=2,\ldots,7$ | $(27250,9700,2100,-,-)$ | 3,3,3,4,5,5 | 778,758,737,715,695,670 |
| $w=3,d=9,10,11$ | $(27250,12000,2300,4800,-)$ | 7,8,8 | 765,740,715 |
| $w=3,d=8$ | $(27111,11709,1840,4929,F)$ | 6 | 749,748,746,742 |

For the last row use $F=35200,35000,34250,33600$ in order of actual
$t+x$ maxima $8,9,10,11$. Put $\lambda=24$ in the middle two cases
of this last row only and zero elsewhere. Set $u=\sigma-\lambda$ and
use
$$
 q=m+u(b_0-g)+\lambda(3-b).
$$
For positive $\lambda$ we have $0\le b\le6$ by §2. Take the weighted
average of (7) at $b=0,6$ using weights $1-b/6,b/6$ for the actual $b$.
Write $L_g$ for the resulting rank difference. With $\lambda=0$
use just one inequality and ignore $b$ and $Q$.

Summing the marked terms and using (1) and (2) gives at least
$B[(m+ub_0+3\lambda)A-u(\delta+\gamma)-\lambda\Delta_Q]$.
In (6) retain $(N'-\sigma B)\delta$ at its lower bound from (1) and
apply (4) to $\lambda B(\delta-\Delta_Q)$ at scale $A$. Thus it
suffices to have $B>0$, $N'\ge\sigma B$ and
$$
\begin{aligned}
  0<&\ 2(I-I'-wN')-D(J-J')-nL_g\\
    &+B[(m+ub_0+3\lambda)A-u\gamma]+(N'-\sigma B)\max(d,4)D\\
    &+\lambda B[D+A(g-b-1+.13)] .
\end{aligned}                                                        \tag{8}
$$
Averaging over sites would give a strict contradiction.
The scalar counts are untruncated and hence affine in $h$. Test
$h=d,660$, each integer $0\le g\le d+w$ and the specified endpoints
for $b$. The minimum floor after division by $mB$ is **2304**.

## 6. Low jet degree at index three

Here $d\le7$. We can let the label degree be large while restricting
the exponent of $Y_3$ to a short interval. The subtracted space must
then track the actual separant. Set
$$
 (m,H,V,W,J_0,X_0)=(12100,40000000000,16484,5532,2613,4384).
$$
For low monomials $Z^cY_0^uY_1^iY_2^j$ put $x=i+j,\ t=u+x$.
A tuple $(h,v,w,J_1,X_1,l_0)$ specifies
$$
 (c+t,t,x+j,j,t+2x,x+2j)\le(h,v,w,J_1,v+2X_1,3l_0).
$$
At each level $0\le l\le18$ the coefficient of $Y_3^l$ in $U$ has tuple
$$
 P_l=(H-660l,V-7l,W-3l,J_0-2l,X_0-3l,J_0-2l).
$$
At level $l-1$ of $U'$, $1\le l\le18$, use $P_l$ reduced by $a,s$
in its first two entries, leaving $X_1$ unchanged. This takes out
exactly the actual maxima of $S$ in the six inequalities.
Multiplication by $R_0$ increases their left sides by at most
$(660,7,3,1,13,4)$ since $i+2j\le3$. Consecutive allowances differ by
$(660,7,3,2,13,6)$. Thus multiplication by $f$ fits. Conversely
divide the highest coefficient by $S$ in a known multiple, using
additivity of the maxima, subtract that multiple and descend. This
proves $U\cap(f)=fU'$. The differences also permit every replacement
by a lower jet, and multiplication of a low coefficient by any of
$1,Z,Y_0,Y_1,Y_2$ into the preceding level.

For a low tuple put
$$
 M_j=\min(t,\lfloor(v+2X_1-t)/2\rfloor,w-j,3l_0-2j),\quad u_1=M_j-x,
$$
$$
 d_1=\min(u_1,J_1-j,w-2j-u_1,\lfloor(3l_0-3j-u_1)/2\rfloor).
$$
Its exact rank at $q$ is the sum of
$(h+1-t)(q-t+x-u_1-d_1)_+$ over $0\le t\le v$, $0\le j\le J_1$,
$j\le x\le M_j$. Indeed the [triangular replacements](mca-mixed-orders.md#2-two-order-two-profiles)
give the asserted gains $u_1+d_1$ since the drops of $M_j$ are
nondecreasing in $\{0,1,2\}$. At fixed $t$, reversal gives
$\sum u_1=\sum i$. The map $(j,u_1,p)\mapsto(j+p,u_1-p,p)$ for
$1\le p\le d_1$ gives $\sum d_1=\sum j$, with inverse valid by
monotonicity of $M_j$. The predicted orders therefore sum to the full
determinant order. The replacements are unitriangular over the local
ring. At fixed $(c,t)$ the allowed monomials are closed under lowering
the jet index, so the forward low chart is triangular on this block
with diagonal $T^t$. The corresponding target monomials span a direct
summand, since they are a subset of the monomial basis. Dividing the
changed columns by their predicted powers leaves a unit determinant
there, giving equality.

Write $R_l,R'_l$ for the low ranks, numbering each family from zero.
Use the upper and lower estimates respectively
$$
 O(q)=\sum_l[R_l(q)-R_l(q-3l)+R_l(q-4l)],\qquad
 D_0(q)=\sum_l R'_l(q-l).
$$
For the upper bound add levels in order. On inputs divisible by
$T^{3l}$ replace $T^{3l}Y_3^l$ modulo earlier levels by
$(T^3Y_3-(Y_0-L_y-TY_1+T^2Y_2))^l$. This maps to $T^{4l}E^l$.
The replaced subspace has dimension $R_l(q-3l)$ and costs at most
$R_l(q-4l)$ after replacement. For the lower bound change $C$ to
$C'+TE$. Low jets now involve $C'$ independently of $E$. In level
$l$ the coefficient of $E^l$ gives the low image shifted by $l$ and
is zero at all earlier levels.

Use full degrees and indices in $N,J,I,N',J',I'$ as in §4. Freeze
$\theta=N'/B$ at $a=659$ separately for each $s$. At both height
endpoints $B>0$ and $0<\theta B\le N'$. At $b=0,s-r$ use
$$
 q=m-\theta b,\qquad x_0=m-\operatorname{round}(\theta b)-5,
$$
$$
 L(g,b)=O_{\rm lin}(q)-D_0(x_0)-(q-g-x_0)(D_0(x_0+1)-D_0(x_0)).
$$
Here the outer expression linearly interpolates the two neighboring
integer cutoffs in (7). The line through consecutive values of $D_0$
is a lower bound at every integer by convexity of each positive part.
For intermediate $b$ mix the two whole inequalities at $0,s-r$, so
the coefficient of $m_y$ is still $m-\theta b$.

The marked terms sum to at least $BmA-\theta B\Delta_Q$. Since
$\theta B\le N'$, (4) and (6) give a contradiction if
$$
 \begin{aligned}
 0<&\ BmA-D(J-J')+2(I-I'-3N')+N'D\\
   &+N'C_*(g-b-1+\eta_r)-nL(g,b).
 \end{aligned}                                                       \tag{9}
$$
Use $s=0,\ldots,6$, $r=1,\ldots,s$ for $s>0$ and $r=0$ otherwise.
For each endpoint of $b$ test $a=s,659$ and $g=0,10$.
The expression is separately affine in $g$ and $a$, because the
supporting line and $\theta$ are fixed and scalar counts are untruncated.
These 148 comparisons have minimum floor
$375791838585130281607721135427$, or **7447** after normalization by $mB$.
This proves existence of a proper section in the last case.

## 7. Bounding the number of labels

Apply [pooled degrees §§4–5](mca-pooled-degrees.md#4-the-cost-of-the-last-section)
in the ordinary coordinates. Here are all the inputs to that count.
With $\tau=kn/A$, put $B_1=2\tau+1$, $B_2=3\tau^2+B_1$ and
$C_1=4k^3+2B_2$. Use the normalized volumes
$$
 P_4(a,b,c)=3c^2(2ab-b^2-ac)+7c^4/8,\qquad
 P_5(a,b,c)=\frac{360(2ab-b^2)c^3-330ac^4+85c^5}{216}.
$$
For the scalar and lower orders take $(a,b,c)=(2100,92,40)$,
$v=2ab-b^2$ and charge the ceiling of
$$
 24a+v B_1+[3c(v-ac)+c^3]B_2+C_1P_4(a,b,c).
$$
There are at most ten distinct order-three factors by the Primary
third exponent cap. For removal at entry triple $l$ with section caps
$u$ charge $\lceil C_1 D_lD_uP_5(l+(0,0,2))/20\rceil$, with $D_l$
directional differentiation. The individual factor charges are linear
in their actual triple with positive coefficients. Their sum is bounded
using the full entry. Each body has $l_1>l_2>l_3+2$, $7l_1<k$ and
$kl_1\ge n-A+1$ as required in the [individual chain estimate](mca-quarter-minor.md#3-degree-accounting-by-individual-chains).
The four successive pairs, including the frozen singular assignment, are

| Payment | $l$ | $u$ |
|---|---|---|
| Bridge | $(2100,92,38)$ | $(2250,114,46)$ |
| Bridge singular | $(1400,59,16)$ | $(1400,59,16)$ |
| Early | $(1400,59,16)$ | $(5100,231,94)$ |
| Middle | $(660,25,8)$ | $(400000,1907,784)$ |

This prefix including the lower orders costs
$31980634446393373232955459195530101623$. Only one final payment applies.

For either determinant construction on the regular graph, substitute
$Y_3=-R_0/S$ and multiply by $S^L$ using the maximum third exponent.
The result is nonzero by nondivisibility and irreducibility. This also
works at index four, where $S$ may involve $Y_1$ but is independent of
$Y_2$. The resulting direction is bounded by
$(H+659L,V+(d-1)L,W+(w-3)L)$. Return to ordinary derivatives by constant
rescaling. The cleared recurrence of §4 of the cited paper adds at most
$Y=(659,d_{\max}-1,w-2)$ per step. On the strict assigned graph the
[fixed-label rank and persistence argument](mca-third-quotient.md#rank-three-and-the-last-curve)
gives three cuts, with common curves paid using the original nonjoint
supports. The auxiliary section need only be proper. Charge the ceiling
of $(k+4)^3 D_uP_4(Y)/4$ with the upper direction $u$ below. For index one embed at $2Y$ and cut at degree
$(k+4)/2$, so the two cubic scaling factors cancel. In the
Last removal row use the previous removal formula with $8174$ as a
conservative upper cap only.

| Outcome | Entry or $Y$ | Section or direction $u$ | Ceiling |
|---|---|---|---:|
| Last removal | $(660,13,4)$ | $(30000000,8174,3360)$ | 22311341978946577476814769137510230221 |
| $w=4$ | $(659,6,2)$ | $(1001383900,39850,11800)$ | 4705164912147826150048852400050310400 |
| $w=3,d\ge8$ | $(659,10,1)$ | $(1001515700,50250,12000)$ | 2249673604716837484837977880830681600 |
| $w=3,d\le7$ | $(659,6,1)$ | $(40000011862,16592,5532)$ | 51076397289608051660189252786275274304 |

The maximum total is $83057031736001424893144711981805375927$ labels.
Multiplying by $2^{128}$ gives strictly less than the BLS scalar prime.
Thus every integer error count through $n-A=342360224$ is safe.

## 8. Failed strengthenings and checks

* A universal extra unit in (3) without the content exception fails.
  At the origin put $u=Y_0$, $V=T^3Y_3-u+TY_1-T^2Y_2$. The equation
  $(1+u)V+u^4$ has order four, and its separant has content $T^3$.
  The primitive part $1+u$ is linear with unit discriminant.
* Even when the leading coefficient drops, two extra units need not be
  available. The local test in the independent replay takes
  $S=(u^2-T^2)(u^2+T)(u-2T)(1+Tu)$. It constructs an equation of order
  five with this separant, $e=4$ and fibre multiplicity five. The
  resultant starts at $144T^{14}$ and the leading coefficient has
  order one, so the discriminant order is exactly $13$.
* Switching the quartic comparison at $x=1$ loses the claimed .18
  in the $j=2$ estimate. The switch at $1/3$ and mixing the complete
  inequalities in (7) avoid two independent losses. In particular
  interpolation of a signed rank alone has no convexity justification.

Run the [main certificate](../../../scripts/probes/probe_mca_separant_discriminant.py)
and the [independent replay](../../../scripts/probes/probe_mca_separant_checks.py)
with assertions enabled. The first uses lattice counts for the five
rounds, the signed comparisons and the tensor. The second uses direct
polynomial identities, finite summation and separately computed costs
for the tensor and label estimates.

```sh
python3 scripts/probes/probe_mca_separant_discriminant.py
python3 scripts/probes/probe_mca_separant_checks.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaSeparantDiscriminant.lean
```

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaSeparantDiscriminant.lean)
checks the determinant term inequality given its row and entry hypotheses,
contact arithmetic, weighted combinations, two degree cases and the final
numerical implication from the price bound. The polynomial, geometric
and rank arguments and the link from them to the price hypothesis remain
outside this formalization.
