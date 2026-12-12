# A third-order interpolant can lower the cost of an order-two graph

**Result.** At half rate, length $n=2^{30}$, tolerance $2^{-128}$, any injective evaluation grid in a prime field of size at least the BLS12-381 scalar prime and any positive interleaving width, **731,700,000 agreements suffice** for MCA safety. This gives **342,041,824 safe errors** and **first failure at least 342,041,825**, a gain of **105,350** over [the shared degree bound](mca-shared-clip.md). This is a computer-assisted written proof, using the campaign's written geometric and local rank inputs. It gives no exact threshold, linear-budget result or Lean proof.

The main change is to use two different differential orders for the same witnesses. An order-two strict equation gives the dimension, independence of the Taylor tests and persistence. An independent order-three equation can compute those same tests at a lower cost. Even if the new equation contains the entire prolonged graph, its first nonvanishing partial in the last jet gives a way to compute the derivatives there. The mixed degree becomes **piecewise linear in the degrees of the order-two factor** and can be summed over factors. One quotient round suffices.

The reason to try this is that two costs were coupled in the
[previous calculation](mca-shared-clip.md). The first equation had to
interpolate enough contacts and control every subsequent differentiation.
A second equation whose restriction vanishes identically would normally
be a failed intersection. Here this is the case that lets us change
the recurrence. We separate vanishing of all coefficients, where the
old equation is already small, from a root of finite multiplicity.
The latter gives a local coordinate by a partial derivative. This
changes how much each Taylor equation costs without changing which
witnesses or tangent directions it tests.

## 1. Setting

Put $k=2^{29},D=k-1,A=731700000,\gamma=A-D,K=\mathbb F_p(X)$. As in [interpolation modulo a product](mca-quotient.md) §1, retain one message per bad scalar, the full original nonjoint agreement set and any $A$ marked hits. The projection to one scalar received pair preserves these witnesses. For each of at most $p$ labels the combinations admitting a joint explanation on its original set form a proper subspace. Counting nonzero vectors leaves a combination outside their union.

Use scalar $Z$ and ordinary derivative jets $U_j$. For a monomial with site exponent $b$, scalar exponent $c$, jet degree $t$ and derivative index $I=\sum j\deg_{U_j}$, use the strict global cutoff $b+Dt<mA$. Call its weight $b+Dt$ and write $\Delta$ for maximum weight. At each site impose order at least $m$ in the backward Taylor chart, recentering $U_0$ by the affine received line. These substitutions realize the true jets of a hit by backward expansion and are invertible after inverting the local parameter $T$. Hence orders add on products and an interpolant vanishes on every marked witness by the strict degree inequality. Allow unrestricted site powers in the local rank. Recentring in either direction preserves the supports below, since losing one zeroth jet may add at most one scalar power.

## 2. Two order-two profiles

Add a cap on $i+3j$ to the support of [the clipped volume proof](mca-clipped-volume.md). For exponents $(s,i,j)$ put $x=i+j,t=s+x,I=i+2j$, $V=\lfloor(mA-1)/D\rfloor$, $F_0=3V-2m$. Impose $c+t\le H$, $I\le W$, $j\le L$, $i+3j\le3L$, $t+2x\le F_0$. At fixed $t,j$ define
$$
 M_j=\min(t,\lfloor(F_0-t)/2\rfloor,W-j,3L-2j),\quad
 q=M_j-x,\qquad
 d=\max\{0\le e\le\min(q,L-j):q\le M_{j+e}-j\}.
$$
The surplus used is
$$
 \Sigma=\sum_{0\le t\le V,\ 0\le j\le L,\ j\le x\le M_j}
 (H+1-t)\left[mA-Dt-n(m-t+x-q-d)_+\right].
$$
Indeed after recentering, put $v=P$, $w=TB$, $u=P-TB+T^2E$ in the chart $U_0=Tu,U_1=P,U_2=2B$. At fixed $I-b$ remove the common Laurent power $T^{t-I+b}$. In $u^s v^i w^j$ use the first $d$ successive drops $a=M_{j+l}-M_{j+l+1}$ to replace $uv^a$ by $(u-v)v^a+u^aw$, gaining order two apiece, and use $u-v$ for a further $q-d$ copies of $u$. There are enough factors by the definitions of $q,d$. Each drop is 0, 1 or 2. Choosing any $l$ of the $w$ alternatives leaves the new $x$ at most $M_j$ minus the sum of the selected drops, hence at most $M_{j+l}$. All changes are triangular in $(I,j)$ with nondecreasing site power. The resulting orders are at least $b+t-x+q+d$, proving the local bound. Here the successive drops are nondecreasing since $M_j$ is concave in $j$. Even when a drop is two and the index stays fixed, the last exponent increases. The leading term of $u^aw$ cancels that of $(u-v)v^a$ at order one, so this replacement also works for a zero drop.

| Role | $(m,W,L,H)$ | $V$ | $\Sigma$ |
|---|---|---:|---:|
| Primary | (1600,730,347,860000) | 2180 | 107845387088856915240 |
| Quotient | (140000,63903,30352,43400000) | 190805 | 138227075276916584025100613935504 |

### Computing the two surpluses

For each $t$, $\sum q=\sum i$ by reversal and $\sum d=\sum j$ by $(j,q,e)\mapsto(j+e,q-e,e)$ with $1\le e\le d$. The inverse exists for every destination and $1\le e\le j'$ by monotonicity of $M_j$. Consequently the **signed** rank before positive parts sums to $m-t$ per monomial on average. For $t<W$ the sign never changes as $2W<m$. Initially omit the moving clip and let $M=\min(W-j,3L-2j)$, $U=M-j$, $y=L-j$, $r=W-2L$, $Y=m+W-V$. The exact signed surplus sums
$(H+1-t)(mA-Dt-n(m-t))$ for $j\le x\le M$, $x\le t\le V$.

Restore positivity by subtracting $n$ times the negative tail. Since $q+d\le W-2j$ and $x\ge0$, the threshold $m+M-2q-d$ is above $W$. Thus at each $0\le q\le U$ use
$$
 T(z)=(H+1-V)z(z+1)/2+z(z^2-1)/6,\qquad z=V-m-M+2q+d,
$$
if $z>0$, else zero. This sums the overshoot with scalar weight. The inequality $q\le M_{j+d}-j$ gives $d=q$ through $q=y$, $\lfloor(3y-q)/2\rfloor$ through $y+2\min(y,r)$, then $U-q$. The polynomial continuation to $z<0$ is undone by subtracting from the tail $\sum_{l=0}^{Y-1}(1+\lfloor l/3\rfloor)T(l-Y)$. Indeed negative values require $j<Y$, and then $M=W-j$, $d=q$ in the relevant range, $l=j+3q$. Here $2Y\le L$, $3(L-r)\ge5Y$.

Finally for $t=V-2(Y-a)-\epsilon$, $1\le a\le Y$, $\epsilon=0,1$, the clip deletes $a(a+1)/2$ monomials. In $j<a$ the maximum moves from $W-j$ to $W-a$. The old and new positive rank sums in that row are $\psi(m+W-t-j)$ and $\psi(m+W-t-a)$, where $\psi(u)=\sum_{q\ge0}(u-3q)_+$. Indeed all contributing $q<Y$ have $d=q$ in both sums by $2Y\le L$ and $3(L-r)\ge5Y$, and larger $q$ cannot contribute since $2q+d$ is nondecreasing (the same inverse inequalities apply with the additional bound $q\le W-a-j$). Other rows are unchanged. All sums are polynomials of degree at most four in the outer variable after splitting at $j=L-r$, separating the two parities in the middle $q$ range, and separating residues modulo three in the tail and clip. The script uses Newton summation.

### Division

Use mca-quotient.md §§1,2,4. Assign each marked witness an irreducible primary factor $g$ with $\Delta(g)<\sum_{x\in I_P}\nu_x(g)$, where $I_P$ denotes its marked set and $\nu_x$ chart order. Such a strict factor exists by additivity. Account for lower-order, scalar and singular witnesses in §6 below. Every remaining witness lies on just one assigned order-two factor, regular for the original squarefree order-two product. Each such $g$ is primitive and irreducible over $K$.

For a current product $G$ of remaining factors use the actual maxima $(h,v,w,a)$ of $(c+t,t,I,j)$. They add under multiplication, by multiplying top weighted parts. We have $h\ge v$, $w\le v+a$, $2a\le w$, $a\ge1$. Write $\delta=\Delta(G)$ and $g_x=\nu_x(G)$. Its evaluated separant is nonzero. The chart partials imply $T G_{U_2}$ has order at least $g_x$, so $\sum_{I_P}g_x\le\delta+\gamma$ by degree at most $\delta-D$ of the evaluated separant.

The quotient round will remove factors while needed. At step $j$ of the division test subtract $j(h,v,w,a)$ from the four quotient caps, also subtracting $j$ times the actual degrees in the two remaining gradings. Require cutoff $mA-j(\delta+\gamma)$ and contacts $(m-jg_x)_+$. Every kernel element vanishes on the retained witnesses. If all such elements at each step are multiples of $G$, divide by the primitive product and restore the tighter cutoff at the next step. This costs at most $\gamma N_{j+1}$ dimensions, where $N_i$ counts remaining scalar and jet monomials before restoring the cutoff. The contact conditions follow by order additivity. The kernels eventually vanish since $a\ge1$. Thus
$$
                  \gamma\sum_{j\ge1} N_j<\Sigma
$$
forces a proper auxiliary on some factor. For the upper bound on $N_j$ drop the last two gradings and use just the four residual caps, valid also before restoring the cutoff since $\delta\ge Dv$. Remove a factor missed by the auxiliary and recompute. The assigned strict factor of each retained witness stays unchanged.

## 3. An independent third-order equation

Take $m=59$, $V=80=\lfloor(mA-1)/D\rfloor$, $H=7100$, $W=31$, $L=8$. For exponents $(s,i,j,l)$ set $t=s+i+j+l$, $x=i+j+l$, $I=i+2j+3l$. Require
$$
 c+t\le H,\quad I\le W,\quad l\le L,\quad
 x\le X_t=\min(t,31,20+2\lfloor(80-t)/2\rfloor).
$$
The stair steps occur in pairs. Removing a zeroth jet preserves the support since the last two bounds in the minimum do not decrease when $t$ decreases.

For $u=X_t-x,e=W-I,f=L-l$ let
$$
 G_3=\min(3u,2u+f,3e,2e+f,e+i+j,e+i+f,
 \lfloor(6e+3i)/4\rfloor,\lfloor(4e+2i+f)/3\rfloor).
$$
Then the local rank is bounded by $\sum(H+1-t)(m-s-G_3)_+$. This follows from [the capped rank calculation](mca-capped-rank.md) §1 and [the band theorem](all-order-taylor.md). After recentering, the layer has a common $U_0^{t-X_t}$ of order $t-X_t$. Dividing it out reduces the homogeneous degree and the order by the same amount. Thus the layer proof applies unchanged to this staircase.

For an alternative description and check, in the chart $U_0=T(P-TB+T^2C-T^3E),U_1=P,U_2=2B,U_3=6C$ use the two low-weight projections of all-order-taylor.md. At shift $y=I-b$ put $M=m+y-t$. The full layer after removing the common power has indices $(i,j,l)$ with $x\le X_t,I\le W,l\le L$. Write $B(q)$ for the number with index below $q$. Its contribution is
$$
 B(M)-B(y)+\#\{e'\text{ in the compressed band}: e'_1+2e'_2+3e'_3<y\}.
$$
Here the band consists of $X_t\ge a_1\ge a_2\ge a_3\ge0$, $a_3\le8$, $M\le\sum a_j\le31$. Compress fibers in order 3,2,1. The formula follows by restricting the low-output projection to the kernel of the low-input projection. The last term is the rank of the low-input projection on the high-output space, by the weighted binomial evaluation theorem. The staircase only affects the common factor and $X_t$. The application of all-order-taylor.md §5 to the backward chart also follows by the invertible triangular change of output variables from the divided jets of $(P_z-L_x(z))/(X-x)$ to the backward Taylor remainder. Equivalently the alternating input sums after scaling have independent leading output forms of successive weights 0, 1, 2, 3. Only $t-m<y\le W$ contributes. The verifier enumerates this formula for every layer, independently of the closed gain.

The source dimension is **9523871083059498036**, the enlarged local rank **8869793169**, and the difference after all sites **3187274697780**. Choose one nonzero interpolant $F$ of this support. It vanishes at every witness. No strict factor of $F$ is required.

## 4. Switching the equation used to compute Taylor derivatives

Fix an assigned order-two factor $g$ still to count, now using $(h,v,w,a)$ for its own degrees. On $S_g=g_{U_2}\ne0$ put
$$
 D_2=\partial_X+U_1\partial_{U_0}+U_2\partial_{U_1},
 \qquad R=-D_2g/S_g.
$$
Its graph $\Gamma_g$ in $(Z,U_0,U_1,U_2,U_3)$ has $g=0,U_3=R$. It is integral over $K$ in the sense of an irreducible reduced variety, and is smooth on this open with local coordinates $Z,U_0,U_1$. Its derivation extends $d/dX$, kills $Z$, and sends $U_j$ to $U_{j+1}$ through $j=2$. We count only witnesses assigned to $g$.

**All coefficients vanish modulo $g$.** If $g$ divides every coefficient of $F$ in $U_3$, then $v\le80,w\le31,h\le7100$ from any nonzero coefficient. Use the ordinary order-two graph bound of mca-quotient.md §5. At half rate we may use scalar height $h$ itself, since $n-A+1\le k$ and $h\ge1$. The normalized base volume with bounds $(h,v,w+2,a+2)$ is at most $24hv(w+2)^2/4$, by bounding the positive-jet triangle and using lengths $v,h$ in the other coordinates. The Segre price is thus at most
$$
  k^3\,24h\cdot80\cdot33^2 < k^3\,4050000h .
$$
Equivalently mca-clipped-volume.md §3 permits $w+1,a+1$ here.

**Some coefficient survives.** In the function field of $g$ the polynomial in $U_3$ is nonzero of degree at most eight. Take the first integer $b\ge0$ with $\partial_{U_3}^b F$ nonzero at $R$. This exists by Taylor's formula in characteristic above eight. At assigned points where that derivative vanishes we have a proper cut on $g$, obtained by substituting $R$ and multiplying by $S_g^8$. If $b=0$ this pays for every assigned witness because $F$ vanishes there. This proper cut and the earlier auxiliary removals are charged together in §6.

Suppose $b>0$. On the rest of the graph put $f=\partial_{U_3}^{b-1}F$, $S=f_{U_3}$. Then $f=0$ identically on $\Gamma_g$ and $S$ is a unit at the retained points. In particular $g$ does not divide $f$ as a polynomial in the five variables. The equations $g,f$ cut properly and give precisely the old graph locally along these points. To see this, work modulo $g$ with $S_g$ inverted. Division by $U_3-R$ has zero remainder and the quotient at $R$ equals $S$, a unit. This argument also works if $F$ has repeated factors. The original strict $g$ still supplies rank and persistence.

Introduce $U_4$ and write
$$
 \mathcal D=\partial_X+\sum_{j=0}^3 U_{j+1}\partial_{U_j},
 \qquad J=\mathcal D^2 f .
$$
The third cut $\mathcal D f=0$ is proper, since its coefficient of $U_4$ is $S$. On the graph it gives exactly the derivative of $R$, by differentiating the identity $f=0$ there. Differentiating again gives the derivative of $U_4$ as $-J/S$. Consequently the order-two Taylor functions of orders $4+i$ are exactly $M_i/S^i$ here, with
$$
 M_0=U_4,\qquad
 M_{i+1}=(S\mathcal D-J\partial_{U_4})M_i-i M_i\mathcal D S .
$$
This is equality of functions on the retained open, hence also of their differentials there. It is important that the order-three equation need not have an independent tangent test of its own.

## 5. Mixed price of this graph

In the six variables write $t$ for all jet factors, $I$ for their index, and $l,r$ for the exponents of $U_3,U_4$. Use nonnegative exponent bodies with caps on
$$
            (c+t,t,I,l+2r,r).
$$
The first three equations $g,f,\mathcal Df$ and the per-step terminal body have caps respectively
$$
 \begin{aligned}
 G_*&=(\max(h,w),\max(v,w),w,0,0),\\
 F_*&=(7100,80,31,8,0),\\
 J_*&=(7100,80,32,9,1),\\
 L_*&=(7099,79,29,8,1).
 \end{aligned}
$$
Indeed $\mathcal D$ raises the last three weights by at most one each and preserves the first two as upper bounds. Taking $S$ saves $(1,1,3,1,0)$. The terms $S\mathcal D$, multiplication by $\mathcal DS$, and $J\partial_{U_4}$ therefore increase caps by at most $L_*$, using $(1,1,4,2,1)$ for the last partial's saving. Since $U_4\in L_*$, all three terminal numerators of orders $k,k+1,k+2$ fit $k L_*$.

The charge is at most
$$
                        k^3 G_* F_* J_* L_*^3.                 \tag{1}
$$
Here products denote normalized toric intersections. The following details justify this use including singular or missing-coordinate boundary pieces. For bounds $(H,V,W,B,b)$ the chamber is $H\ge V\ge W\ge3B$, $B\ge2b\ge0$. All four bodies lie there. At $0\le r\le b$ take $0\le l\le B-2r$, then the triangle $i+2j\le W-4r-3l$, then the zeroth-jet interval through $V-r-l-i-j$, then the scalar interval through $H-t$. All these bounds are nonnegative. Optimizing a linear functional in reverse order takes fixed endpoints or a fixed triangle vertex throughout the chamber, including ties. Support functions therefore add with the caps and all vertices have denominators dividing two. The interior body $L_*$ gives a common refining fan and contains initial segments on all six axes. Its origin chart is full affine six-space.

As in [the toric graph proof](mca-toric-graph.md) §§3–4, use the doubled bodies on this projective toric variety, square the sections and retain components meeting the chosen open through assigned points. For a proper cut on a reduced component, record the multiplicity of each retained child from the squared section before passing to its reduced support for the next cut. This multiplicity has a factor of at least two canceling the doubled class. Use the unsquared equations for the tangent tests. Discarded components cannot increase the remaining nef intersection. The three initial cuts are proper as shown in §4, with $g,f$ at first independent of the free coordinate $U_4$. For the first two terminal cuts use [fixed-scalar tangents](mca-fixed-scalar-tangents.md) §§2–3 on $g$. In brief, the linearization $\mathcal L$ of $g$ satisfies $T^{\nu_x(g)}\mid\mathcal L(TQ)$ at each marked hit for arbitrary polynomial $Q$. A second commutator then gives $T^{\nu_x(g)}\mid2S_g Q$ for a polynomial solution of the linearization. Strictness excludes nonzero solutions of degree below $k$. Dependence of the two fixed-scalar Taylor rows would reconstruct such a polynomial by the row recurrence there, since $\Delta(g)<1600A<p$. Thus these cuts give a smooth local curve through each retained point. Unit clearing preserves the ranks at the zeros.

On a curve where the last cut is improper, apply §4 of that same note over $K$. The first two terminal equations generate the local ideal generically, so vanishing of the next derivative makes the derivation descend. At least $k$ simple hits of the strict factor persist and determine one affine family. Using the original nonjoint sets costs at most $n-A+1\le k$ labels on it. Every such curve has $L_*$-degree at least one because for a varying affine coordinate $Y$ the doubled body contains $1,Y,Y^2$, and two distinct attained values over an algebraically closed extension give a section with at least two zeros. The remaining terminal charge covers this case as well. This proves (1).

For exact evaluation put
$$
 P_5(H,V,W)=\frac{360(2HV-V^2)W^3-330HW^4+85W^5}{216}.
$$
This is the normalized five-volume in [Hilbert cuts](mca-hilbert-cuts.md) §2. The normalized six-volume equals
$$
 6\int_0^b [P_5(H-r,V-r,W-4r)-
 P_5(H-r-u,V-r-u,W-4r-3u)]\,dr,\qquad u=B-2r .
$$
The subtraction translates the region $l>u$. Taking the mixed difference in the six labeled directions once each and dividing by $6!$ gives the desired coefficient. The verifier integrates with nodes $r/b=0,1/5,\ldots,1$ and weights $(19,75,50,50,75,19)/288$, exact through degree five. The resulting three coefficients, in order on $\max(h,w),\max(v,w),w$, are
$$
       16199995/4,\qquad431199990,\qquad21473445017/8 .
$$
For coefficient extraction the polynomial can be evaluated at formal unit directions outside the chamber since the polynomial identity holds throughout its interior. Round up to
$$
           X=4050000,\quad Y=431200000,\quad Z_0=2684200000 .
$$
These variables denote numerical prices in the rest of the proof.

For a factor use the conservative price
$$
 C(h,v,w)=X(h-v)+(X+Y)(v-w)_++(X+Y+Z_0)w .
$$
It bounds the mixed price since $h\ge v$ and $\max(h,w)\le h-v+\max(v,w)$. It covers the small direct branch too. **One must sum this price over factors before applying the division test.** The positive part need not be additive on the total degrees.

## 6. Covering all factors within budget

**Reservation.** Charge the pure scalar, singular and lower-order cases and all proper auxiliary cuts by mca-quotient.md §4. Use the original primary embedding with caps $(h_0,v_0,q,a_0+1)=(860000,2180,731,348)$ and $u=2kn/A$. The quotient auxiliary fits dilation $\lambda=88$. Each factor needs at most one proper auxiliary cut in this entire account. If removed by division, use its division auxiliary. Otherwise the cut in §4 after clearing $S_g^8$ fits dilation nine. Indeed the coefficients of any indicated third-jet derivative before substitution have index at most 31, jet degree at most 80, scalar-plus-jet degree at most 7100 and last base exponent at most 15. Both $D_2g$ and $S_g$ fit the entry embedding, and each term uses eight such slots in addition to the coefficient. No new chain of singular exceptions is introduced. The degree sum of all cut factors is bounded by the degree of the original single section, and the original squarefree product works throughout the shortened Taylor argument for the resulting loci of dimension at most two.

Write
$$
 P(H,V,W,L)=12L(W-L)[H(2V-W)-V^2]+W^4-(W-L)^4-L^4.
$$
This is normalized four-volume for $H\ge V\ge W\ge2L$. At the primary embedding it gives $D_2'=4984304734777584$. The lower-order terms $3q[h_0(2v_0-q)-v_0^2]+q^3$ and $2h_0v_0-v_0^2$ are $D_1'=6834190024691,D_0'=3744847600$. The reservation is
$$
 E=4h_0+[(1+\lambda)D_2'+D_1']\,(u^2+u+1)+D_0'(u+1).
$$

**Division versus the summed price.** Let $C_*$ be the sum of $C(h,v,w)$ over all remaining factors, and $M=985000000000$. If $C_*\le M$, use §§4–5 and finish at cost at most $Mk^3$ in addition to the reservation. Otherwise the following argument gives a proper removal.

For the four quotient caps inflated by $(4,5,3,1)$ put
$$
                   U=(43400004,190810,63906,30353).
$$
At division step $j$ the union of positive unit cubes on the residual exponent points fits the four-cap body with bounds $U-jd$, where $d$ is the **sum** of the actual degree vectors $(h,v,w,a)$. In fact the cubes add at most $(4,3,3,1)$. We do not need the extra weighted-cutoff saving. As in [the volume proof](mca-clipped-volume.md) §4, the fourth root of normalized volume is concave by Brunn–Minkowski and inclusion of Minkowski combinations. The tangent at any interior caps $T$ in the polynomial chamber, with $P=P(T)$ and $b=\nabla P(T)$, gives
$$
 N_j\le\frac{(b\cdot U-jb\cdot d)_+^4}{24\cdot256 P^3}.
$$
Indeed $b\cdot T=4P$ by homogeneity. If a residual cap is negative the population is zero. Otherwise concavity applies even when the residual caps leave the polynomial chamber.

Write $b=(x,y,z,r)$, all positive. Decompose each actual factor vector into nonnegative multiples of
$$
 (1,0,0,0),\ (1,1,0,0),\ (1,1,1,0),\ (1,1,2,1),\ (0,0,0,1).
$$
The first coefficient is $h-v$. For $w\le v$ the next three are $v-w,w,0$. For $w\ge v$ they are $0,2v-w,w-v$. The remainder in the last coordinate is nonnegative by $a\ge w-v$. In either decomposition the corresponding prices per unit are $X,X+Y,Q,2Q,0$ with $Q=X+Y+Z_0$. Thus, with $\beta=X\sum(h-v)/C_*\in[0,1]$, put
$$
 s=x/X,\quad t=\min((x+y)/(X+Y),(x+y+z)/Q,(x+y+2z+r)/(2Q)).
$$
We obtain $b\cdot d\ge C_*[\beta s+(1-\beta)t]$. For each interval $i/20\le\beta\le(i+1)/20$, $i=0,\ldots,19$, take the floor of $M[\beta s+(1-\beta)t]$ at the less expensive endpoint as lower bound $l_i$.

Use the 28 tangency points
$$
 (pU_1,q'U_2,10U_3,10U_4),\qquad
 p=2,4,6,8,10,12,14,\qquad q'=10,12,14,18
$$
with coordinates of $U$ indexed from one. At each $j\ge1$ take the smallest of the 28 rounded-up bounds with $l_i$ in place of $b\cdot d$. Stop at the first zero, which stays zero. The maximum first zero over intervals is 455. The maximum debit $\gamma$ times the sum is **136485659659482112553159207189204** on interval 12, first zero 369, leaving strict surplus **1741415617434471471941406746300**. Hence the quotient test always removes a factor when $C_*>M$. This finite procedure reaches the terminal case or exhausts the factors.

**Ledger.** At the BLS scalar prime the minimum budget is $154095187621958656428822154526901524485$. The rounded reservation is $1101373579196485140647339196240884741$, and $Mk^3=152421367337012446346954670080000000000$. There are **572446705749724941220145250660639744** labels to spare. This proves the stated safety result by scalar projection and monotonicity.

## 7. Verification and scope

Run [the exact verifier](../../../scripts/probes/probe_mca_mixed_orders.py)
with `python3 -B scripts/probes/probe_mca_mixed_orders.py`. It compares
the second-order summation to 16 direct smaller sums and checks every
third-order layer twice, by the closed gain and by actual compression
of the bands. It also computes the three mixed coefficients, checks the
reservation and replays all 20 intervals of the division test.

These checks concern the arithmetic of the written argument. They do
not give a Lean proof of the geometric reductions. The matching failure
and the exact sponsor threshold remain open.
