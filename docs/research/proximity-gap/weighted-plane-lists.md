# A list bound in packed affine dimension 24

At **549,441,955 agreements**, any list exceeding the BLS scalar budget at half rate must have packed affine dimension at least **25**. The proof combines a weighted version of the [graph incidence method](affine-list-incidences.md) with repeated Taylor sections. It strengthens [counting by affine dimension](saturated-list-pencils.md#what-a-low-dimensional-list-can-contribute) by tracking the number of constant sites after each section. This is a written result with an [exact arithmetic verifier](../../../scripts/probes/probe_weighted_plane_lists.py). The unrestricted list threshold remains open.

## Statement

Let $n=2^{30}, D=2^{29}-1, A=549453955, N=n-D=536870913, g=A-D=12583044$.
On **any injective grid** of size $n$, for any center, the number of distinct degree-at-most-$D$ messages in a fixed affine flat of dimension at most 24 with at least $A$ hits is at most
$$
 148815787457018955485214305235063633049
 <154095187621958656428822154526901524485=B.
$$
This holds in characteristic zero or greater than $10^{15}$, in particular at the BLS scalar prime with budget $\lfloor p/2^{128}\rfloor=B$. At the lower threshold $A=549441955$, the same argument gives the upper bound $152255763142679648965701991456426719175<B$. Section 5 specifies both choices of parameters.

For positive finite interleaving width $h$ over a field $F$, send $(f_0,\ldots,f_{h-1})$ to $\sum_{j=0}^{h-1}T^jf_j$ over $F(T)$ with $T$ transcendental. Pack the center in the same way and take affine dimension over $F(T)$. Equality at a site and distinctness are preserved. We can extend to an algebraic closure for all geometry. All the affine flats and varieties below live in the coefficient space of polynomials of degree at most $D$. A list is finite since each choice of $D+1$ hits determines at most one polynomial.

## 1. The plane obtained by shortening

For any positive-dimensional affine flat let $c$ count all sites constant on it, including misses. Write $E=D-c$. Subtract a fixed member and divide by the product of the $c$ grid factors. The remaining $N+E$ evaluations are nonconstant, and each listed member has at least $g+E$ hits on the transformed word. Each proper hit section is affine of codimension one. Its residual degree in the original space is at most $E$. Put $I(E)=(N+E)/(g+E)$, decreasing in $E$. Thus a line has at most $\lfloor I(0)\rfloor=42$ listed members.

In an affine plane $E\ge1$, each remaining site gives an affine line. At most $E$ sites give any one line, since the difference of two distinct members on it divides by the common factors to a nonzero polynomial of degree at most $E$ vanishing on those sites. Use coordinates in which the lines are graphs $v=xu-y$, possible over our infinite extension. Dualize each distinct line to $P=(x,y)$ and assign weight $w_P$ equal to its site count divided by $E$. A listed message $(u,v)$ gives a distinct dual line $y=ux-v$. We have
$$
 0<w_P\le1,\qquad \sum_P w_P=L=(N+E)/E,\qquad
 \sum_{P\in l}w_P\ge r=(g+E)/E
$$
for every such dual line $l$. At most 42 such lines pass through any weighted point by the line bound. We need the number $M$ of dual lines.

## 2. Weighted incidence lemma

For integers $q\ge2,e\ge1,d\ge43$ with $d$ below the characteristic in positive characteristic, put
$$
 C(k)=k(e+1)+\binom{k}{2},\quad H=C(q)/q,\quad
 \delta=(q-1)/(2H),\quad s=2\delta/(1+2\delta/3).
$$
Suppose
$$
 (e+1)\binom{d+2}{2} > L C(q)+e+q,\qquad qr>d.
$$
Then
$$
 \boxed{\displaystyle M\le
 \frac{(e+1)L+d(d-1)}{r(1-\exp[-s(qr-d)])}.}                    \tag{1}
$$
The same estimate holds with an upper bound for $L$ and a lower bound for $r$.

### Assigning integer contact orders

For each $P$ write $w_PC(q)=C(k)+t(e+1+k)$, with $0\le k\le q-1$ and $0\le t\le1$. The fractional choice is order $k$ or $k+1$ with probability of the latter $t$. Its Laplace transform satisfies
$$
 e^{-sk}(1-(1-e^{-s})t)\le \exp(-sq w_P).                       \tag{2}
$$
Indeed $e^s-1\le s+s^2/[2(1-s/3)]=s(1+\delta)$, by bounding the ratios of the terms after the quadratic. Also $1-e^{-s}\ge s(1-\delta)$ by $e^s-e^{-s}\ge2s$. The function on taking the negative logarithm on the left of (2) is convex. For $k\le q-2$ its tangent at zero majorizes the required affine lower bound $s[C(k)+t(e+1+k)]/H$ at both ends. At zero this uses $C(k)\le kH$, and at one it uses
$$
 C(k+1)/H-k=1-(k+1)(q-1-k)/(2H)\le1-\delta .
$$
For $k=q-1$ the tangent at one agrees with the lower bound there, and its slope $e^s-1$ is at most $s(e+q)/H=s(1+\delta)$. This proves (2).

Round the fractional probabilities jointly. Pick any two fractional entries and move them along the segment preserving the sum of their costs, choosing between the endpoints with probabilities giving their current entries in expectation. At least one becomes integral. For each fixed line the product over its weighted points of the left sides of (2) is concave along this segment. It is affine or constant if at most one moving entry occurs, and otherwise the two affine factors have opposite slopes. Thus its conditional expectation cannot increase. Round a last fractional entry up, which can only decrease each product and adds at most $e+q$ cost. The resulting integer orders $m_P$ satisfy
$$
 \sum C(m_P)\le LC(q)+e+q,\qquad
 \mathbb E\exp(-s\sum_{P\in l}m_P)\le \exp(-sqr).
$$
By Markov's inequality the expected number of lines with total order exceeding $d$ is at least $M(1-\exp[-s(qr-d)])$. Fix a rounding attaining this many and call those lines good.

### Interpolating the good lines

Choose a nonzero polynomial $Q(x,y,z)$ of total degree at most $d$ in $x,y$ and separate degree at most $e$ in $z$, with
$$
 Q(x_P+T,y_P+zT,z)=0\bmod T^{m_P}
$$
as a polynomial in $z$ for each $P$. The coefficient of $T^j$ has degree at most $e+j$ in $z$, so the cost is at most $C(m_P)$ independent linear conditions. The dimension inequality gives existence. On a good line with slope $z_0$, the degree-$\le d$ restriction with $z=z_0$ therefore vanishes identically. Points on that graph have distinct abscissae.

### Counting the exceptional points

Let $D_z=\partial_x+z\partial_y$. Replace $Q$ by the product of its distinct irreducible factors. This retains the identical vanishing on all good lines since the restricted polynomial ring is a domain. Split this product as $A_0 A_1$ according as $D_z$ kills a factor or does not. Write $d_i=\deg_{x,y} A_i,\ e_i=\deg_z A_i$, using degree zero for a unit. Thus $d_0+d_1\le d,\ e_0+e_1\le e$.

For $A_0$, in the variables $x,b=y-zx,z$ the derivative is ordinary $x$-differentiation. The degree bound implies $A_0$ depends only on $b,z$. At $P$, its value as a polynomial in $z$ has at most $e_0$ roots unless identically zero. In the latter case $b-y_P+zx_P$ divides it. The factors for distinct $P$ are distinct, each of $x,y$-degree one, so at most $d_0$ exceptional points occur. The total weighted incidence count contributed by lines vanishing on $A_0$ is at most $e_0L+42d_0$.

For nonunit $A_1$, the polynomials $A_1,D_z A_1$ are coprime over the rational function field in $z$. Each irreducible factor remains irreducible there by primitivity, and its nonzero derivative has strictly smaller $x,y$-degree. The product rule gives the claim. For each $P$, let $\lambda_P$ be the first order of $T$ with nonzero polynomial coefficient in $A_1(x_P+T,y_P+zT,z)$. This is finite, as identical vanishing would give the removed pencil factor $y-y_P-z(x-x_P)$. There are at most $e_1+\lambda_P$ good slopes at $P$ coming from $A_1$, by taking the first nonzero coefficient.

At $\lambda_P\ge2$, the local intersection length of $A_1,D_z A_1$ at $P$ over the field with indeterminate $z$ is at least $\lambda_P-1$. Indeed quotient further by $y-y_P-z(x-x_P)$. The two restrictions have orders $\lambda_P,\lambda_P-1$ since the second is the derivative of the first in $T$. The quotient length is $\lambda_P-1$. Bézout gives
$$
 \sum_P(\lambda_P-1)_+\le d_1(d_1-1).
$$
Consequently lines vanishing on $A_1$ contribute at most $(e_1+1)L+d_1(d_1-1)$, using $w_P\le1$. This upper bound also suffices when $A_1$ is a unit. Every good line vanishes identically on at least one product. Since $d\ge43$,
$$
 42d_0+d_1(d_1-1)\le d(d-1).
$$
Every good line contributes at least $r$ in weight. Combining with the rounding count proves (1).

## 3. Sections of arbitrary varieties

A polynomial cut of an affine flat can have singular components. We first give a recursive bound that survives such cuts. This is where working with a variable Taylor center as in [Taylor reconstruction](taylor-span-rank.md) is useful.

Work over an algebraically closed constant field, and let $Z$ be irreducible of dimension $i>0$. Normalize the sum of the local multiplicities of $Z$ at listed points by $\deg Z$. A bound of 1 suffices for dimension zero. Local multiplicity means Hilbert–Samuel multiplicity, and degree means the degree of the projective closure. Count constant sites on the entire variety, so every positive-dimensional section component inherits at least these constants.

The same shortening as for flats is an affine linear isomorphism on the affine span onto its image. It preserves dimensions, degrees and local multiplicities. Write $M$ for the number of listed points on this variety. Distinct targets have at most $E$ common remaining hits. Selecting $g+E$ hits per message, Cauchy–Schwarz on site populations gives
$$
 M^2(g+E)^2/(N+E)\le M(g+E)+M(M-1)E .
$$
For positive denominator this gives $J(E)=(N+E)g/[g^2-(N-2g)E]$, also for the normalized sum since every local multiplicity is bounded by the degree.

A proper polynomial cut of degree $V$ vanishing to order at least $\ell$ on the listed points multiplies the normalized bound for dimension $i-1$ by at most $V/\ell$. Projective Bézout bounds the sum of the degrees of the components with their section multiplicities by $V\deg Z$. Locally, for the equation in the $\ell$-th power of the maximal ideal, multiplication into the quotient modulo its $h$-th power factors through the quotient modulo its $(h-\ell)$-th power. The length of the section modulo that $h$-th power is thus at least the difference of the two lengths. Comparing leading Hilbert–Samuel coefficients gives section multiplicity at least $\ell$ times parent multiplicity.

The multiplicity associativity formula gives the sum over the section components weighted by generic lengths. This justifies the claim including singular points. Applying the same argument to each remaining site on its own listed subset and summing gives the incidence price $I(E)$.

For Taylor sections in dimensions $5\le i\le24$, put $s=i-1$. Since the divided variety lies in a polynomial space of dimension $E+1$, we have $s\le E$. At a smooth point of the divided variety the independent tangent polynomials, of degrees at most $E$, have invertible first $i$ Hasse derivative matrix over the field with indeterminate $X$. In a basis of distinct leading degrees its determinant has leading coefficient equal to the product of leading coefficients times their degree Vandermonde divided by $\prod_{j=0}^s j!$. All degree differences are nonzero in the field since $E\le D$ is below the characteristic in positive characteristic. Consequently the first $i$ jet slots are algebraically independent on the variety over this field. A nonzero relation expanded at that point would have a nonzero lowest form in the associated graded ring of the regular local ring, since its linear substitution is invertible.

Thus a nonzero jet polynomial of degree $V$ over this field vanishing to order $\ell$ in the slots at each target gives a proper cut of the above type. Clear denominators and extract one coefficient in $X$ nonzero on $Z$ before iterating. This keeps all components over the same constant field. Affine linearity of the jet substitution preserves the required vanishing for every coefficient.

## 4. Constructing Taylor sections

### Contact and local cost

We use the free substitution from [simultaneous interpolation](entropy-jets.md) and a family of determinant pivots from [Taylor ranks at arbitrary order](all-order-taylor.md).

Write $f^{[h]}(X)$ for the coefficient of $Z^h$ in $f(X+Z)$. The slots $Y_0,\ldots,Y_s$ represent these coefficients. Fix $1\le\ell\le m$. Use the caps $m=10^{12},V=mv,W=mw$ with $v,w$ as in the verifier. Take monomials $Y_0^b\prod_{h=1}^sY_h^{a_h}$ with $t=b+\sum a_h\le V,\ u=\sum h a_h\le W$, with coefficient polynomials of degree strictly less than
$$
 m(g+E)-(\ell-1)(g+s)-Et .
$$
A nonpositive cutoff contributes no coefficients. At each remaining site $(x,y)$ require zero modulo $T^m$ after the substitution
$$
 X=x+T,\qquad Y_0=y+T U_0,\qquad Y_h=U_{h-1}+T U_h\quad (1\le h\le s).
$$
For a hit of $f$, translate the $U$'s by the Hasse jets at $X$ of $(f-y)/(X-x)$. For each order $h<\ell$, descend in jet weight among degree-$h$ Taylor coefficients around the jet of $f$. Here jet weight assigns index $j$ to an increment in slot $j$. Since the increment in slot $j$ is $T\Delta U_j+\Delta U_{j-1}$, with $\Delta U_{-1}=0$, any choice of the second term strictly lowers this weight. The matching coefficient of $U$-increments is $T^h$ times the desired coefficient plus terms from strictly higher weights, already zero. Thus it vanishes at the site to order at least $m-h$ after removing $T^h$. The coefficient as a polynomial in $X$ has degree strictly below $m(g+E)-(\ell-1)(g+s)-Eh\le(m-h)(g+E)$. Root counting at all hits proves it zero.

For a local rank upper bound allow all powers of $X$ (the support is closed under lowering the exponent of $Y_0$), translate the site to zero and work over the truncated $T$-ring. A block of type $j$ uses $Y_0Y_j^{s-j}$, costs $j$ in weight slack $z=W-u$ and gains $s$ orders in $T$. Perform the determinant calculation over the polynomial ring before reducing modulo $T^m$. Put $H_h=(-T)^hY_h,\ V_h=\sum_{p=0}^h H_p$, zero for negative indices. With $l=s-j$ use
$$
 (-T)^{-jl}\det(V_{j-a+b'})_{0\le a,b'\le l}.
$$
Subtract preceding columns in descending column order except for the first. Other columns now have entries $H_{j-a+b'}$. Every nonzero term has weight at least $jl$ because only the first column can decrease the initial sum $j(l+1)$, by at most $j$. At equality it uses first row and $H_0$ in that column. The diagonal gives $Y_0Y_j^l$ with coefficient one, while any other surviving permutation at equality has an index greater than $j$. Ordering by weight then the exponent vector from the highest index down makes this change triangular. Maximum weight increases by at most $j$. After substitution each $V_h$ has order $h+1$ by telescoping, giving order at least $s+1$ after division. Multiplying blocks with unused letters preserves triangularity and total degree. For each supported monomial choose blocks within its slack. The resulting vectors have unit triangular change-of-basis matrix over the truncated ring. A vector whose image has order at least $h$ contributes at most $(m-h)_+$ dimensions because all its multiples by $T^j$ with $j+h\ge m$ vanish.

Ignoring availability of $Y_0$, the fractional gain from buying cheapest blocks first is
$$
 L(a,z)=\min_{1\le j\le s}\frac{s}{j}
 \left(z+\sum_{h<j}\frac{j-h}{s-h}a_h\right).
$$
Indeed capacities are $a_h/(s-h)$ for $h<s$, unlimited at $s$. Pricing all blocks at $j$ with the indicated refunds bounds their number and gives equality for the marginal type. Truncate to $b$ blocks and round each allocation down, losing at most $s^2$ in gain. Each triangular basis element therefore costs at most $(m-b-\min(sb,L)+s^2)_+$ dimensions over constants, zero for $b\ge m$.

### Integral estimates

Let $U$ be uniform on the simplex of $s+1$ coordinates of sum one. Put $x=\sum_{j=1}^s wU_j/j,\ P=\mathbb E(v-x)_+,\ Q=\mathbb E(v-x)_+^2,\ U_* = vP-Q/2$. Normalize counts by $m^2$ times the real volume in $a$ of $u\le W$. The source count is at least
$$
 (g+E-(\ell-1)(g+s)/m)P-EU_*.
$$
Integrate the allowed coefficient width over the real support, rounding each coordinate down to see the lattice lower bound. Negative widths in the integral do no harm. Integration in $b/m$ gives this expression.

For the local rank put $J=s(s+1)/2$ and cover lattice points with $b<m$ by forward unit boxes, enlarging the weight radius to $W+J$ and dropping the total-degree cap. Inside a box with increments $\eta_h$ the slack grows by $J-\sum h\eta_h$. In each expression for $L$ the increase from the $a_h$'s inside the parentheses is at most $\sum h\eta_h$, so $L$ increases by at most $sJ$. Allow also $1+s$ for $b$ and $s^2$ for block rounding. On scaling the enlarged simplex down, the average cost can only increase by homogeneity of the gain. In units of $m$, integration in $t=b/m$ gives
$$
 \int_0^1(1-t-\min(st,L))_+\,dt
 =\frac{1+s(1-(1+1/s)L)_+^2}{2(s+1)} .
$$
Write $y_h=h a_h/m$, $z'=w-\sum y_h$. In the region with marginal type $j$ change coordinates to
$$
 u_h=(s-h+1)y_h/(s-h)\ (h<j),\quad
 u_j=(s-j+1)(z'-\sum_{h<j}y_h/(s-h)),\quad
 u_{j+1}=y_j-(s-j)u_j/(s-j+1)
$$
and the unchanged $y_{j+1},\ldots,y_s$. They are nonnegative of sum $w$. The inverse solves for the earlier $y_h$'s and $y_j$, giving exactly the marginal-type inequalities. Eliminating $u_{j+1}$ by the sum constraint, the inverse absolute Jacobian is
$\prod_{h<j}(s-h)/(s-h+1)\cdot1/(s-j+1)=1/s$.
Here $(1+1/s)L=\sum_{h\le j}\beta_h u_h/w$ for $\beta_h=(s+1)w/[h(s+1-h)]$. Thus the normalized rank is at most
$$
 R=\left(\frac{1+\sum_{j=1}^s\mathbb E(1-\sum_{h\le j}\beta_h U_h)_+^2}{2(s+1)}
       +\frac{1+s(J+s+1)}m\right)(1+J/W)^s .
$$
The verifier evaluates simplex moments by descending divided differences of $(t-x)_+^{s+d}/\binom{s+d}d$ for moment $d$. This follows by integrating between first and last knots at fixed sum of their barycentric weights and iterating the difference of primitives. For a repeated knot of divided-difference order $k$, use $\binom{s+d}k(t-x)_+^{s+d-k}$ before the final normalization. This is the signed derivative divided by $k!$.

Finally $S=(g+E)P-EU_*-(N+E)R$. For each profile $U_*+R>P$ is checked, so $S$ decreases with $E$. Where $S>0$, take $\ell=\lceil mS/((g+s)P)\rceil\le m$. Then the source strictly exceeds the summed rank and $V/\ell\le v(g+s)P/S$, which defines the section factor $P_i(E)$ in Section 5. Indeed $S\le gP$, and $(\ell-1)(g+s)P/m<S$ gives the strict inequality needed for a nonzero solution.

## 5. Returning to dimension 24

Use two different kinds of bounds. For arbitrary irreducible varieties use the degree-normalized local multiplicity estimates of Sections 3 and 4. For affine flats use the plane lemma and ordinary affine incidence. We never apply the plane bound to nonlinear surfaces.

The shortened Johnson estimate $J(E)$ increases on its range, while $I(E)$ decreases. Set $B_0=1$ and define $B_i=\max(J(t_i), I(t_i) B_{i-1})$ for $t_1,\ldots,t_4=0,298000,309000,309200$. For $E\le t_i$ use Johnson and otherwise apply incidence to the dimension-$(i-1)$ estimate. This proves $B_i$ for the first four dimensions.

For $5\le i\le24$ use the breakpoint $t_i$ and the jet price $P_i(E)$ from Section 4. Each row of `params` in the verifier records $(i,t_i,10w,100v)$. At the lower threshold $g=12571044$ use initial breakpoints $0,298000,307000,308000$ and decrease all later breakpoints by 3000, preserving $w,v$. Both thresholds satisfy $42g\le N<43g$.

The certificate checks $P_i(t_i)<I(t_i)$, and the positive denominator of $P_i$ decreases with $E$. On any variety with $E\le b$ the normalized bound for dimension $i\ge5$ is
$$
 G_i(b)=B_4\prod_{j=5}^{i}
 \begin{cases}
 P_j(b)&b<t_j,\\
 I(t_j)&b\ge t_j .
 \end{cases}
$$
In fact on a component with actual residual degree $E'\le b$ use the jet section if $E'\le t_j$ and ordinary incidence otherwise. Descendants have no larger residual degree. The script rounds each factor up to a multiple of $10^{-9}$. For $i=3,4$ take $G_i(b)=B_i$.

Partition $0,\ldots,D$ into blocks of 1000 through 1999999, followed by the whole remaining interval. On block $[a,b]$ let $F_2[a,b]$ be the floor of the best of $42I(a)$, $J(b)$ when valid, and (1) for the tested parameters with $L=(N+a)/a,\ r=(g+b)/b$ when $280000\le a<1300000$.

The verifier tries $2\le q\le12,1\le e\le20$, choosing the least $d\ge43$ satisfying the strict dimension inequality and discarding trials with $qr\le d$. Replace $\exp(-x)$ by the upper bound $1/(\sum_{j=0}^8 x^j/j!)$ for $x=s(qr-d)>0$. All tests are exact.

For $i=3,\ldots,24$ use
$$
 F_i[a,b]=\left\lfloor\min\left\{G_i(b),\
 I(a)\max_{[a',b']:\ b'\le b}F_{i-1}[a',b']\right\}\right\rfloor .
$$
The second term follows by counting nonconstant hits in the original flat. Each hyperplane section is itself a flat with residual degree no larger than $b$, so the prefix maximum applies. The first term applies because the original flat is smooth of degree one. Floors are taken only for integral populations.

## 6. Reproduction

From the repository root run `python3 -B scripts/probes/probe_weighted_plane_lists.py`. The verifier uses only the Python standard library. It checks the entire partition and asserts the final maximum for each threshold. The table gives selected maxima at 549,453,955 agreements.

| Dimension | Maximum | Block attaining the bound |
|---:|---:|---:|
| 2 | 1641 | 1184000–1184999 |
| 3 | 64134 | 1184000–1184999 |
| 12 | 13783253385435303343 | 1074000–1074999 |
| 23 | 3950937984901542071663966888823392617 | 1660000–1660999 |
| 24 | 148815787457018955485214305235063633049 | 1716000–1716999 |

Each row bounds the population of every flat of its dimension. Every smaller flat can be enlarged to dimension 24. Equivalently, an over-budget list at these parameters must have packed affine dimension at least 25.
