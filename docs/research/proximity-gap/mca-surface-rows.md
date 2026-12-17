# A linear dependence on value degree for Grand MCA

Consider $M$ distinct constant labels $z_i$ and polynomials $P_i(X)$ of degree at most $D\ge1$ over an algebraically closed field $\kappa$ of characteristic $p$. Suppose all $(z_i,P_i(X))$ lie on a geometrically integral plane curve over $\overline{\kappa(X)}$ of total degree $j$ and value degree $d\ge2$. Assume
$$
                         p>4d(d-1)D.
$$
At each of $n$ distinct sites prescribe an affine received line $L_x(Z)$ and suppose each row hits at least $A>D$ times. Then
$$
 \boxed{ M\le\max\left\{5(d-1)(2j-d),\ \frac{jn-dD}{A-D}\right\}. }       \tag{1}
$$
In fact above the first term the equation descends to $\kappa(X)$ and its field is a constant extension in $X$, even without hits. With hits one then has the sharper inequality (8) of [the constant-cover proof](mca-constant-cover.md). This is a written proof. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaSurfaceRows.lean) checks the final arithmetic from the geometric inequalities. The full Grand MCA threshold remains open.

## 1. Why use a surface?

The polynomial rows are rational components in distinct fibres of one projection of a surface. The other projection lets us measure their cost. In the earlier argument we used a single linear functional on a normalized algebra to detect these components. Bounding the total cost through the discriminant of a branch curve lost a factor of the value degree.

Here we use the change of Euler characteristic of the fibres themselves. Even after resolution a chosen component has a cost bounded by that change. A fibre can have other components of high multiplicity. The point that makes them affordable is that on a good fibre **each multiple component meets our chosen component at most at one distinct point**. Finally we restrict a whole sequence of linear systems to the other projection. A component with low cost is fixed in many of those systems, so we can count it even when a particular system fails to detect it. Section 7 gives a reason to expect linear dependence on $d$. We make no general priority claim.

## 2. Getting below the characteristic

Write $b=(d-1)(2j-d)$ and assume $M>5b$. In [the clipped height comparison](mca-constant-cover.md#2-descent-and-height) use total and value caps
$$
 e=2d,\qquad h=
 \begin{cases}
 \max(j+2,3j-4)&d=2,\\
 4j-2d&d\ge3 .
 \end{cases}
$$
In each case $h\ge e,\ h-j\ge e-d$, and $d(2j-d)\le dh+(j-d)e\le5b$. The first bound covers descent from the kernel at the actual degrees, the second the absence of a proper cut. Thus the primitive equation $C$ descends. With $N',W,W'$ the multiplier count and the two value-exponent sums there, the weighted height satisfies $\delta N'\le D(W-W')$. For $d=2$,
$$
 5N'-(W-W')=8h-18j+18>0.
$$
For $d\ge3$,
$$
 6(5dN'-2(W-W'))=d\big((12d+60)j-11d^2-33d+26\big)>0.
$$
Therefore $\delta\le5dD/2$.

Let $S$ be the finite normalization of $\mathbf P^1_X\times\mathbf P^1_Z$ in the field of $C$. The [trace determinant comparison](mca-constant-cover.md#3-the-normalized-algebra) gives discriminant bidegree $(2H,2J)$ with
$$
 2H\le(2d-2)\delta-d(d-1)D\le4d(d-1)D<p,\qquad 2J\le b.
$$
When $H=0$ the degree-zero bundle argument at the end of §4 there gives the desired constant extension. Suppose $H>0$. Call a label good if the binary $Y$-discriminant of $C$ is generically nonzero on its scalar fibre. We lose at most $b$ labels. Each remaining row supplies a multiplicity-one, degree-one component on the fibre by the étale order argument of §3 there. The fibre on $S$ is reduced.

## 3. The two projections

Take a [smooth projective resolution](https://stacks.math.columbia.edu/tag/0BGJ) $Y\to S$ minimal over $S$. One can [contract](https://stacks.math.columbia.edu/tag/0C2I) exceptional smooth rational curves of square $-1$ successively, with the map descending and Picard number decreasing. Use $U,F$ for pullbacks of the point classes of the $X,Z$ lines. Write $K_Y$ for a canonical divisor. Then
$$
 U^2=F^2=0,\quad UF=d,\quad
 R\sim K_Y+2U+2F,\quad RU=2J,\quad RF=2H .
$$
Here $R$ is the effective Jacobian divisor of the generically separable map to the product. The last two equalities follow by adjunction. Indeed the general fibres avoid the exceptional locus and have structure sheaf Euler characteristics $d-J,d-H$ by restriction of the finite algebra bundle. Both pullbacks are nef, meaning they have nonnegative intersection with every curve. So is $R$. By effectivity only negative curves need checking. For an integral curve $B$ with $B^2<0$ adjunction gives $K_YB\ge-2-B^2\ge-1$. If $(U+F)B>0$ this suffices. Otherwise $B$ is exceptional over $S$ by finiteness, so the only negative case, a smooth rational exceptional curve of square $-1$, has been excluded.

Factor the scalar projection by [Stein factorization](https://stacks.math.columbia.edu/tag/03H0) as
$$
                      Y\xrightarrow{f} T\longrightarrow\mathbf P^1_Z .
$$
Here $T$ is a smooth projective curve with function field the relative algebraic closure of $\kappa(Z)$ in the field of $C$. Write $a$ for its degree over the scalar line and $l=d/a$. The base change is separable and tame since $a\le d<p$. Write $\tau$ for its different degree. Then $l\tau\le2J$ by discriminant transitivity in the tower through $\kappa(T)(X)$ at the base divisors $Z=z$. Indeed the intermediate discriminant is unchanged by adjoining $X$, and the top discriminant contains at least $l$ copies of the intermediate discriminant by the trace determinant formula in a tower. In particular $T$ is unramified over good labels.

The generic scalar fibre is smooth even over the imperfect field $\kappa(Z)$. It is regular by localization and agrees with the generic fibre on $S$. Away from the trace discriminant it is étale over the $X$-line. Closed points on the discriminant there have degree at most $2H<p$, and the further residue degrees upstairs are at most $d<p$. Thus both extensions are separable. At a closed point with separable residue, regularity implies smoothness over the field. After Stein factorization the smooth generic fibre is geometrically connected. Write $g$ for its genus. Then $a(1-g)=d-H$. Also $l>1$, since otherwise the field is already $\kappa(T)(X)$ and $H=0$.

Write $e$ of a variety for its compactly supported $\ell$-adic Euler characteristic with $\ell\ne p$. Put
$$
 V=\chi(\mathcal O_Y)-d+H+J,\qquad
 D_t=e(Y_t)-(2-2g)\quad(t\in T).
$$
For smooth projective $Y$ the degree of $c_2(T_Y)$ equals $e(Y)$ by self-intersection of the diagonal, whose normal bundle is $T_Y$ and whose self-pairing computes the alternating trace of the identity by Künneth and duality. [Riemann–Roch](https://stacks.math.columbia.edu/tag/02UO) for the structure sheaf gives
$$
              e(Y)=12\chi(\mathcal O_Y)-K_Y^2=12V+4(d-H)-4J-R^2 .
$$
On the smooth open of $f$, the local systems in degrees zero and two are constant up to Tate twist since the fibres are geometrically connected. Apply the [Grothendieck–Ogg–Shafarevich formula, Theorem 1.3.1](https://www.math.uchicago.edu/~ngo/PCMI.pdf#page=5) in degrees zero, one and two, adding the omitted fibres by proper base change. Riemann–Hurwitz gives $e(T)=2a-\tau$. Hence
$$
 e(Y)=(2-2g)(2a-\tau)+\sum_t D_t+\sum_t {\rm Swan}_t(R^1f_*\mathbf Q_\ell).
$$
The Swan term enters positively since degree one is subtracted. There is no tame monodromy assumption. Using $l\tau\le2J$ gives
$$
                    \sum_t D_t+R^2\le12V-4J+(2-2g)\tau\le12V.      \tag{2}
$$

## 4. Paying for a row on a singular fibre

First $D_t\ge0$ for every $t$. For a reduced projective curve $B$ with normalization length $\delta$ and branch counts $b_x$, additivity and the normalization sequence give
$$
 e(B)=2\chi(\mathcal O_B)+2\delta-\sum_x(b_x-1)\ge2\chi(\mathcal O_B).
$$
Nilpotents do not affect $e$. For this sign check alone contract vertical $(-1)$-curves over $T$ until relatively minimal. Each inverse blowup adds one to the affected fibre's Euler number. On this model let $G$ be a full fibre and $B$ its reduction. It has $p_a(G)=g$ by flatness over the regular curve. If reducible, each component has negative square since the fibre is connected and intersects its components in zero. By relative minimality and adjunction the canonical divisor $K$ intersects each component nonnegatively. Also $B^2\le0$ by the fibre intersection form. Thus $2(g-p_a(B))=K(G-B)-B^2\ge0$. If $G=mB$ is supported on an irreducible curve, $B^2=0$ and $g-1=m(p_a(B)-1)$ imply the same conclusion, including the genus-zero case. The sign follows.

Return to $Y$ minimal over $S$. Over a good label choose the row component $C_i$ on $Y$, and for this paragraph denote it by $C'$. Its nonconstant degree-one map to the $X$-line is finite birational onto a normal curve, hence an isomorphism. At the corresponding point of $T$ the full fibre is
$$
                      G=C'+\sum_a m_a B_a.
$$
The base is unramified here. Every $B_a$ with $m_a>1$ is exceptional over $S$ since the fibre there was reduced. It has $K_YB_a\ge0$ by minimality. Moreover it maps to one $X$-point, so it meets $C'$ in **at most one distinct point**, regardless of tangency. By adjunction and $UC'=1,\ FC'=0$ we have
$$
                 RC'=-(C')^2=\sum_a m_a B_a C'>0.
$$
The strict inequality follows from connectedness and $l>1$, since the full fibre has degree $l$ over the $X$-line.

We claim $D_t\ge RC'$. Write $\delta_a$ for the normalization length of $B_a$ itself and $b_x$ for branches of $G_{\rm red}$. By summing Euler numbers of the normalizations and using $K_Y G=2g-2$,
$$
 D_t-RC'=\sum_a\big((m_a-1)K_YB_a-B_a^2+2\delta_a\big)
                         -\sum_x(b_x-1).                            \tag{3}
$$
The excess branches within an individual component cost at most $\delta_a$. At a point on several distinct components the rest costs at most the number of meeting pairs. We show that the negative squares cover these distinct pair contacts.

Take a connected block of $k$ components of the residual support, that is, after deleting $C'$. Let $I=\sum_{a<c}B_aB_c$ within this block, so $I\ge k-1$. From $G B_a=0$,
$$
 \sum_a(-B_a^2)=
 \sum_{a<c}(m_a/m_c+m_c/m_a)B_aB_c+\sum_a C'B_a/m_a.
$$
The first sum pays at least $2I$, with at most $I$ needed internally. In the second sum the simple components pay all their contacts with $C'$. The shortfall per multiple component is strictly less than one, because a component having any contact contributes a positive amount and has only one distinct point of contact. The total shortfall in the block is strictly less than $k$, and the internal surplus is at least $k-1$. The left side and the number of distinct contacts are integers, so the block pays in full. This proves (3) is nonnegative without any bound on exceptional multiplicities.

Choose one such component per good label. These labels give distinct fibres over $T$. If $M_g$ denotes their number and $C_{\rm sum}=\sum_i RC_i$, we obtain from (2)
$$
                   0<M_g\le C_{\rm sum}\le12V-R^2.                 \tag{4}
$$
Here $M>5b$ ensures $M_g>0$. In particular $V>0$.

## 5. A filtration by the other projection

For positive integers $t$ put $L_t=R-tU-F$, $h_t=h^0(Y,L_t)$. Serre duality gives $h^2(Y,L_1)=0$ since $K_Y-L_1=-U-F$ has negative intersection with $U$. Surface Riemann–Roch gives $\chi(L_1)=\chi(\mathcal O_Y)+H+J-d=V$. Thus $h_1\ge V>0$. Let $N$ be the last index with $h_N>0$, finite because $L_t F=2H-td$. Put $r_t=h_t-h_{t+1}$, and for $t\le N$ write $L_t$ as its fixed divisor plus the movable part $M_t$. Write $m_t=M_t U$.

All $M_t$ are nef since their systems have no fixed curve. The fixed divisors increase with $t$, since adding a variable fibre of the $X$ projection embeds sections at $t+1$ into the system at $t$. Thus, with inequalities meaning effectivity up to linear equivalence,
$$
                  R\ge M_1+U+F,\qquad M_t\ge M_{t+1}+U.
$$

On the generic $X$-fibre the restriction has rank $r_t$. Indeed for each general closed fibre its kernel consists of sections vanishing there, of dimension $h_{t+1}$, and generic base change gives the same rank at the generic point. Removing the fixed divisor preserves the rank. The generic curve is geometrically integral by the hypothesis on the plane curve. Its projective model is regular by localization, and geometric integrality follows also by embedding affine coordinate rings after base extension into the extended function algebra. It is Gorenstein, of arithmetic genus $g_X=1+J-d$. The restricted bundle of $L_t$ is $\omega_U(F)$ by adjunction, so $r_t\le g_X-1+d=J$.

We have $m_t\ge2r_t-d$. Indeed in the nonspecial case Riemann–Roch for the restricted movable bundle gives $m_t\ge r_t+J-d$. In the special case with $r_t>0$, Clifford's inequality gives $m_t\ge2r_t-2$. For this last inequality, after extending the base field take bases of sections of the bundle and its canonical complement with distinct vanishing orders in each basis at a smooth point. Their products give at least the sum of the two dimensions minus one distinct orders, bounded by $g_X$. Riemann–Roch and duality give the assertion. This argument only uses geometric integrality and the dualizing line bundle. The case $r_t=0$ is immediate.

Intersect each effective difference above with the sum of the two nef divisors whose squares are being compared. Telescoping gives
$$
 \begin{aligned}
 R^2 &\ge 2J+m_1+2H+M_1F+\sum_{t=1}^{N-1}(m_t+m_{t+1})\\
     &=2\sum_{t=1}^N m_t+(2J-m_N)+2H+M_1F\\
     &\ge 4h_1-2Nd+d+Nd+(N-1)d=4h_1 .
 \end{aligned}
$$
Here $m_N\le L_N U=2J-d$, $2H\ge Nd$ and $M_1F\ge(N-1)d$. By (4), $C_{\rm sum}\le8h_1$.

Finally each chosen component with $RC_i<t$ has negative intersection with $L_t$ and is fixed in the system. Intersecting the fixed part with $U$ bounds their number by $2J-d-m_t\le2(J-r_t)$. Summing the counts of the remaining components over $1\le t\le N$ costs at most $\sum_i RC_i$. Thus
$$
 N M_g\le C_{\rm sum}+2NJ-2h_1\le 6h_1+2NJ\le8NJ.
$$
Consequently $M\le b+8J\le5b$, a contradiction. This forces $H=0$ as required. Applying [the intersection bound](mca-constant-cover.md#5-intersections-in-both-directions) to **all** original labels finishes (1).

## 6. Full column rank at the four BLS test points

Suppose the rows are nonjoint witnesses, and an equation of total degree at most $J_0$ and value degree at most $m\ge2$ covers them. Assume $p>4m(m-1)D$. By factoring over the algebraic closure, (1) and [the graph and line estimates](mca-constant-cover.md#6-rank-required-of-any-counterexample) give
$$
 M\le m(n-A+1)+J_0K_m,\qquad
           K_m=\max\{10(m-1),n/(A-D)\}.                            \tag{5}
$$
Indeed $5(d-1)(2j-d)\le10(m-1)j$, the total degrees of all components sum to at most $J_0$, and at most $m$ nonvertical lines occur. Vertical lines cost one each. For an interleaved family, choose one support per label and project the rows by a common linear combination preserving nonjointness. The forbidden combinations form at most $p$ proper linear subspaces, which cannot cover the nonzero vectors over $\mathbb F_p$ by counting.

Take $n=2^{30}$, $D=k-1$ and $B=\lfloor P_{\rm BLS}/2^{128}\rfloor$. At $B+1$ bad labels, the columns $z_i^a P_i(X)^c$ with $a+c\le J_0,\ c\le m$ must be independent whenever the right side of (5) is at most $B$. The table gives sufficient $J_0$ rounded down to two significant digits.

| Rate | Agreements | $m=3$ | $m=100$ | $m=10^6$ | $m=2^{59}$ |
|---|---:|---:|---:|---:|---:|
| 1/2 | 553650580 | $24\cdot10^{35}$ | $15\cdot10^{34}$ | $15\cdot10^{30}$ | $26\cdot10^{18}$ |
| 1/4 | 281018368 | $18\cdot10^{35}$ | $15\cdot10^{34}$ | $15\cdot10^{30}$ | $26\cdot10^{18}$ |
| 1/8 | 146800640 | $18\cdot10^{35}$ | $15\cdot10^{34}$ | $15\cdot10^{30}$ | $26\cdot10^{18}$ |
| 1/16 | 73400320 | $90\cdot10^{34}$ | $15\cdot10^{34}$ | $15\cdot10^{30}$ | $26\cdot10^{18}$ |

These are necessary ranks. We do not know how to force a dependence at those degrees. In particular (5) alone does not certify safety at the test points.

There is also a bound with **no separate value cap**. For total degree $J_0$ under $p>4J_0(J_0-1)D$, each nonlinear component of total degree $j$ costs at most $j\max(n,5(J_0-1))$. Indeed
$$
 (d-1)(2j-d)\le j(j-1)\le j(J_0-1),
$$
and $A-D\ge1$. Each line costs at most $n$. Summing gives
$$
                   M\le J_0\max(n,5(J_0-1)).                     \tag{6}
$$
At the BLS scalar prime this excludes all equations through total degree **5,551,489,667,142,660,843** for $B+1$ bad labels, at every prize rate and every $A\ge k$. This is the largest integer with $5J_0(J_0-1)\le B$. The rank test concerns the witnesses alone and supplies no agreement gain without an independent upper estimate for their rank.

## 7. The value degree cannot be removed

### A test on the actual sponsor grids

Let $L=B+1$ and take **any** such family at the BLS prime with $A>D$, including each of the four [proved failures](../../../ArkLib/Research/ProximityGap/Frontier/SponsorPaddedDeepMca.lean) at its own agreement count. Put $m=2^{59}$ and
$$
 J_1=\left\lfloor\frac L{m+1}+\frac m2\right\rfloor
     =267600769879014090550.
$$
There are $(m+1)(J_1+1)-m(m+1)/2>L$ columns under these caps. Thus some nonzero polynomial over the ground function field vanishes on the rows. Factoring there gives a component of degree $j$, value degree $d$ and population $M$ with
$$
                    M/j\ge L/J_1>0.998m .
$$
This exceeds $n$ and excludes lines and nonlinear graphs. The component is geometrically integral. In fact the characteristic exceeds $J_1$, so geometric factors of a ground irreducible polynomial are distinct and conjugate. One can see reducedness by using a nonzero partial and separability over the field in the other variable. A purely inseparable extension cannot introduce distinct new components. For $c\ge2$ conjugates all the ground points would be on each of them. Intersect two of bidegree caps $(j/c,d/c)$ in total and value degrees. Their resultant gives $M/j\le(2j-d)d/(jc^2)\le m/2$, impossible. Thus (1) applies and forces $d>2^{55}$.

This shows why plain dimension counting can miss the threshold. At these large value degrees, failure examples themselves support a component with population per unit degree almost as large as the cap. The selected component may cover only a subset of the original rows.

### A growing obstruction on smooth grids

Even allowing primes to grow, no uniform bound of the form
$$
                  M/j\le C/\gamma+f(d),\qquad f(d)=o(d),
                  \quad\gamma=(A-D)/n
$$
can hold for all integral nonlinear components. Let $n$ be a sufficiently large power of two and $k=n/2$. In $\mu_n=\langle\zeta\rangle$ designate $b_1=\lfloor\sqrt n/2\rfloor$ sites $\zeta^i$ for $1\le i\le b_1$. Put $r_1=\lfloor b_1/2\rfloor$. Choose $k-r_1$ fixed sites avoiding these sites and 1. Extend them by every $r_1$-subset of the designated sites to form sets $T$. Take
$$
 P_T=X^k-\prod_{t\in T}(X-t),\qquad z_T=P_T(1).
$$
The received pair is $(x^k,0)$ away from 1 and $(0,1)$ at 1. Exactly $T\cup\{1\}$ are hits. The slope has $k$ zeros and a one there, proving nonjointness.

The labels are distinct in characteristic zero. After removing the common product compare the products of $1-W^i$ on the two subsets. Their degrees are below $n/2$. After cancelling the common factors the least remaining exponent occurs on only one side. Their difference cannot vanish at a primitive root, since $W^{n/2}+1$ is irreducible by Eisenstein after translation. For each $n$ exclude primes dividing any of the finitely many nonzero integer resultants of these differences with $W^{n/2}+1$. Arbitrarily large primes supporting the grid remain. Take an even integer divisible by all excluded and all small primes. Any prime divisor of its $(n/2)$-th power plus one is outside that set and the integer has order $n$ there. We may therefore impose the characteristic tests below.

Now $L=\binom{b_1}{r_1}$ grows faster than every power of $n$. Repeat the preceding interpolation and factor argument with $m=n^2$ and $J_1=\lfloor L/(m+1)+m/2\rfloor$, imposing $p>\max(J_1,4m(m-1)D)$. We get $M/j\ge(1-o(1))m$, larger than $m/2$ and $n$, so again the chosen factor is geometrically integral with $2\le d\le m$. But $1/\gamma=n/2$ and $\max_{2\le d\le m} f(d)=o(m)$ as an upper bound. This contradicts the proposed estimate. The relative gap tends to zero here. We have shown sharp order of growth, without identifying the optimal constant in (1).

## 8. Checks

[The verifier](../../../scripts/probes/probe_mca_surface_rows.py) runs with Python 3.10 or later and assertions enabled. It checks the height formulas by summation, the rank and converse bounds by rational arithmetic, and all 352,716 labels in a length-512 variant with 21 designated sites and 10 selections over the Goldilocks prime. It also checks 37,448 finite layer profiles and 108,656 integral intersection configurations on connected blocks with up to four components. The latter tests vary multiplicities and contacts with the section, with internal edges of weight one. They check the inequalities used in the proof. Resolution, the Euler formula and the moving-part argument are written inputs.
