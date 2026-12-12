# Two complementary determinants for the Paley fourth trace

Let $p$ be an odd prime, $n=p+1$, $d=(p-1)/2$ and $\chi$ the quadratic character with $\chi(0)=0$. Fix an arbitrary $A\subset\mathbb P^1(\mathbb F_p)$ with $a=2h$ and $1\le h<d$. A point of the projective plane of binary quadratics is a nonzero form up to scalar. For a rational such point $Q$ set
$$
       U_A(Q)=\sum_{u\in A}\chi(Q(u)),\qquad v_Q=|U_A(Q)|.
$$
Use any nonzero lifts of the projective points. Changing the representative of $Q$ can reverse all the signs, preserving $v_Q$.

## Results and motivation

Taking a [common span](paley-shared-span.md) of many signed interpolation spaces can erase the pair information. Instead put two blocks of derivatives into one determinant and vary both blocks. The two root coordinates of a quadratic give the two column labels. At a rational split quadratic the vanishing of the determinant measures the absolute Gram entry. At a nonsplit quadratic the same determinant measures the analogous character sum over a conjugate pair. The latter measurements are essential to the global count.

Write $A'= \mathbb P^1(\mathbb F_p)\setminus A$. The construction gives a plane form $R_A$ of degree $M=h(d-h)$. For $2\le h<d$ it also gives $R_{A'}$ of degree $M'=(d+1-h)(h-1)$. We prove the following statements.

* For disjoint $A,B$, write $G(t,s)$ for the Gram matrix of the Paley columns on $A$, using homogeneous linear forms $T_t$ vanishing at $t$. On squarefree split forms $T_tT_s$ with $t,s\in B$, the order of $R_A(T_XT_s)$ at $X=t$ is $G(t,s)^2/4$. Thus
$$
             \operatorname{tr}(G^2)=a^2 |B|+
                4\sum_{t\ne s\in B}\operatorname{ord}_{X=t}R_A(T_X T_s).       \tag{1}
$$
* The two forms for complementary sources are coprime. For $2\le h<d$ their entire geometric intersection consists of **rational squarefree quadratics with $v_Q\ge3$**. The local intersection length at any rational squarefree quadratic is
$$
           I_Q(R_A,R_{A'})=\frac{v_Q^4-4v_Q^2+3\mathbf1_{v_Q\ {\rm odd}}}{48}.  \tag{2}
$$
* For every reduced plane curve $C$ of degree $L$, even one chosen using $A$, if $a\le n/2$ then
$$
       \sum_{\substack{Q\in C(\mathbb F_p)\\ Q\ {\rm squarefree}}}
             \left\lfloor v_Q^2/8\right\rfloor \ \le\ LM.                      \tag{3}
$$

These are written statements. They describe the locations and costs of intersections globally. Bounding their concentration on the prescribed pairs from a small $B$ is still open.

## A single plane polynomial

Let $N=d+h-1$ and $V(T)=(T(u)^N)_{u\in A}$ for a variable binary linear form $T$. Form the symmetric quotient
$$
       \mathcal S(T_1,\ldots,T_{2h})=
         \frac{\det[V(T_1),\ldots,V(T_{2h})]}
              {\prod_{i<j}[T_i,T_j]},
$$
with brackets denoting determinants of coefficient vectors. Each bracket divides the numerator because proportional columns give zero. These irreducible factors are pairwise nonassociate. The quotient is homogeneous of degree $d-h$ in each variable. Put
$$
                   R_A(TS)=\mathcal S(T,\ldots,T,S,\ldots,S)
$$
with $h$ copies of each. This symmetric biform of bidegree $(M,M)$ is the pullback of a unique plane form. Indeed, pullback is injective since every quadratic splits over the algebraic closure. Both spaces have dimension $\binom{M+2}2$.

For independent $T,S$ the value is, up to a nonzero factor, the determinant of the first $h$ Hasse derivatives in each block, divided by the cross bracket to power $h^2$. This follows by taking the coefficient of the lowest Vandermonde term within each cluster. The Hasse derivative of order $j$ is the coefficient of the $j$th power of the increment. In a local coordinate moving $T$ in the direction $S$ and $S$ in direction $T$, all normalization factors are units near the point in question.

Full confluence in one cluster gives
$$
                R_A(T^2)=c_A\prod_{u\in A}T(u)^{d-h},\qquad c_A\ne0.              \tag{4}
$$
In an affine chart the first $2h$ derivatives give a Vandermonde in the distinct source labels after factoring out the displayed powers and the factors $\binom Nj$. These are units because $2h-1\le N<p$. The homogeneous construction also covers infinity. The diagonal restriction proves coprimality for complementary sources. A common component would meet the discriminant conic by [Bézout's theorem](https://jmilne.org/math/Books/ectext6.pdf#page=21), while the two diagonal restrictions have disjoint zero sets.

## The local support in the two root coordinates

Fix a squarefree rational quadratic $Q=TS$. Use rational factors if it splits, and conjugate factors $S=T^p$ otherwise, where Frobenius acts on the coefficients. Let $\epsilon$ be one in the nonsplit case and zero otherwise. Let $a_t,a_s$ indicate membership of the respective roots in $A$ (both zero when nonsplit). Put
$$
 H=h-\epsilon,\quad \alpha=a_t+\epsilon,\quad \beta=a_s+\epsilon,\quad
 z=\alpha+\beta,\quad r=\max(0,(v_Q-z)/2).
$$
Here $v_Q\equiv z\bmod 2$. Work over the algebraic closure with parameters $x,y$ given by $(T+xS)(S+yT)$. These are local coordinates because the first variations $S^2,T^2$ are independent modulo $TS$.

**Contact formula.** Each occurring exponent pair dominates coordinatewise at least one of
$$
               (i(i+\alpha),j(j+\beta)),\qquad i+j=r,\qquad i,j\ge0.             \tag{5}
$$
When $v_Q\ge z$ every listed vertex has nonzero coefficient.

To prove this, expand the first derivative block at $x$ in derivatives at zero. Selecting $h$ distinct orders $I\subseteq[0,N]$ costs $c(I)=\sum_{\ell\in I}\ell-\binom h2$ powers of $x$. Its scalar factor is the determinant of $\binom{\ell}{k}$ for $\ell\in I,0\le k<h$. This is the Vandermonde in the orders divided by $\prod_{k<h} k!$, hence nonzero. The other block has the same rule in $y$.

Off the two endpoints, divide out $S(u)^N$ and use $Z=T(u)/S(u)$. The selected columns of order $\ell$ are proportional to $Z^{N-\ell}$ and $Z^\ell$. As $Z^{d+\epsilon}=\chi(Q(u))$ they become
$$
                  \sigma(Z)Z^{H-1-\ell},\qquad Z^\ell,
                  \qquad \sigma(Z)=\chi(Q(u)).
$$
For split roots the identity follows by taking the quotient of two signs. In the nonsplit case $Z=T(u)^{1-p}$ and $Z^{(p+1)/2}$ is the quadratic character of the norm. At an endpoint use the original homogeneous evaluations.

Call orders $0,\ldots,H-1$ low. If $q$ low orders are omitted in the first block, set $i=q-a_t\mathbf1_{H-1\notin I}$. Then $c(I)\ge i(i+\alpha)$. Without an endpoint in the split case the cheapest choice drops the last $q$ low orders and inserts the next $q$, costing $q^2$. With a first endpoint, retaining order $H-1$ raises the minimum to $q(q+1)$ by dropping the preceding $q$ instead. Omitting order $H-1$ costs at least $q^2>(q-1)q$ for $q>0$. In the nonsplit case there are $h-1$ low orders so $q+1$ higher orders are required, costing at least $q(q+1)$. Define $j$ analogously for the second block.

Suppose $v_Q\ge z$. The minority among the ordinary rows has size $H-a_t-a_s-r$. Seek a common polynomial of degree $<H$ in the two selected low spaces after removing the signs, vanishing on those minority rows. At an occupied zero require the constant coefficient to vanish, and at an occupied infinity the coefficient of $Z^{H-1}$. Each such condition is already counted if the corresponding order $H-1$ was omitted. Thus at least $r-i-j$ dimensions remain. A nonzero such polynomial gives a column dependence, after orienting the majority sign. A nonzero determinant therefore needs $i+j\ge r$. This proves the lower bound. For $v_Q<z$ it is vacuous.

At $i+j=r$ the minimizing order selections are unique. A dependence would give Laurent polynomials $f,g$ agreeing on the majority, with exponents respectively in $[-i-\epsilon,H-1]$ and $[0,h+j-1]$. Then $Z^{i+\epsilon}(f-g)$ has degree at most $h+r+\epsilon-1$, below the majority size $h+r+\epsilon$. Thus $f=g$ identically, and the common polynomial has degree below $H$. By the missing low powers and the endpoint equations it has zero order at least $i+a_t$ at zero and $j+a_s$ at infinity as a homogeneous polynomial of degree $H-1$. Indeed the maximal selected order is at most $2h-1<N$, so only order zero from the opposite block can survive at an occupied endpoint. The minority rows impose a further $H-a_t-a_s-r$ distinct zeros. These total $H$, forcing the common polynomial to vanish. When $H=0$ the two exponent ranges are already disjoint. The selected columns are independent. No other order selection has those costs, and multiplying by a local unit preserves all minimal coefficients.

For split roots outside $A$, the axis order is $r^2$, proving (1). In all cases minimizing the coordinate sum in (5) gives multiplicity at least $\lfloor v_Q^2/8\rfloor$. The qualification $v_Q\ge z$ matters. For $p=5$, $A=\{0,\infty\}$ the residual in finite root coordinates is proportional to their sum. It vanishes at $Q=U^2+2V^2$ even though $v_Q=0$ and $z=2$.

## Local lengths and total degrees

For an upper convex polygon $P$ obtained by adjoining the nonnegative quadrant to the convex hull of a finite list of exponent pairs on both axes and between them, write $e(P)$ for twice the area omitted from the quadrant. If two germs $f,g$ have supports in $P$ and finite intersection length $I$, then
$$
                               I\ge e(P).                                  \tag{6}
$$
Indeed in the complete local ring $O$ of the plane let $J=(f,g)$. Every element of $J^k$ has support in $kP$, so the monomials outside $kP$ contribute at least $k^2e(P)/2+O_P(k)$ to the length of $O/J^k$ by lattice point counting. But $J^i/J^{i+1}$ is generated by $i+1$ monomials in $f,g$ over $O/J$. Thus the length is at most $k(k+1)I/2$. Divide by $k^2$ and pass to the limit.

### Complementary sources

Assume $2\le h<d$. The complete quadratic character column is balanced for every squarefree rational $Q$ by [completion of the square](paley-parity-check.md#the-fourth-moment-for-signed-weights), so $U_{A'}(Q)=-U_A(Q)$. For $v=v_Q\ge2$ put $T_i=\lfloor(i+1)^2/4\rfloor$ and use the upper convex polygon generated by
$$
                      (T_i,T_{v-2-i}),\qquad 0\le i\le v-2.
$$
Both local supports lie in this polygon. For $v=2k$ the even indices give the $z=2$ boundary, with the odd indices its successive midpoints. The $z=0$ interior vertices $(i^2,(k-i)^2)$ are exactly those midpoints, and its endpoints lie farther out. For $v=2k+1$ the $z=1$ boundaries interleave after dropping the outermost point on each axis. In either case the slopes are nondecreasing since the successive horizontal widths $\lceil i/2\rceil$ are nondecreasing and the vertical drops are nonincreasing.

For even $v=2k$ the widths are those of (5) with $\alpha=\beta=1,r=k-1$, after merging collinear segments. For odd $v=2k+1$ pairs of equal widths, including a final zero-height strip, give twice the area $\sum_{i=0}^{k-1}(k-i)(2i+1)^2$. Summing trapezoids gives
$$
                     e(v)=(v^4-4v^2+3\mathbf1_{v\ {\rm odd}})/48,
$$
also valid with $e(0)=e(1)=0$. Hence $I_Q\ge e(v_Q)$.

Over the rational squarefree projective quadratics the [parity-check calculation](paley-parity-check.md#the-complete-sum) gives
$$
\begin{aligned}
 S_2=\sum_Q v_Q^2 &=(p-1)a(n-a),\\
 S_4=\sum_Q v_Q^4 &= ap^2+3a(a-1)p(p-1)+a(a-1)(a-2)(a-3)p\\
                  &\qquad -(n-a)a^4-a(a-1)^4.
\end{aligned}
$$
Over all quadratic classes the nonzero correlations for a quadruple, two pairs and four distinct sites are respectively $p^2,p(p-1),p$. Subtract the $n$ squares. For the second moment two different evaluations are independent before removing the squares. Precisely $a(n-a)$ squarefree forms have $v_Q$ odd, since exactly one root then belongs to $A$. Thus
$$
           \sum_Q e(v_Q)=\frac{S_4-4S_2+3a(n-a)}{48}
             =\frac{a(a-2)(n-a)(n-a-2)}{16}=MM'.
$$
By coprimality and Bézout this exhausts the entire geometric intersection. Every lower bound is exact and no other intersection remains, proving (2). In particular a geometric component of $R_A$ of degree $L$ meets $R_{A'}$ only on this rational set, with total length $LM'$.

### Contacts of a single determinant

The individual polygon $P_Q$ from (5) gives a different constraint. Summing the trapezoids of widths $2i+1+\alpha$ from $i=0$ through $r-1$ gives
$$
          48e(P_Q)=v_Q^4+(8-6z)v_Q^2-3z(2-z).
$$
The right side also vanishes in the exceptional balanced case. The split and nonsplit forms each contribute $S_2/2$ to the second moment. For the split half, sum the squares of all Gram entries by orthogonality, subtract the diagonal and divide by two. Similarly the split part of $\sum z v_Q^2$ equals
$\sum_{t\in A}\sum_{s\ne t}G(t,s)^2=a(a-1)(n-a)$ because the full row sum of squares for $t\in A$ is $p(a-1)$ and the diagonal square is $(a-1)^2$. The nonsplit part contributes $S_2$. We obtain
$$
        \sum_Q e(P_Q)=
        \frac{S_4+2S_2-6a(a-1)(n-a)-3a(n-a)}{48}=M(M+h).
$$
A plane form of degree $L$ with the same support restrictions everywhere and coprime to $R_A$ therefore satisfies $LM\ge M(M+h)$ by (6). Even equality of degrees $L=M$ forces a common component.

## Curves, restrictions and the remaining loss

Suppose $a\le n/2$. For $h=1$ the left side of (3) is zero. Otherwise $M'\le M$. On each geometric component of $C$ use whichever of $R_A,R_{A'}$ does not contain it. The local intersection length is at least the determinant's multiplicity there, so Bézout proves (3) after summing over components. For a source of arbitrary size use the smaller of it and its complement, deleting one point if necessary. This changes each absolute sum by at most one. For a reduced curve the elementary line count gives $O(Lp)$ rational points (separate rational line components and slice the rest). Consequently
$$
                       \sum_{Q\in C(\mathbb F_p)\ {\rm squarefree}} v_Q^2
                            \ll Lp |A|.
$$
For example, the unordered pairs $\{t,f(t)\}$ for a nonidentity rational map $f$ of degree $k$ lie on a curve of degree at most $k+1$, by pulling back a line along the map to the quadratic plane. Each unordered pair has at most two preimages, so the sum of squared Gram entries off the diagonal along this graph is $O((k+1)p|A|)$.

Using $|B|$ lines for a Cartesian family still costs $O(p|A||B|)$, too large when $|A||B|\ll p$. Nor do degree and divisibility together with only the jets at the prescribed split pairs exclude arbitrary signs. Indeed take disjoint finite sets $A,B$ with $2h|B|\le N+1$ and any table $w_{ut}\in\{\pm1\}$. By Hermite interpolation choose polynomials $\widetilde F_u$ of degree at most $N$ congruent to
$$
                       \frac{w_{ut}}{\chi(t-u)}(X-u)^N
                                    \pmod{(X-t)^{2h}}\quad(t\in B).
$$
The same alternating quotient for this vector of homogenized polynomials has the same degree bound and diagonal divisibility. At distinct $t,s\in B$, low-order dependence gives the lower support bound for the prescribed table. The boundary proof uses only derivative orders through $2h-1$ and the majority and minority signs, so all the split vertices there are attained. Even the all-positive table passes these local tests. The interpolation changes the global conditions away from $B$, including the nonsplit ones.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyJetArea.lean) verifies the trapezoid formulas and both totals given their moment inputs, using the equivalent centered fourth moment for the individual total. The [exact probe](../../../scripts/probes/probe_paley_jet_area.py) checks both area counts on all eligible projective sources for $p=5,7,11$ and expands the two-block determinant at split and conjugate pairs through $p=17$. The local determinant proofs, intersection argument and curve bounds are written mathematics.
