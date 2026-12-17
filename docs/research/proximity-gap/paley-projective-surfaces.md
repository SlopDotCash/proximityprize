# Signed discrepancy on projective surfaces

Fix an odd prime $p$ and projective sets $X,Y\subseteq\mathbb P^1(\mathbb F_p)$ of sizes $m,n\ge p^\beta$ with $0<\beta\le1/2$. Use arbitrary nonzero lifts and write
$$
 P(x,z)=\chi(\det[\widetilde x,\widetilde z]),\qquad
 D_{X,Y}(T)=\sup_{|f|,|h|\le1}
 \frac1{mn}\left|\sum_{x\in X,y\in Y}f(x)h(y)P(x,T(y))\right|.
$$
Real weights are chosen separately for every $T\in\mathrm{PGL}_2(\mathbb F_p)$. Changing lifts only changes vertex signs.

**Written result.** Fix $0<\xi\le\beta$ and a degree bound $d\ge1$. Let $k=\lceil1/(2\beta)\rceil$, take $j$ to be the least power of two at least $\log_2(4/\xi)$ and set $a=\xi/(100kj)$. For sufficiently large $p$ depending only on these fixed parameters, every nonzero homogeneous polynomial $H$ in the four matrix entries of degree at most $d$ satisfies
$$
 \#\{T:H(T)=0,\ D_{X,Y}(T)\ge p^{-a}\}
      \le \frac{p^{1+\xi}}{\max(m,n)}.                              \tag{1}
$$
The surface can be chosen after seeing both sets. The same bound holds with $D_{X,Y}(T)$ replaced by the operator norm of the matrix $(P(x,T(y)))_{x,y}$ divided by $\sqrt{mn}$. This stronger quantity also bounds discrepancy by Cauchy. The proof uses [Le Quang-Ham, Theorem 1.2](https://arxiv.org/pdf/2609.33327#page=3) as an external incidence theorem. The walk estimate and the reduction from an implicit surface to that theorem are given below.

This improves the [count for involutions](paley-involution-poles.md) and includes nonidentity translations in every inverted chart. It also gives a bound for the original difference between sets with small doubling in two transverse coordinates. The proof cannot exclude one bad projectivity on a surface.

## Incidences and exceptional pairs

Write a matrix as $T=[A:B:C:D]$. Its graph in the finite chart is
$$
                    G_T(y,z)=z(Cy+D)-(Ay+B)=0 .
$$
For nonsingular $T$ the graph is geometrically irreducible, and distinct projectivities give distinct curves. For $R$ such maps on $H=0$ and $M$ affine points the incidence count satisfies
$$
                  I\ll_d (MR)^{2/3}+M+R+MR/p.                        \tag{2}
$$

Here is why the two-parameter component theorem applies even when the surface has no known parametrization. The constant case is empty. Pick a rational projective point off $H=0$, possible for $p>d$, and put it at $[0:0:0:1]$ by an invertible linear change of matrix coordinates. Normalize $H$ so it is monic in the last coordinate $w$. Cover the surface by three charts setting one of the first three coordinates to one. In each chart the other two coordinates $u,v$ serve as parameters. Use the resultant in $w$ of $H$ and $G_T$, expressing $T$ in the original coordinates. Its degree is bounded in terms of $d$. At fixed $(u,v)$ it is the product of the graph polynomials over the roots of the monic polynomial with multiplicity. Each factor is nonzero as a polynomial in $y,z$, since its four coefficients specify a nonzero matrix, even for singular matrices. Thus every required graph is a component of a nonzero specialization. Apply the cited theorem in each chart and add.

A point $(y,z)$ specifies a plane $\Pi_{y,z}$ in matrix space. Distinct points specify distinct planes. At most $d$ of these planes are contained in $H=0$ since each gives a linear factor. For each $T$ omit such incidences, any infinite input, and the input with infinite output. This removes at most $d+2$ inputs.

For two remaining distinct points of a graph the corresponding planes intersect in a line. If the line is contained in $H=0$, call the pair exceptional. Fix the first point. Its plane section is a nonzero polynomial of degree at most $d$, so has at most $d$ line components. On each such line through $T$ there is a second nonsingular projectivity over the algebraic closure, as nonsingularity is open. Two different projectivities coincide on at most two projective inputs by the quadratic fixed-point equation. Thus each line gives at most one possible second point. **Every point of this graph has at most $d$ exceptional partners.** Every nonexceptional pair lies on at most $d$ maps by restriction of $H$ to the line.

For example, with $H=\operatorname{tr}^2-q\det$ and two distinct inputs with prescribed distinct images, the line of matrices in suitable source and target bases has diagonal coordinates $(s,t)$. The restricted polynomial is $(b s+c t)^2-q e s t$ with $e\ne0$. For $q\ne0$ it cannot vanish identically. For $q=0$ it vanishes identically precisely for a swapped pair, since both rank-one endpoints then have image equal to kernel.

## From signed bias to a walk

Suppose there are $L>p^{1+\xi}/n$ bad projectivities on this surface. For each one let $Z_T$ be the set of images of its retained inputs. On the column labels form
$$
 K_{zw}=\frac1m\sum_{x\in X}P(x,z)P(x,w),\qquad A_{zw}=K_{zw}^{2k}.
$$
The matrix $A$ is a Gram matrix of tensor powers, with entries in $[0,1]$. It satisfies
$$
                    \sum_{z,w} A_{zw}^2\ll_k p.                         \tag{3}
$$
Indeed, upon expanding this is the expected square of a complete projective character sum for $4k$ sampled sites. With probability $O_k(m^{-2k})$ all multiplicities are even. Otherwise [the complete tuple bound](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) gives $O_k(\sqrt p)$ before squaring. The point at infinity costs a bounded term after moving the bounded tuple into a finite chart. The choice of $k$ gives (3).

Work with the operator norm version. Zeroing the omitted columns costs at most $\sqrt{(d+2)/n}$ in normalized operator norm by the Frobenius bound. The largest eigenvalue of $K$ restricted to $Z_T$ is therefore at least $n(p^{-a}/2)^2$. Thus $\sum_{z,w\in Z_T}K_{zw}^2\ge n^2(p^{-a}/2)^4$. The power mean inequality, padding with zeros to $n^2$ entries, gives $\sum_{z,w\in Z_T} A_{zw}\ge n^2(p^{-a}/2)^{4k}$.

Group the labels by dyadic ranges $(D/2,D]$ of their positive degrees in the family $(Z_T)_T$. There are $h=O(\log p)$ ranges. Decompose each indicator into these $h$ pieces. Its squared norm under $A$ is at most $h$ times the sum of the squared norms of the pieces by Cauchy. Hence one range of $N$ labels, with incidence matrix $J_{zT}=\mathbf1_{z\in Z_T}$ restricted to that range, satisfies
$$
 \langle A,JJ^\top\rangle\ge\theta L n^2,\qquad
                 \theta=(p^{-a}/2)^{4k}/h^2 .
$$
Here $\langle\ ,\ \rangle$ is the sum of entrywise products, and $A$ is now restricted to those labels. The matrix $S=JJ^\top/(nD)$ is positive semidefinite and symmetric with row sums at most one, so $S^2\preceq S\preceq I$. Since $ND\le2Ln$,
$$
                 N\ge\langle A,S\rangle\ge\theta Ln/D\ge\theta N/2 .
$$
Every entry of $S$ is at most $1/n$, hence $N\ge\theta n/2$ as well. For $D_0=\min(D,p)$ we have
$$
                      N D_0\ge \theta p^{1+\xi}/2 .                    \tag{4}
$$

Delete the diagonal and the exceptional pairs from each summand of $JJ^\top$ before division by $nD$, obtaining a symmetric nonnegative matrix $B$. The deleted row sums are at most $(d+1)/n$. Therefore
$$
          \langle A,B\rangle\ge\theta N/4,\qquad
          B_{zw}\le d n/D,\qquad \sum_w B_{zw}\le1.                    \tag{5}
$$
The entry bound counts at most $n^2$ input pairs and at most $d$ maps for each surviving pair. Keeping a single unmatched diagonal entry per incidence would invalidate this bound for large $D$.

## Upper bound on return mass

For any $t$-element set $U$ of the selected labels,
$$
                 \|B\mathbf1_U\|_2^2\ll_d t^{3/2}/\sqrt{D_0}.           \tag{6}
$$
Use counting norms throughout. If $t\ge D_0$ this follows from contraction. For $t\le D_0/n^2$ the $\ell^1$ norm is at most $t$ by symmetry and the $\ell^\infty$ norm at most $dnt/D$ by (5). Their product suffices.

In the remaining range put $r_T=|U\cap Z_T|$. Since $0\le B\le S$ entrywise,
$$
 \|B\mathbf1_U\|_2^2\le\|S\mathbf1_U\|_2^2
        \le\langle\mathbf1_U,S\mathbf1_U\rangle
        =\frac1{nD}\sum_T r_T^2 .
$$
We have $\sum_T r_T\le Dt$. Apply (2) to the grid of finite inputs in $Y$ and outputs in $U$. For $r>C_d(1+nt/p)$ one gets, by absorbing the linear and characteristic terms involving the number of maps,
$$
                  \#\{T:r_T\ge r\}\ll_d (nt)^2/r^3+nt/r .
$$
Take $r_0=2C_d(1+nt/p+n\sqrt{t/D_0})$. Below $r_0$ use the first moment. Sum the tail in dyadic intervals up to $\min(n,t)$ to obtain
$$
           \sum_T r_T^2\ll_d r_0 Dt+(nt)^2/r_0+nt\min(n,t).
$$
Here $1\le n\sqrt{t/D_0}$ and $t/p\le\sqrt{t/D_0}$. Thus the first term divided by $nD$ satisfies (6). For the second use $r_0\ge n\sqrt{t/D_0}$, and for the last use $t/D\le\sqrt{t/D_0}$.

For $f\ge0$ integrate (6) after taking square roots and decomposing $f$ into level sets. The bound
$$
 |\{f>s\}|\le\min(\|f\|_1/s,\ \|f\|_2^2/s^2)
$$
gives, by integrating the $3/4$ power on either side of $s=\|f\|_2^2/\|f\|_1$ for nonzero $f$,
$$
                \|Bf\|_2\ll_d D_0^{-1/4}\|f\|_1^{1/2}\|f\|_2^{1/2}.
$$
Starting at a coordinate vector $e_z$ the $\ell^1$ norm stays at most one. Iterating, with the constants entering as a geometric series of exponents, gives
$$
       \|B^j e_z\|_2^2\ll_d D_0^{-1+2^{-j}},\qquad
       \|B^j\|_{\mathrm F}^2\ll_d N D_0^{-1+2^{-j}}.                    \tag{7}
$$

## Lower bound and contradiction

For $A=VV^\top$ and an arbitrary real matrix $W$, Cauchy applied to $V,WV$ gives
$$
           \langle A,W\rangle^2\le\operatorname{tr}(A)
                                         \langle A,W^\top W\rangle .
$$
As $B$ is symmetric and $\operatorname{tr}(A)\le N$, repeated doubling from (5) gives $\langle A,B^j\rangle\ge N(\theta/4)^j$. This works even when $B$ has negative eigenvalues. Thus (3) and (7) imply
$$
   N^2(\theta/4)^{2j}
   \le \|A\|_{\mathrm F}^2\|B^j\|_{\mathrm F}^2
   \ll_{d,k} pN D_0^{-1+2^{-j}} .
$$
Using (4) and $D_0^{2^{-j}}\le p^{\xi/4}$ gives
$$
                \theta(\theta/4)^{2j}\ll_{d,k}p^{-3\xi/4}.
$$
But $\theta/4\ge p^{-\xi/(16j)}$ for sufficiently large $p$ by the definitions of $a,h$. This contradicts the displayed inequality and proves the bound with denominator $n$. Applying it to $T^{-1}$ with $X,Y$ exchanged gives the denominator $m$ as well. Indeed the adjugate is an invertible linear substitution on the four coefficients, and projective covariance of the determinant preserves the signed maximum.

## All nonzero difference shifts

Write $g_r(x)=1/(x-r)$ on finite inputs, omitting poles. Fix a nonzero slope $\ell$. At all but at most $2p^{1+\xi}/\max(m,n)$ finite poles $r$ the estimate
$$
 \left|\sum_{x\in X,\ y\in Y}f(x)h(y)
                  \chi(g_r(x)-\ell g_r(y)-s)\right|<mn p^{-a}          \tag{8}
$$
holds for all bounded real weights of magnitude at most one and **every shift $s$**, excluding just $(\ell,s)=(1,0)$. Here $X,Y$ are finite-chart sets. A prescribed set of slopes of size $\le p^\gamma$ with $\gamma+\xi<\beta$ still costs only a vanishing fraction of the poles by a union bound.

In fact the conjugate of $z\mapsto\ell z+s$ under $g_r$ has matrix
$$
      T=\begin{pmatrix}1+rs&r(\ell-1-rs)\\ s&\ell-rs\end{pmatrix}.
$$
Clearing the two denominators gives the projective determinant up to sign, and omitted inputs can receive zero weights. The determinant of $T$ is $\ell$, the trace $1+\ell$. Thus (1) applies to $\ell\operatorname{tr}^2-(1+\ell)^2\det=0$. Each nonidentity map has at most two fixed points and $r$ is one. For $\ell\ne-1$ the trace fixes the scalar, so the entries determine $s$ and then $r$ uniquely, using the upper right entry if $s=0$. In particular all nonzero shifts of the **difference** have the same exceptional set of size at most $p^{1+\xi}/\max(m,n)$.

At $(1,0)$ every pole gives the identity. Apart from omitted entries,
$$
           \chi(g_r(x)-g_r(y))=
              \chi(-1)\chi(x-r)\chi(y-r)\chi(x-y).
$$
Consequently there is no pole count at the target transformation. The estimate allows a large bias concentrated precisely there.

## A bound without averaging the position

Let $A_0,B_0\subseteq\mathbb F_p$ have sizes $m,n\ge p^\beta$, with
$$
 |A_0+A_0|\le p^{a/4}m,\quad |B_0+B_0|\le p^{a/4}n,\qquad
                     mn\max(m,n)\ge p^{1+2\xi}.
$$
Then for every $c\ne0$ the signed discrepancy of $\chi(xy-c)$ on $A_0\times B_0$ is less than $p^{-a/2}$ after normalization. Equivalently this treats ordinary signed differences between $A_0$ and $c/B_0$ with zero sent to infinity.

Take the two sumsets for $X,Y$ and use $T_{u,v}(z)=u+c/(z-v)$ for $u\in A_0,v\in B_0$. These $mn$ distinct maps have $\det T+c C^2=0$ where $C$ is the lower left entry. At $x+u,y+v$ choose the output lift $(uy+c,y)$. Its determinant with $(x+u,1)$ is $xy-c$ including at $y=0$. Extend the translated witness weights by zero. A discrepancy at least $p^{-a/2}$ would make every map bad at level $p^{-a}$ on the sumsets. This contradicts (1). In the balanced case this applies above $p^{1/3+\epsilon}$ with suitably small fixed $\xi$.

## Verification scope

Lean checks [the doubling and return inequalities](../../../ArkLib/Research/ProximityGap/Frontier/PaleyIncidenceWalk.lean) for any explicit Gram factorization and [the affine pullback, trace, determinant and pole recovery](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAffinePoles.lean). The [finite verifier](../../../scripts/probes/probe_paley_affine_poles.py) enumerates $\mathrm{PGL}_2$ at seven primes through 23, checks two-image multiplicities including swaps, affine pullbacks and the first four dyadic walk powers on sample restrictions. The incidence input, real estimates and asymptotic applications are written mathematics. The unrestricted problem remains open.
