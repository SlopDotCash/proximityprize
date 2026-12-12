# Odd projections, binary quadratic residue codes and Paley local degree

Let $d_p$ denote the minimum Hamming distance of either binary quadratic residue code of prime length $p\equiv\pm1\bmod8$ and dimension $(p+1)/2$. Then
$$
                         \boxed{(d_p+1)^2\ \ge\ 2p+2.}                  \tag{1}
$$
This gives a factor $\sqrt2$ in the leading constant of the square-root bound. The [classification of equality](paley-odd-equality.md) gives precisely $p=7,17,31,71$.

For a prime $p\equiv1\bmod4$ let $P_p$ denote the Paley graph on $\mathbb F_p$, with distinct vertices adjacent when their difference is a square. Its local minimum degree $\delta_{\rm loc}$ is the smallest vertex degree in any graph obtained by a sequence of local complementations, including the empty sequence. Write $s_p=\delta_{\rm loc}(P_p)+1$. Then
$$
 \boxed{\begin{aligned}
      s_p&=d_p &&(p\equiv1\bmod8),\\
      (s_p+1)(s_p+2)&\ge 3p+3 &&(p\equiv5\bmod8).
 \end{aligned}}                                                        \tag{2}
$$
The second bound has leading constant $\sqrt3$ and equality at $p=13$. For $p>13$, [different-color projections](paley-different-colors.md) sharpen the second inequality to $(s_p+1)^2\ge3p+3$. These results are for primes.

**Idea.** If a minimum binary word has support $S$, every line $x+ay=b$ with $a$ a nonsquare meets $S\times S$ in an odd number of points. In the polynomial of the projected coordinates, every field element thus occurs once plus an even multiplicity. Remove one copy of each and take a square root of the remainder. This halves the number of coefficients that can survive at the beginning of a reversed polynomial. Interpolation in $a$, followed by differentiation at the specialization $a=0$, forces the gap in the coefficients to be short. A version for a subset of the grid also handles the graph primes $p\equiv5\bmod8$.

## Comparison and proof status

[Javelle, Mhalla and Perdrix, Theorem 1](https://arxiv.org/pdf/1204.4564#page=3) prove $\delta_{\rm loc}(P_p)\ge\sqrt p-3/2$ using odd neighborhoods and quadratic character sums. [Joyner](https://arxiv.org/abs/math/0609562) develops the connection between related binary codes and hyperelliptic curves. [Helleseth and Voloch](https://web.ma.utexas.edu/users/voloch/Preprints/double2.pdf) treat a double circulant code of length $2p$. There the weight counts the two binary blocks separately. Local degree uses the size of the union of the two supports.

The classical prime-length bounds $d_p^2\ge p$ and, when $p\equiv7\bmod8$, $d_p^2-d_p+1\ge p$, as well as the square prime-power examples for generalized codes, are discussed in [Gaborit and Lebacque, §1.2](https://arxiv.org/pdf/2611.21888#page=2). [Voloch](https://web.ma.utexas.edu/users/voloch/Preprints/asyquad2.pdf) gives upper bounds along infinite subsequences. The estimate here leaves open whether an infinite subfamily has positive relative distance.

The polynomial argument is related to [Di Benedetto, Solymosi and White](https://arxiv.org/abs/2001.06994), who use the Rédei polynomial to study directions determined by Cartesian products of size less than $p$. Here the projection hypothesis requires at least $p$ points and the crucial extra information is parity in every fiber. The [branch energy inequality](paley-branch-energy.md) gives a separate constraint involving the internal difference signs. Neither it nor an incidence theorem is needed for (1) and (2).

The [odd-characteristic extension](paley-prime-alphabets.md) uses independent choices of the two anchors and averages the integer lifts over alphabet scalars.

These are written proofs. The Lean theorem [`grid_of_projections`](../../../ArkLib/Research/ProximityGap/Frontier/PaleyOddDirections.lean) checks interpolation and the square-grid degree argument. Its inputs include a simple root, degree bounds, the specialization at zero and low-degree representatives at the individual slopes. The construction of this coefficient family and the reduction from codes and graphs are written arguments. These results do not establish [unrestricted Paley discrepancy](paley-discrepancy-strategy.md), since a biased rectangle need not have any of the exact parity properties used below.

## A bound on the number of full projections

Let $p$ be an odd prime and $\mathcal P\subseteq\mathbb F_p^2$ a set of $n$ points occupying $a<p$ distinct first coordinates. Assume every vertical fiber has size strictly less than $p$. Fix $e=1$ or $2$. Suppose there are $D\ge1$ values of $t\in\mathbb F_p$ for which **each** $b\in\mathbb F_p$ occurs as $u+tv$ on $\mathcal P$ a positive number of times congruent to $1\bmod e$. Then $n\ge p$, $m=(n-p)/e$ is a nonnegative integer, and
$$
                             D<a+m.                                    \tag{3}
$$
For $e=1$ this uses only surjectivity. For instance, if $0<s=|S|<p$ and $s^2\ge p$, the number of $t$ with $S+tS=\mathbb F_p$ is strictly less than $s^2+s-p$, also when there are no such $t$. If $s^2<p$ the number is zero. For $e=2$ the bound is stronger and uses odd multiplicities.

**Proof.** The direction $t=0$ cannot work since $a<p$, hence $D\le p-1$. Translate the first coordinates so zero is occupied. This preserves the hypotheses. Write $b_u$ for the size of each occupied fiber, so $1\le b_u<p$. In $\mathbb F_p[T,X]$ put
$$
   F(T,X)=\prod_{(u,v)\in\mathcal P}(1-(u+Tv)X),\qquad
   G(T,X)=F(T,X)^j,\qquad
   j=\begin{cases}1&e=1,\\(p+1)/2&e=2.\end{cases}
$$
In both cases $ej\equiv1\bmod p$. At each of the $D$ specializations,
$$
                     F(t,X)=(1-X^{p-1})Q_t(X)^e,
                 \qquad Q_t(0)=1,\qquad \deg Q_t\le m.
$$
Indeed remove one copy of each factor $1-bX$ and group the rest by $e$. The inequality on the degree allows for the factors at $b=0$. Thus $G(t,X)\equiv Q_t(X)\pmod{X^{p-1}}$, using $Q_t(X)^p\equiv1\bmod X^p$ in the square-root case.

For every $i$, the coefficient $[X^i]G(T,X)$ has degree at most $i$ in $T$. It vanishes at the $D$ specializations for $m<i<D$, so all these coefficients vanish identically. Suppose for contradiction that $D\ge a+m$. On specializing $T=0$ we obtain
$$
          G(0,X)=\prod_{u\ne0}(1-uX)^{j b_u}
                    \equiv R(X)\pmod{X^D},\qquad R(0)=1,\quad\deg R\le m,
$$
where the product uses the occupied nonzero first coordinates. Let
$$
   A(X)=\prod_{u\ne0}(1-uX),\qquad
   B(X)=\sum_{u\ne0}(-u)b_u\frac{A(X)}{1-uX}.
$$
Then $\deg A=a-1$, $\deg B\le a-2$ and $e A G_X(0,X)=B G(0,X)$ by differentiation. Therefore $X^{D-1}$ divides $e A R'-B R$. Its degree is at most $a+m-2<D-1$, so it is identically zero.

At $X=1/u$ the logarithmic derivative identity $eR'/R=B/A$ gives
$$
                   e\,\operatorname{ord}_{1/u} R\equiv b_u\bmod p.
$$
This follows by taking the coefficient of $(X-1/u)^{-1}$, even for a multiplicity divisible by $p$. Since $b_u$ is positive and less than $p$, the left side as an integer is at least $b_u$. Summing over the distinct roots gives
$$
                e\deg R\ge n-b_0>n-p=e m,
$$
a contradiction. The strict vertical fiber bound and the prime field enter precisely in this multiplicity comparison.

In particular if $D=(p-1)/2$ directions have odd counts, (3) gives the integer inequality
$$
                         n+2a\ \ge\ 2p+1.                              \tag{4}
$$

## From local complementations to binary supports

For the adjacency matrix $A$ of a simple graph, work over $\mathbb F_2$ and put
$$
       m(A)=\min_{f\ne0}|\operatorname{supp} f\cup\operatorname{supp}(Af)|.
$$
We recall a proof that $m(A)=1+\delta_{\rm loc}$, the characterization in [Javelle, Mhalla and Perdrix, Property 1](https://arxiv.org/pdf/1204.4564#page=3). Local complementation at $v$ toggles all edges between distinct neighbors of $v$. With $b=Ae_v$, replace
$$
       A\longmapsto A'=A+bb^{\mathsf T}+\operatorname{diag}b,\qquad
       f\longmapsto f'=f+(Af)_v e_v.
$$
The latter map is invertible, and $A'f'=Af+(\operatorname{diag}b)f$. The union of the supports does not change. Thus $m$ is invariant and is at most one plus any vertex degree in the orbit by taking a singleton.

Among minimizers throughout the orbit choose one with smallest support of $f$. If it has at least two vertices, then $(Af)_u=0$ on that support, since otherwise complementing at $u$ removes it from the support. If some such $u$ has a neighbor $v$ with $(Af)_v=0$, complement at $v$ to keep $f$ unchanged and turn $(Af)_u$ into one. Now complement at $u$ to shrink the support. In the remaining case the support is independent and every neighbor of every supported vertex belongs to $\operatorname{supp}(Af)$. A single supported vertex has closed neighborhood strictly smaller than the minimizing union, another contradiction. Hence some minimizer is a singleton, proving the characterization.

Write $Q,N$ for the nonzero squares and nonsquares of $\mathbb F_p$. For **any** odd prime we use
$$
       (Af)(t)=\sum_{u\in\mathbb F_p}\mathbf1_Q(t-u)f(u),\qquad
       \sigma(f)=\sum_u f(u)\in\mathbb F_2.
$$
For $p\equiv1\bmod4$ this is the adjacency operator of $P_p$. Over $\mathbb F_2$, squaring this convolution operator replaces $Q$ by $2Q$ since the cross terms cancel. As $2$ is a square exactly when $p\equiv\pm1\bmod8$, we obtain
$$
   A^2f=Af\quad(p\equiv\pm1\bmod8),\qquad
   A^2f=Af+f+\sigma(f)\mathbf1\quad(p\equiv\pm3\bmod8).                 \tag{5}
$$

## The binary codes and their odd minimum words

Suppose $p\equiv\pm1\bmod8$. Write $\epsilon=(p-1)/2\bmod2$. The two codes are
$$
       \mathcal D=\{f:Af=\epsilon\,\sigma(f)\mathbf1\},\qquad
       \mathcal D'=\{f:Af=f+(1+\epsilon)\sigma(f)\mathbf1\}.           \tag{6}
$$
To check the identification, take a primitive $p$th root $\zeta$ in an algebraic closure of $\mathbb F_2$. For the Fourier coordinate $\widehat f(j)=\sum_u f(u)\zeta^{ju}$, convolution by $\mathbf1_Q$ has multiplier $\sum_{u\in Q}\zeta^{ju}$. The Fourier matrix is invertible by Vandermonde. At zero the multiplier is $\epsilon$. On $Q$ and $N$ the two respective values are idempotent by (5), and their sum is $1$ since $\sum_{u\ne0}\zeta^u=-1=1$ in characteristic two. Thus the respective defining equations in (6) impose zeros on one or the other of $Q,N$ and no condition at zero. These are exactly the binary quadratic residue codes. Their generator polynomials $\prod_j(Z-\zeta^j)$ over the prescribed half of the nonzero indices are binary since multiplication by $2$ preserves each half. Each generator has degree $(p-1)/2$, giving the stated dimension. Dilating the indices by a nonsquare interchanges the codes.

In particular if $p\equiv1\bmod8$ then $\epsilon=0$, so $m(A)\le d_p$ by taking a minimum word in $\ker A=\mathcal D$. Conversely, for any $f\ne0$, the vectors $h=Af$ and $f+h$ lie in $\mathcal D'$ and $\mathcal D$ respectively, by (5) and $\sigma(h)=0$. At least one is nonzero, and both are supported on the union defining $m(A)$. This proves the first identity in (2).

A minimum word in $\mathcal D$ has odd weight. Indeed suppose $f=\mathbf1_S\in\mathcal D$ has even positive weight $s$. Then $Af=0$. Choose $a\in S$, write $g(u)=-1/(u-a)$ for $u\ne a$ and let $f'$ have support $g(S\setminus\{a\})$. For $t,u\ne a$, the identity
$$
  \mathbf1_Q(g(t)-g(u))
       =\mathbf1_Q(t-u)+\mathbf1_N(t-a)+\mathbf1_N(u-a)\quad\text{in }\mathbb F_2
$$
follows from the difference of the reciprocals, including $t=u$ by cancellation. Summing over $u\in S\setminus\{a\}$ and using the oddness of $s-1$ yields
$$
 (Af')(g(t))=\mathbf1_Q(t-a)+\mathbf1_N(t-a)
             +\sum_{u\in S\setminus\{a\}}\mathbf1_N(u-a)
             =\sum_{u\in S\setminus\{a\}}\mathbf1_Q(u-a).
$$
The same last sum is $(Af')(0)$ by inversion. Thus $Af'$ is constant, necessarily $\epsilon\mathbf1$ by summing its values and using $\sigma(f')=1$. This gives a smaller nonzero word in $\mathcal D$, as claimed.

## Odd line counts for binary words

Take any odd support $S$ with $Af$ constant for $f=\mathbf1_S$. Write $s=|S|$, $P=s^2$. For $a\in N$, $b\in\mathbb F_p$ let
$$
        R_{a,b}=\#\{(x,y)\in S\times S:x+ay=b\}.
$$
Every $R_{a,b}$ is odd. To see this, take $f_a=\mathbf1_{aS}$ and let $Af=c\mathbf1$. Multiplication by $a$ interchanges squares and nonsquares, so $Af_a=(1+c)\mathbf1+f_a$. Convolution over $\mathbb F_2$ gives
$$
       c\mathbf1=(Af)*f_a=f*(Af_a)=(1+c)\mathbf1+f*f_a.
$$
The conclusion follows from $f*f_a=\mathbf1$. In particular $P\ge p$.

For a minimum word of $\mathcal D$ we have $s=d_p<p$, since the generator polynomial has degree $(p-1)/2$ and weight at most $(p+1)/2$. The set $\mathcal P=S\times S$ satisfies (4) with $n=s^2$ and $a=s$. Thus $s^2+2s\ge2p+1$, proving (1).

## Three colors for $p\equiv5\bmod8$

Let $\mathbb F_4=\mathbb F_2[\omega]$ where $\omega^2=\omega+1$. Extend $A,\sigma$ to $\mathbb F_4$ by linearity. Given a binary vector $f$, put $w=f+\omega Af$. By (5) and the even degree $(p-1)/2$,
$$
         \sigma(w)=\sigma(f),\qquad
         Aw=\omega(w+\sigma(w)\mathbf1).                              \tag{7}
$$
Conversely, if the second equation holds and $\sigma(w)\in\mathbb F_2$, writing $w=f+\omega h$ with binary $f,h$ and comparing the coefficient of $1$ gives $h=Af$. Thus its finite support size is at least $s_p$ whenever $w\ne0$. We shall use the freedom to choose one of the three nonzero symbols to normalize to $1$.

**Moving a position to infinity.** Extend each solution of the second equation in (7) by $w_\infty=\sigma(w)$. The total sum on the projective line is zero. Nonzero scalars preserve these extended solutions. So does the permutation sending $a$ to infinity, infinity to $0$ and $u$ to $g(u)=-1/(u-a)$ on the remaining positions.

For the verification let $w'$ be the permuted word, so $w'(g(u))=w(u)$, $w'(0)=\sigma(w)$ and $\sigma(w')=w(a)$. For $t\ne a$ use the same indicator identity as for binary words, writing $q=\mathbf1_Q$, $n=\mathbf1_N$. Since $-1$ is a square,
$$
 \begin{aligned}
 (Aw')(g(t))={}&q(t-a)\sigma(w)+(Aw)(t)+q(t-a)w(a)\\
 &+n(t-a)(\sigma(w)+w(a))+\sigma(w)+w(a)+(Aw)(a)\\
 ={}&(Aw)(t)+(Aw)(a)=\omega(w(t)+w(a)).
 \end{aligned}
$$
Here the last three terms of the first equality after the $n(t-a)$ term come from $\sum_{u\ne a} n(u-a)w(u)$. At zero we similarly have $(Aw')(0)=(Aw)(a)=\omega(\sigma(w)+w(a))$. This proves the invariance.

Take a minimizing $f$ so that $w$ has finite weight $s=s_p$. A singleton gives $s\le(p+1)/2<p$. Its extended word must have nonzero value at infinity. Otherwise move a nonzero symbol to infinity and scale to make that symbol $1$. The new finite word has sum one and weight $s-1$, contradicting minimality by the converse to (7). Thus the extended weight is $W=s+1$, and any occupied position can be made the normalized symbol at infinity. At least two nonzero colors occur on the extended support. Otherwise after normalization the finite word is binary with $Af=0$ and $\sigma(f)=1$, so (5) would force $f=\mathbf1$, contrary to $s<p$.

**Odd counts on part of a grid.** Take any such normalized word with $\sigma(w)=1$ and write $w_a(u)=w(u/a)$ for $a\in N$. The square and nonsquare classes interchange, giving $Aw_a=\omega^2(w_a+\mathbf1)$. Convolution over $\mathbb F_4$ gives
$$
       \omega(w*w_a+\mathbf1)=(Aw)*w_a=w*(Aw_a)=\omega^2(w*w_a+\mathbf1),
$$
so $w*w_a=\mathbf1$. In particular for every $b$ the sum of $w(u)w(v)$ over $u+av=b$ is $1$ in $\mathbb F_4$.

Choose either $\beta\in\{\omega,\omega^2\}$. There is an $\mathbb F_2$-linear functional with values $1$ on $1$ and $0$ on $\beta$. It takes the value one on the remaining nonzero color. Applying it to each convolution value proves that all nonsquare directions have odd counts on the finite support grid with the pairs of product $\beta$ deleted. Each vertical fiber has size at most $s<p$ and the number of occupied first coordinates is at most $s$. Thus (4) applies even if the deletion empties some fibers.

Let $a,b,c$ denote the three color counts on the extended support, so $a+b+c=W$. For any pair of colors of counts $a,b$, relabel so that $a\ge b$. Then $a>0$ since at least two colors occur. Choose an anchor of the first color to move to infinity and normalize its value to $1$. The other two colors become $\beta$ and $\beta^2$ in that order, and the finite counts are $a-1,b,c$. The deletion of product $\beta$ removes exactly $2(a-1)b+c^2$ ordered pairs, since $(\beta^2)^2=\beta$. Hence
$$
         (W-1)^2-2(a-1)b-c^2+2(W-1)\ \ge\ 2p+1,
$$
or $W^2-2ab-c^2\ge2p+2-2\min(a,b)$. Sum this over the three unordered pairs. The three subtracted quadratic expressions sum to $W^2$, and the three minima sum to at most $W$. We obtain $W^2+W\ge3p+3$, proving (2).

## Quaternary quadratic residue codes for $p\equiv\pm3\bmod8$

For primes $p\equiv3,5\bmod8$, let $d_{p,4}$ be the minimum distance of either length-$p$, dimension-$(p+1)/2$ **linear** quadratic residue code over $\mathbb F_4$. These are the codes with zeros indexed by $Q$ or $N$ at the $p$th roots of unity. We claim
$$
             (d_{p,4}+1)(d_{p,4}+2)\ \ge\ 3p+3.
$$
This includes $p=3$, for which the generator has degree one and the distance is two. For $p\equiv5\bmod8$ the distance equals $s_p$. We make no graph assertion for $p\equiv3\bmod8$.

Put $\epsilon=(p-1)/2\bmod2$. Consider
$$
          \mathcal E=\{w\in\mathbb F_4^{\mathbb F_p}:
                   Aw=\omega w+(\omega+\epsilon)\sigma(w)\mathbf1\}.
$$
At nonzero Fourier indices the multipliers of $A$ solve $z^2=z+1$ by (5), so the two values on $Q,N$ are $\omega,\omega^2$ in some order since they sum to one. At zero the multiplier is $\epsilon$. Thus the equation imposes zeros on precisely one of the two nonzero frequency classes. The other code is obtained by dilating by a nonsquare, which interchanges $\omega$ and $\omega^2$ in the equation. Both generator polynomials are defined over $\mathbb F_4$ since multiplication by $4$ preserves each class. As before, $d_{p,4}\le(p+1)/2<p$.

Again extend by $w_\infty=\sigma(w)$. We verify inversion in both prime classes. Use the same $g(u)=-1/(u-a)$, with $w'(0)=\sigma(w)$, $w'(g(u))=w(u)$ and $\sigma(w')=w(a)$. The indicator identity for $g(t)-g(u)$ is unchanged. For $t\ne a$ we have $q(g(t))=q(t-a)+\epsilon$, and
$$
         \sum_{u\ne a} n(u-a)w(u)
              =(1+\epsilon)(\sigma(w)+w(a))+(Aw)(a)
$$
by $q(-v)=q(v)+\epsilon$ for $v\ne0$. Substituting in the inversion calculation gives
$$
 \begin{aligned}
 (Aw')(g(t))&=(Aw)(t)+(Aw)(a)+\epsilon w(a)
                 =\omega w(t)+(\omega+\epsilon)w(a),\\
 (Aw')(0)&=\sum_{u\ne a}q(u-a)w(u)=(Aw)(a)+\epsilon(\sigma(w)+w(a))
                 =\omega\sigma(w)+(\omega+\epsilon)w(a).
 \end{aligned}
$$
Hence $w'\in\mathcal E$. As a result any minimum word $w$ has $\sigma(w)\ne0$, since otherwise moving a nonzero symbol to infinity gives a strictly smaller word. The resulting finite word is nonzero because its coordinate sum is the moved symbol. Scale so $\sigma(w)=1$. The extended weight is $W=d_{p,4}+1$, and at least two nonzero colors occur. Otherwise $w$ is binary and the coefficient of $\omega$ in its defining equation forces $w=\mathbf1$, contradicting $d_{p,4}<p$.

For $a\in N$, $w_a(u)=w(u/a)$ satisfies $Aw_a=\omega^2w_a+(\omega^2+\epsilon)\mathbf1$. The equality $(Aw)*w_a=w*(Aw_a)$ now gives
$$
          \omega(w*w_a)+(\omega+\epsilon)\mathbf1
                   =\omega^2(w*w_a)+(\omega^2+\epsilon)\mathbf1.
$$
It follows that $w*w_a=\mathbf1$. This holds for every choice of nonzero extended anchor moved to infinity and normalized to one. The same deletion of either product color and the sum over the three pairs of colors therefore give $W^2+W\ge3p+3$. If $p\equiv5\bmod8$ then $\epsilon=0$. Equation (7) puts each $f+\omega Af$ in $\mathcal E$, and its converse applies to a normalized minimum word. Thus $d_{p,4}=s_p$ as claimed.

## A separate restriction on internal differences

Suppose $p\equiv1\bmod4$, $|S|=s\ge3$ is odd and $A\mathbf1_S=0$. This includes the minimum words of $\mathcal D$ for $p\equiv1\bmod8$. Define
$$
       b_t=\sum_{u\in S}\chi(t-u),\qquad B=\sum_{t\in S}b_t.
$$
The [branch energy inequality](paley-branch-energy.md) gives
$$
        \frac{B^2}{s}+2|B|\ \le\ \sum_{t\in S}b_t^2+2|B|
                  \ \le\ \frac{(s+1)(p-s)(s^2-s+1-p)}{(s-1)(s-2)}.    \tag{8}
$$
Indeed take $k=s+1$ columns indexed by $-S$ and infinity. On each exterior finite row the product is $-1$, since the number of square differences is even and $s$ is odd. Thus the complete product sum is $\Phi=-(p-s)$. Giving the finite columns sign $+1$ and optimizing the sign at infinity gives energy $s^2+s+\sum_{t\in S}b_t^2+2|B|$ on the zero rows. Therefore $\Delta$, the maximum such energy minus $k(k-1)$, is at least $\sum_{t\in S}b_t^2+2|B|$. Substitute in $\Phi^2+(k-2)(k-3)\Delta/k\le(k-2)^2(p+1-k)$ and use Cauchy–Schwarz for the first inequality of (8). This argument retains the signs between support points, whereas (1) only requires the projection counts.

## Small cases

The following witnesses use ordinary residues modulo $p$. In each of the first three rows the indicated support $S$ satisfies $A\mathbf1_S=\epsilon\mathbf1$, as one can check by summing the indicator of $Q$ over $t-S$ at each $t$. Its size attains (1).

| $p$ | $S$ | $d_p$ |
|---:|---|---:|
| 7 | $\{0,1,5\}$ | 3 |
| 17 | $\{0,1,4,5,11\}$ | 5 |
| 31 | $\{0,1,2,18,21,26,27\}$ | 7 |

For $p=5$ a singleton gives $s_5\le3$. For $p=13$, $S=\{0,1,2\}$ gives $\left|S\cup\operatorname{supp}(A\mathbf1_S)\right|=5$. In each case (2) forces the corresponding value, and for $p=13$ the product in (2) is exactly $42$.

The [integer verifier](../../../scripts/probes/probe_paley_odd_directions.py) checks 70,156 nonzero binary words at lengths 7, 17, 23 and 31, and tests the projected fibers of every minimum support at those lengths. It checks all 8,222 nonempty binary supports at $p=5,13$ and all 548 grids from their minimizers after changing anchors and deleting one color. Finally it checks the linear quaternary equations and bound at $p=3,5,11,13,19$, enumerating nonzero words of sum zero or one. Every other word is a scalar multiple of one of these.

~~~sh
python3.12 -B scripts/probes/probe_paley_odd_directions.py
~~~
