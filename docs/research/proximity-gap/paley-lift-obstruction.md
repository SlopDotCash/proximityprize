# Why independent lifts do not spread a bad Paley prime

Let $p$ be an odd prime. Prescribe arbitrary sets $A,B\subset\mathbb F_p$ of sizes $a,b$ with $m=\min(a,b)>0$. Use representatives in $[0,p)$. Independently lift each label to
$$
                   X_i=x_i+pU_i,\qquad Y_j=y_j+pV_j
$$
where $U_i,V_j$ are uniform in $\{0,\ldots,H-1\}$, with $H\le p$. Even if a label occurs on both sides take the two lifts independently. Let $M_q$ be the labelled matrix $(\chi_q(X_i-Y_j))_{ij}$. These lifts preserve the entire matrix at $p$.

For every $t>0$, with probability at least $1-6p^2e^{-t}$, **simultaneously for all other primes $q\in[p,2p]$** one has
$$
           \frac{\|M_q\|^2}{ab}
                 \le 2e^4 p/H^2 +(1+e^2)t/m.                         \tag{1}
$$
This is independent of the signs at the original prime. For $m\ge p^\epsilon$ and $0<\delta<\min(1/2,\epsilon/2)$, take $H=\lceil C p^{1/2+\delta}\rceil$ with a sufficiently large absolute constant $C$. Then the fraction of lifts with even one other prime of normalized norm $>p^{-\delta}$ is $\ll p^2\exp(-c m p^{-2\delta})$. This also holds for the distinct-reduction norms when $\max(a,b)\le\sqrt p$, on adjusting constants. In particular a family of exceptional lifts obtained by conditioning on any event of probability $\ge p^{-O(1)}$ still has negligible chance of propagating bias to another prime under this sampling scheme.

## Proof

Use the following consequence of [Tropp, Matrix Chernoff II, Corollary 5.2](https://arxiv.org/pdf/1004.4389#page=20). For independent positive semidefinite $d\times d$ matrices bounded by $RI$ and with $\mu$ the norm of the sum of their expectations, the norm of the sum is at most $e^2\mu+tR$ except with probability $d e^{-t}$. Indeed at threshold $s\ge e^2\mu>0$ the bound is at most $d(e\mu/s)^{s/R}$. The zero-expectation case is immediate.

Fix $q>p$ and let $C_q$ be the full $q$ by $q$ quadratic-character matrix on the affine line. It has norm $\sqrt q$ by $C_q C_q^*=qI-J$. Write $\mu,\nu$ for the averages of the probability laws of the row and column reductions. Each has maximum atom at most $1/H$, since the step $p$ is invertible modulo $q$ and $H\le q$. Denote diagonal multiplication by $D$ with a subscript. Thus
$$
                       \|D_{\sqrt\mu}C_qD_{\sqrt\nu}\|^2\le q/H^2 .
$$

Sample the rows first. Form the $a$ by $q$ matrix $R$ whose $i$-th row is $a^{-1/2} C_q(X_i,\cdot)D_{\sqrt\nu}$. Then $R^*R$ is the sum of independent positive semidefinite matrices of norm at most $1/a$, and its expectation is the Gram matrix of $D_{\sqrt\mu}C_qD_{\sqrt\nu}$. Except with probability $qe^{-t}$,
$$
                          \|R\|^2\le e^2q/H^2+t/a .
$$
Conditioning on the rows, $M_qM_q^*/(ab)$ is a sum of independent positive semidefinite matrices of norm at most $1/b$ with conditional expectation $RR^*$. Apply the same inequality, at failure probability $ae^{-t}$. The union bound over the primes gives (1). The argument also works with arbitrary independent reduction laws at a fixed $q$ with $H^{-2}$ replaced by $\|\mu\|_\infty\|\nu\|_\infty$.

If $a,b\le\sqrt p$, expose one side of size $s$ in order at the fixed $q$. Each next label has conditional probability at most $s/H$ of colliding with an earlier one. Thus the probability of fewer than $s/2$ distinct reductions is at most $2^s(s/H)^{s/2}$. For $H\ge C\sqrt p$ with $C$ large this is exponentially small in $s$. Restrict to one representative each, losing at most two in normalized norm. Take $t=c m p^{-2\delta}$ in (1) with $c$ small and $C$ large, and union bound the collision exceptions.

## A second obstruction for imposing a few quadratic conditions

Assume the uniform twist-grid theorem for squarefree sextics over $\mathbb Q$ as in the [twist note](paley-uniform-twist-grid.md). Choose any distinct rational projective sites on each side with fixed rational representatives. Let $G$ be the finite elementary abelian group spanned in $\mathbb Q^\times/\mathbb Q^{\times2}$ by the nonzero determinants $[x_i,y_j]$. One can include any additional finite list of square classes. For $\omega$ a uniform homomorphism $G\to\{\pm1\}$ define $M_\omega(i,j)=\omega([x_i,y_j])$ with zeros retained. For every fixed positive integer $r$,
$$
 \Pr\left(\frac{\|M_\omega\|}{\sqrt{ab}}>u\right)
                      \ll_r (u^{-12}/b)^r
                 \qquad\text{if }u^{12}\ge C_0 a^{-3}.                \tag{2}
$$
Indeed the [repeated-row inequality](paley-grid-moments.md) at $h=6$ shows that on the event, the average over ordered distinct row sextuples, with denominator $a^6$, of the squared normalized column sum of their products is $\gg u^{12}$. Raise the average to $r$ by Jensen with zero padding. For each sextuple, averaging the resulting $2r$-th moment in $\omega$ counts exactly the nonzero square products, divided by $b^{2r}$, by character orthogonality. The fixed form is a squarefree sextic. The grid theorem gives $O_r(b^{-r})$, proving (2).

For $a,b\ge p^\epsilon$ and $u=p^{-\delta}$ with $12\delta<\epsilon$, (2) is $O_M(p^{-M})$ for every fixed $M$. Consequently **no nonempty assignment of $O(\log p)$ quadratic sign tests can force this bias**. Indeed its solution set has probability at least $2^{-O(\log p)}$ and conditioning on it still gives a superpolynomially small upper bound. This includes adaptive tests along any single consistent branch of that depth. The bound remains valid for polynomially many templates chosen before $\omega$, using one group generated by all their classes. The same reasoning gives the rank obstruction $\dim_{\mathbb F_2}G/\log p\to\infty$ for these grids, since the trivial homomorphism yields norm at least $(1-1/m)\sqrt{ab}$.

These are two different obstructions. The first is unconditional and concerns actual primes and independent lifts. The second concerns the uniform distribution on abstract characters. Actual primes in a dyadic interval may occupy a tiny exceptional part of this character space. Neither result excludes deliberately correlated lifts on a very thin event or proves a power saving at the original prime.


## Short projective representatives

For $a,b\le\sqrt p$ the independent-lift obstruction also holds for rational projective labels of height $O(p^{3/4+\delta/2})$, with $0<\delta<1/2$. More precisely, after a common projectivity of the prescribed sites there are lists of $H=\lceil C p^{1/2+\delta}\rceil$ primitive representatives per site of this height, all representing that site modulo $p$ and all distinct projectively modulo **every** prime $q\in(p,2p]$ within each list. Sample independently from these lists. Each secondary field has atom bound $1/H$ for each site, so (1) holds with the same threshold and a failure probability at most $8p^2e^{-t}$. Indeed the full projective determinant character matrix has Gram matrix $qI$ by adding the infinity row and column to the affine identity, so the same two Chernoff bounds apply in dimension $q+1$. At the original prime the norm is unchanged by the projectivity and row and column signs.

Here are details of the construction. For $x\in\mathbb P^1(\mathbb F_p)$ let $\Lambda_x$ consist of integer pairs reducing to the line $x$ (including zero). This lattice has covolume $p$. Let $\lambda_x$ be the Euclidean norm of a shortest nonzero vector. There are $O(T^2)$ sites with $\lambda_x<T$ when $1\le T<p$, by enumerating short integer vectors. Take $T=\sqrt{p/H}$. A uniformly random common projectivity maps each site uniformly, and hence the expected number of sites with $\lambda_x<T$ after applying it is $O((a+b)/H)=o(1)$. Fix a projectivity avoiding them.

For each remaining site choose a shortest vector $v$ of length $\lambda=\lambda_x$. We have $\lambda\ll\sqrt p$ by the pigeonhole principle on the $p$ cosets of the lattice. The vector is primitive in the lattice by minimality, so complete it to a lattice basis $v,w$. Reduce $w$ by a multiple of $v$ until its component parallel to $v$ has magnitude at most $\lambda/2$. The perpendicular length is $p/\lambda$, so $|v||w|\ll p$ and $\max(|v|,|w|)\ll\sqrt{pH}$.

Put $L=C'\sqrt{pH}$ for a sufficiently large absolute $C'$. Consider vectors $iv+jw$ with $1\le i\le\lfloor L/(2|v|)\rfloor$ and $1\le j\le\lfloor L/(2|w|)\rfloor$. There are $\gg L^2/p$ pairs, of which at least a $1-\sum_{k\ge2}k^{-2}>0$ fraction are coprime by the union bound. Take $C'$ sufficiently large to have at least $H$ such pairs. Each resulting vector has length at most $L<p$ for all sufficiently large $p$, is primitive in the lattice and also in $\mathbb Z^2$, since division by a common prime distinct from $p$ would preserve membership in the lattice. Each pair of distinct such directions has nonzero determinant divisible by $p$ and of absolute value at most $L^2=o(p^2)$. Thus it cannot be divisible by any $q>p$. This proves the simultaneous distinctness claim.
