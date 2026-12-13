# One possible large eigenvalue for small templates

The [matching argument](paley-matched-templates.md) applies to arbitrary row sets, but the completed Gram moment fails at fixed template size. We give a different reduction using only the prescribed partner and one polynomial per ordered tuple of rows. For pairs the input can be the projective two-site coordinate, followed by a cubic. For longer tuples the degree stays bounded at every fixed positive size exponent.

The result is a **written equivalence**, with an [exact finite check](../../../scripts/probes/probe_paley_cubic_covariance.py) of its local identities. It does not bound the remaining eigenvalue. The construction works also over fields of odd nonprime order, where the remaining eigenvalue can be large.

## A matrix defined without a character

Fix an odd prime $p$, write $q=p-1$, and let $A,B$ be arbitrary subsets of sizes $m,n$. Take an even integer $2\le r\le m$. Index rows by the $T=(m)_r$ ordered distinct tuples $i=(a_1,\dots,a_r)$ from $A$. Choose independently per row
$$
 (s_i,t_i)\text{ uniform in }\mathbb F_p^2\setminus\{(0,0)\},
 \qquad R_i\text{ uniform in }\mathbb F_p^\times
$$
with the two choices independent. Form the histogram on nonzero labels
$$
 f_i(b)=R_i(s_i b+t_i)^2\prod_{j=1}^r(a_j-b),\qquad
 h_i(x)=n^{-1}\#\{b\in B:f_i(b)=x\}.
$$
Keep multiplicities and discard zero outputs without changing the denominator. Let $P$ be orthogonal projection off constants on the $q$ labels. Define the positive matrix
$$
 C=\frac qT\sum_i (Ph_i)(Ph_i)^*,\qquad
 \lambda_1\ge\lambda_2\ge\cdots\ge0
$$
with eigenvalues counted with multiplicity. Equivalently $\lambda_1$ is the largest average squared row mean of a test $g$ with $\sum g=0$ and $\sum |g|^2=q$, extended by zero at zero.

Write $D=\|(\chi(a-b))_{A\times B}\|_{\rm op}/\sqrt{mn}$ for the normalized quadratic Paley norm. Put
$$
 L=\mathbb E_{b,d\in B}\left(\mathbb E_{a\in A}\chi((a-b)(a-d))\right)^r,
 \qquad e=\binom r2/m+2/n .
$$
For any $0<\rho<1$, except with probability at most $\rho$,
$$
 \begin{aligned}
 D^{2r}\le L&\le D^2,\\
 L-e\le\lambda_1&\le L+e+H,\qquad \lambda_2\le H,\\
 H&=\frac2n+\frac{3q(r+2)}{Tn}\log(q/\rho).
 \end{aligned}                                                     \tag{1}
$$
Both bounds on $L$ and the lower bound on $\lambda_1$ are deterministic. In fact, with $v=\chi/\sqrt q$, *every* unit vector $w$ satisfies
$$
 \left|\sqrt{w^*Cw}-|\langle v,w\rangle|\sqrt{v^*Cv}\right|\le\sqrt H,
 \qquad |v^*Cv-L|\le e.                                          \tag{2}
$$
Thus whenever $\lambda_1\gg H$ with $H/\lambda_1\to0$, a leading eigenvector recovers the quadratic partition up to global phase with squared overlap at least $1-H/\lambda_1$. The recovery concerns the nonzero output labels.

For $m,n\ge p^\beta$ at fixed $\beta>0$, taking $r$ fixed with $Tn\ge p^{1+\epsilon}$ and $\rho=p^{-10}$ makes $e+H$ power-small. The case $r=2$ applies at balanced sizes above $p^{1/3+\epsilon}$. There is also a **single assignment** of coefficients indexed by all ordered distinct field tuples working simultaneously for all $A,B$ of sizes at least $p^\beta$. Indeed take $r\beta\ge2$ and $\rho=8^{-p}$. Now $T\gg_r p^2$, so $H\ll_r1/n$ and the union bound over at most $4^p$ rectangles suffices. In fact a random assignment succeeds with probability at least $1-2^{-p}$.

Consequently for this assignment, a power saving for the top eigenvalue on all such rectangles is equivalent to a power saving for $D$ there. Ordinary discrepancy for all polynomial set sizes would also imply the operator version with a changed exponent. To see this, use vectors of unit probability $L^2$ witnessing $D$, truncate each above $4/D$ in magnitude at total loss at most $D/2$ by Cauchy, then rescale by $D/4$. The real matrix has real witnesses. Layering positive and negative parts gives a subrectangle with absolute sum at least $D^3 mn/128$. Both relative side sizes are then at least $D^3/128$. For $D$ larger than a sufficiently small negative power of $p$, both sides still have size at least $p^{\beta/2}$.

## Proof

Let $M$ be the Paley matrix divided by $\sqrt{mn}$. The second moment in the definition of $L$ with exponent two equals $\operatorname{tr}((M^*M)^2)$, between $D^4$ and $D^2$ since $\|M\|_F\le1$. Jensen on the absolute square and the pointwise bound by one give the first line of (1).

With the tuple sampled **with replacement**, $L$ equals the mean square of
$$
 c_i=\mathbb E_{b\in B}\prod_{j=1}^r\chi(a_j-b).
$$
Conditioning on distinct labels changes this average by at most $\binom r2/m$ since the integrand is in $[0,1]$. In each row $\sum_x \chi(x)h_i(x)$ is exactly $\chi(R_i)c_i$ up to one omitted input of mass $1/n$. Thus $|v^*Cv-L|\le e$ and $\lambda_1\ge L-e$.

For the other directions let $Q=P-vv^*$ and $X_i=q(Qh_i)(Qh_i)^*$. Any label occurs at most $r+2$ times by the degree bound, whence
$$
 0\preceq X_i\preceq K I,\qquad K=q(r+2)/n .
$$
We claim $\mathbb E X_i\preceq I/n$. Test on a unit vector $w$ orthogonal to constants and $\chi$. For two different inputs $b,d$, the map $(s,t)\mapsto(sb+t,sd+t)$ is invertible. On the event both coordinates are nonzero they are independent uniform nonzero values. Conditional also on $R_i$, the two nonzero outputs are then independent, each uniform on a square class, whenever neither input is a tuple site. The sum of $w$ on either class is zero. Thus every off-diagonal term has expectation zero, including the cases of omitted inputs. For one input outside the tuple the output is nonzero with probability $p/(p+1)$ and uniform on all $q$ labels given that it is nonzero, by $R_i$. Hence exactly
$$
 \mathbb E X_i=\frac{p}{p+1}\frac{|B\setminus\{a_1,\ldots,a_r\}|}{n^2}\,Q.    \tag{3}
$$
Apply [Tropp, Theorem 1.4](https://arxiv.org/pdf/1004.4389#page=4) to $X_i-\mathbb E X_i$. The upper eigenvalue bound is $K$ and the variance parameter is at most $TK/n$ since $X_i^2\preceq KX_i$. With $z=\log(q/\rho)$, the upper deviation of the mean is at most $\sqrt{2Kz/(Tn)}+2Kz/(3T)$ except with probability $\rho$. This proves $\|QCQ\|\le H$.

The same bound holds for the compression to $v^\perp$, since $C$ kills constants. Minimax gives the bound for $\lambda_2$. Apply the triangle inequality in the seminorm induced by $C$ to the decomposition along $v$ and its orthogonal complement to get (2). Cauchy on the two components gives $\lambda_1\le v^*Cv+H$. Finally for a unit leading eigenvector $w$, $v^*Cv\ge\lambda_1 |\langle v,w\rangle|^2$ and, more directly, projecting the positive matrix inequality $C\succeq\lambda_1 ww^*$ onto $v^\perp$ gives $\lambda_1(1-|\langle v,w\rangle|^2)\le H$.

## Sampling cost and the two-site version

Every realization has at least $n-r-1$ nonzero entries per row counted with multiplicity. Thus
$$
 \lambda_1\ge\frac{\operatorname{tr} C}{T}\ge
          \frac1T\left(\frac{q(n-r-1)}{n^2}-1\right).
$$
Here the first inequality uses rank and the second uses the sum of squared integer counts. In the sparse regime $r+1=o(n)$, $n=o(p)$, a relative power saving requires $Tn\ge p^{1+\Omega(1)}$. This explains the size condition for one draw per tuple. It does not assert a lower bound for the original Paley norm.

At $r=2$ one may instead use the [two-site template](paley-matched-templates.md) itself. For each ordered pair set $u=(a_1-b)/(a_2-b)$, omitting both anchors. Replace $f_i(b)$ by $R_i u(s_i u+t_i)^2$. The coordinate $u$ is injective and its quadratic character equals the original two-site product. The proof of (3) now uses distinct $u$ values and the degree bound drops to three. Equations (1) and (2) hold unchanged. The cubic is additional to the projectivity. The matching alone has too few rows at sparse sizes, so here we use **all** ordered pairs.

The independent square factors remove the other directions because they randomize within each square class. This also explains the limitation of the reduction. For example over a square field take $A,B$ disjoint large subsets of the subfield. The signed rectangle is constant and $L=1$ even though (3) holds. A prime-field bound for the remaining direction is still needed.

## Finite-field identity in Lean

[The covariance lemma](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCubicMoment.lean)
works over any finite field of size $p$. Remove the roots of $P$ from $B$
and extend $w$ by zero at zero. If $\sum_t w(zt^2)=0$ for every $z$, then
$$
 \sum_{r,s,t}\left(\sum_{b\in B} w(rP(b)(sb+t)^2)\right)^2
 = |B|p(p-1)\sum_x w(x)^2 .
$$
Distinct sites give independent affine evaluations. This kills the
off-diagonal terms, and a change of variables gives the diagonal sum.
This formal result covers the second moment after completing the mask
variables. The concentration argument is written. The quadratic character
itself fails the vanishing sum condition and its contribution is still open.
