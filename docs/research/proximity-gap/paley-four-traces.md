# A four-trace bound on the original Paley Gram moment

The [pencil calculation](paley-pencil-moments.md) averages over rational changes to the first set. Here the set stays in its original position. The idea is to keep four complete sums over the **same** tuple, through the fourth extension field. The signs of the mixed moments are known even when those of the individual summands are unknown. A variance inequality then lowers the coefficient of the linear remainder.

Let $p$ be an odd prime, $A\subseteq\mathbb F_p$ have size $m>0$, $c_y(x)=\chi(x-y)$ at finite $y$, and $c_\infty(x)=1$. For fixed $r\ge3$ put $D=2r-2$, $d=D-3$. The following is a written estimate for ordered pairs:
$$
\begin{aligned}
 V_r &= \sum_{\substack{y,z\in\mathbb P^1(\mathbb F_p)\\y\ne z}}
       \left(\frac1m\sum_{x\in A}c_y(x)c_z(x)\right)^{2r}\\
 &\le \left(\frac{D(D-1)(D-3)}{3D-4}-1\right)p
              +O_r(1+p^4m^{-r}).                                      \tag{1}
\end{aligned}
$$
For comparison, bounding the first complete sum on each nonexceptional tuple separately gives coefficient $D^2-1$ with the smaller error $O_r(1+p^2m^{-r})$. The trade is useful when $m^r$ is much larger than $p^3$. For example at $r=5$ the coefficient falls from $63$ to $13$ in that range.

The [reweighted variance calculation](paley-gram-transfer.md) keeps this coefficient with error $O_r(1+p^3m^{-r})$. It also gives a separate estimate at $r=3$.

## Mixed moments have known signs

Choose $\mathbf a=(a_1,\ldots,a_{2r})$ uniformly with replacement from $A$. Write
$$
 S_j=1+\sum_{u\in\mathbb F_{p^j}}\prod_i\chi_{p^j}(a_i-u),\qquad
 (X,Y,Z,T)=(S_1/\sqrt p,S_2/p,S_3/p^{3/2},S_4/p^2).
$$
For a monic polynomial $H$ put $\varepsilon_H=\prod_i\chi(H(a_i))$. Any product of these signs has nonnegative expectation, since
$$
 \mathbb E\prod_\nu\varepsilon_{H_\nu}
     =\left(m^{-1}\sum_{x\in A}\prod_\nu\chi(H_\nu(x))\right)^{2r}.
$$
Each $S_j$ is a sum with nonnegative coefficients of such monomials, including the constant. Indeed the roots of an irreducible $H$ of degree $e\mid j$ give $e\varepsilon_H^{j/e}$ by the norm formula. In particular $\mathbb E XZ\ge0$.

Assume $p\ge2r$. Put $\kappa=1-(2r-1)/p$, $\kappa_4=1-(2r-1)/p^2$, $\ell=|\{a_i\}|$. The contribution of the subfield and infinity to $Y$ is $J=(p+1-\ell)/p\ge\kappa$, and for $T$ the corresponding contribution from $\mathbb F_{p^2}$ and infinity is at least $\kappa_4$. Therefore
$$
 \mathbb E Y\ge\kappa,\qquad
 \mathbb E X^2Y\ge\kappa\mathbb E X^2,\qquad
 \mathbb E X^2T\ge\kappa_4\mathbb E X^2 .
$$
There is also the diagonal of the irreducible quadratics:
$$
        \mathbb E X^2Y^2\ge
             \left(\kappa^2+2(1-1/p)\right)\mathbb E X^2.             \tag{2}
$$
In fact $Y=J+(2/p)\sum_{\deg H=2,\ H\ {\rm irreducible}}\varepsilon_H$ with monic $H$. The square of each of the $(p^2-p)/2$ signs is one. Mixed terms with $J$ also have nonnegative expectation after multiplying by $X^2$, since $pJ=1+\sum_{y\in\mathbb F_p}\varepsilon_{X_{\rm var}-y}^2$ where $X_{\rm var}$ denotes the polynomial variable. This explains why one can retain both terms in (2).

## A pointwise variance bound

Suppose at least one multiplicity in $\mathbf a$ is odd. Let $k$ be the number of sites of odd multiplicity and $e$ the number of positive even multiplicities. Then $k\ge2$ is even. The four normalized sums have the form
$$
       S_j/p^{j/2}=-\sum_{i=1}^D z_i^j,\qquad 1\le j\le4,
$$
where $k-2$ entries have modulus one, $e$ have modulus $p^{-1/2}$ and the rest are zero.

Indeed take the smooth projective curve given by the square root of the monic product of the $k$ odd factors. Its genus is $(k-2)/2$ and it has two points at infinity. Its zeta numerator has $k-2$ reciprocal roots of modulus $\sqrt p$, giving the same normalized eigenvalues in all four traces by the [curve zeta formula and Weil theorem](https://www.math.tau.ac.il/~rudnick/papers/acta2010.pdf#page=1). Each deleted even site removes a sign raised to the $j$th power, adding that sign divided by $\sqrt p$ to the eigenvalue list. There is room to pad since $k+2e\le2r$.

Write $z=x+iw$, $y=\Re(z^2)$. For **every** $|z|\le1$ there is a nonnegative defect
$$
\begin{aligned}
 &d^2(1+y)+2dX(x+\Re(z^3))+X^2(1+\Re(z^4))-2(dx+Xy)^2\\
 &\hspace{2em}=(1-|z|^2)\left((d+Xx)^2+X^2(1+w^2)\right)\ge0 .
\end{aligned}
$$
Expanding the real parts proves the identity. Thus the deleted sites and zero padding need no separate size restriction. Summing this identity over the spectrum and applying Cauchy–Schwarz to $dx_i+Xy_i$ gives
$$
 2(dX+XY)^2\le D\left(d^2(D-Y)-2dX(X+Z)+X^2(D-T)\right).
$$
Expanding and putting $a=2d^2+2Dd-D^2$ gives
$$
 a X^2+4d X^2Y+2Dd XZ+D X^2T+2 X^2Y^2
                     \le Dd^2(D-Y).                                  \tag{3}
$$

For the omitted all-even tuples $S_j=p^j+1-\ell$, so (3) holds with an additional $12D^2p^3$ on the right. Indeed $|a|\le3D^2$, $|S_j|\le p^j$ and $D\le p$. Their probability $\pi$ is at most $(2r-1)!!m^{-r}$ by pairing. This is the source of the fourth power in the error in (1).

## Returning to the original set

Put
$$
 B=a+4d\kappa+D\kappa_4+2(\kappa^2+2(1-1/p)).
$$
Taking expectations in (3) and using all the signed inequalities above yields
$$
        B\mathbb E X^2\le Dd^2(D-\kappa)+12D^2p^3\pi.
$$
As $p$ tends to infinity, $B=(3D-4)(D-3)+O_r(1/p)$ is eventually positive. Expanding $S_1^2$ and keeping its exact diagonal gives
$$
 p\mathbb E X^2=V_r+p+1-m+m(1-1/m)^{2r}.
$$
The last three terms after $p$ together have size $O_r(1)$. Substitution proves (1).

Lean checks the [disk inequality, variance bound (3) and summation step](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFourTraces.lean). The last step takes the mixed inequalities and a pointwise error allowance as hypotheses. The curve representation, counting of tuples, mixed estimates and asymptotic statement (1) are written arguments.

The [verifier](../../../scripts/probes/probe_paley_four_traces.py) constructs the extensions independently, using two quadratic norms for degree four. It checks (2), (3), the Gram expansion, the other mixed inequalities and the bound with exact $\pi$ at $(p,r,m)=(7,3,4),(17,4,6),(19,5,5)$. Grouping ordered tuples by multiplicities covers 4,096, 1,679,616 and 9,765,625 tuples respectively. The verifier checks identities even when the error in (1) is too large for a numerical improvement.

The coefficient of $p$ is still positive. The [operator criterion](paley-pencil-moments.md) requires $V_r=o(b^2)$ by a power of $p$ for partner size $b$. In particular (1) does not reach arbitrary $b=p^\epsilon$ at $\epsilon<1/2$.
