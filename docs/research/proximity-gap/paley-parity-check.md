# A parity check at the Reed–Solomon interpolation threshold

The [trace calculation](paley-gram-transfer.md) gives a cancellation at six sampled sites. To see what is special about six, vary the degree of the completed family along with the tuple length. At $2r$ sites, binary forms of degree $2r-2$ give a Reed–Solomon evaluation code with a single check equation. Its character sum is exact. Repetitions either make the sum vanish or leave a count of forms with no zeros on the sampled sites.

This approach gives a fourth moment for arbitrary real weights, with the split and nonsplit contributions separated. It also explains the cost of using a higher degree. All estimates here are finite. No bounds for curves are needed.

## The complete sum

Let $p$ be an odd prime, $r\ge2$, $2r\le p$, $D=2r-2$. Write $\mathcal Q_h$ for nonzero homogeneous binary forms of degree $h$ over the field, modulo nonzero scalar. There are $N_h=(p^{h+1}-1)/(p-1)$ such classes. Choose representatives. At $x$ on the projective line evaluate using $(x,1)$ or $(1,0)$ at infinity. For an ordered $2r$-tuple from the line consider
$$
 \Sigma_D(\mathbf x)=\sum_{Q\in\mathcal Q_D}\prod_i\chi(Q(x_i)).
$$
This is independent of representatives and invariant under projective changes of variable because both $D$ and the tuple length are even. Set $\ell=|\{x_i\}|$. Then
$$
 \Sigma_D(\mathbf x)=
 \begin{cases}
 p^{r-1} &\ell=2r,\\
 \displaystyle\sum_{j=0}^{\min(D,\ell)}(-1)^j\binom{\ell}j N_{D-j}
   &\text{all multiplicities even},\\
 0&\text{otherwise}.
 \end{cases}                                                        \tag{1}
$$

If a site repeats, evaluation on the distinct sites is surjective by interpolation. When some multiplicity is odd the sum over its coordinate vanishes. Here one may include the zero form and divide by $p-1$. When all are even count classes that avoid vanishing at any of the sites. Vanishing at $j$ distinct sites is divisibility by a product of $j$ distinct linear factors, giving the second line by inclusion-exclusion.

For distinct sites, choose a chart in which all are finite. Set $d_i=\prod_{j\ne i}(x_i-x_j)$. Extracting the leading coefficient from Lagrange interpolation says precisely that the values are $Q(x_i)=d_i u_i$ with $\sum_i u_i=0$, each word attained once before scalar quotient. The product of the $d_i$ has character $\chi(-1)^r$ by pairing opposite differences.

Let $J_n(t)$ be the sum of products of characters on words of length $n+1$ with sum $t$. The two-coordinate sum is
$$
 J_1(t)=\chi(-1)(p\mathbf1_{t=0}-1).
$$
At zero this follows by counting. For $t\ne0$ the change $u\mapsto(u-t)/u$ on nonzero $u$ covers the field except $1$. Convolution with $\chi$ therefore gives, by induction from $J_0=\chi$,
$$
 J_{2s}(t)=(p\chi(-1))^s\chi(t),\qquad J_{2s+1}(t)=(p\chi(-1))^s J_1(t).
$$
At $s=r-1,t=0$ the denominator sign cancels. Division by $p-1$ proves (1). Lean proves [the convolution, sign and scaled sum](../../../ArkLib/Research/ProximityGap/Frontier/PaleyParityCheck.lean). The interpolation identification and multiplicity split are written here.

## How much this gives for Paley columns

Let $A$ be an $m$-set on the line, $m>0$. Define $L_Q=m^{-1}\sum_{x\in A}\chi(Q(x))$. Expanding gives
$$
 \sum_{Q\in\mathcal Q_D}L_Q^{2r}=\mathbb E_{\mathbf x\in A^{2r}}\Sigma_D(\mathbf x)
 \le p^{r-1}+N_D(2r-1)!!\,m^{-r}.                                   \tag{2}
$$
The probability bound pairs equal positions. On the left keep two disjoint families, squares $G^2$ and forms $H G^2$ with $H$ a squarefree quadratic. The latter representation is unique in projective classes by factorization. For degree $e\ge0$, the fraction of $G$ vanishing at a given site is $(p^e-1)/(p^{e+1}-1)\le 1/p$. Write $b_e$ for one minus this fraction. Averaging first over $G$ and applying convexity gives
$$
 N_{r-1} b_{r-1}^{2r}
 + N_{r-2} b_{r-2}^{2r} \sum_{H\ {\rm squarefree}} L_H^{2r}
 \le p^{r-1}+N_D(2r-1)!!\,m^{-r}.
$$
Here $G$ has degree $r-1$ in the first term and degree $r-2$ in the second. Since $N_{r-1} b_{r-1}^{2r}=p^{r-1}+O_r(p^{r-2})$, the squarefree sum is $O_r(1+(p/m)^r)$. When $A$ is finite in the chosen chart, the split part alone equals half the [ordered distinct Gram moment](paley-gram-transfer.md) $V_r$. Thus $V_r=O_r(1+(p/m)^r)$ at **every** order. The small error at fixed $r$ and dense $A$ does not persist at growing $r$ for sparse $A$. Even the square-root estimate for the original responses from (2) costs $(p/m)^{r/2}$.

## The fourth moment for signed weights

Take real weights $w_x$ on all $p+1$ sites and center them to $v_x=w_x-\sum_z w_z/(p+1)$. Write $E=\sum_x v_x^2$, $F=\sum_x v_x^4$. For each squarefree quadratic $H$ put $U_H=\sum_x w_x\chi(H(x))$. The character column is balanced, so $U_H$ is unchanged by centering. Indeed for a genuine quadratic with nonzero discriminant the finite character sum is minus the character of its leading coefficient, by completing the square and counting solutions of $(u-v)(u+v)=c$ for $c\ne0$. Infinity cancels it. The other case is linear on the finite chart.

The exact identity is
$$
 \boxed{\displaystyle\sum_{H\ {\rm squarefree}} U_H^4
       =3p^2 E^2-(p+1)(2p+1)F.}                                     \tag{3}
$$
For all quadratic classes, (1) gives $p$ on four distinct sites, $p^2-p$ on two pairs, and $p^2$ on a quadruple. All remaining cases vanish. Writing $e_4$ for the elementary symmetric polynomial, the total is
$$
 24p e_4(v)+3(p^2-p)(E^2-F)+p^2 F.
$$
Newton's identities at zero sum give $24e_4(v)=3E^2-6F$. Each discarded square has one projective zero and contributes $v_x^4$ there in the centered calculation. Subtracting $F$ proves (3).

One can also expand the squarefree sum directly. For a tuple of four sites let $P$ be the number of coincident pairs of positions, $T$ the number of coincident triples, $R$ the number of perfect matchings pairing equal sites, and $I$ the indicator that all four sites agree. Then
$$
 \sum_{H\ {\rm squarefree}}\prod_i\chi(H(x_i))
      =3-(p+1)P+(2p+1)T+p^2R-(p+1)(2p+1)I.                          \tag{4}
$$
Indeed subtract $p+1-\ell$ squares from (1) in each of the five multiplicity types. These give $3$ for four distinct, $2-p$ for a single pair, $1-p$ for a triple, $(p-1)^2$ for two pairs and $p^2-p$ for a quadruple. Contracting (4) against four copies of $v$ kills every summand with a free index. The three matchings give the positive term of (3). Lean checks [the weighted identity given (4)](../../../ArkLib/Research/ProximityGap/Frontier/PaleyQuadraticFrame.lean).

The [pair energy identity](paley-pair-energy.md) keeps the indices in two pairs and gives a norm bound for the split operator on all pair coefficients.

## Recovering the split contribution

The split forms $H$ correspond to unordered pairs of distinct projective labels. Let $c_y(x)$ be the character of a linear form vanishing at $y$. With the standard representatives, the matrix of these columns has orthogonal rows of squared length $p$. For unequal finite rows the finite sum is $-1$ and the infinity column adds $1$. For a pair involving infinity use the zero character sum, choosing forms $X-yZ$ and $Z$. The off-diagonal weighted moment is
$$
 \mathcal V(w)=\sum_{y\ne z}\left(\sum_x w_x c_y(x)c_z(x)\right)^4
      =2\sum_{H\ {\rm split}} U_H^4 .
$$
All split and nonsplit sums below run over squarefree classes.

Both families have the same second moment,
$$
 \sum_{H\ {\rm split}} U_H^2=\sum_{H\ {\rm nonsplit}} U_H^2
                         =\tfrac12(p^2-1)E.
$$
For split forms use $v$ and sum over ordered pairs, including the diagonal. Orthogonality gives $p^2 E$. The diagonal costs $E$ since $\sum_x v_x c_y(x)^2=-v_y$. For the total over all quadratics the same $p^2 E$ follows by independence of two evaluations, with zero form included before projectivizing. The squares again cost $E$.

There are $p(p-1)/2$ irreducible classes. Cauchy–Schwarz on their second moment and (3) now give
$$
 \boxed{\displaystyle
 \mathcal V(w)\le
 \left(6p^2-\frac{(p+1)^2(p-1)}p\right)E^2-2(p+1)(2p+1)F.}           \tag{5}
$$
For $w=\mathbf1_A/m$ with $A$ finite in the chart, $E=1/m-1/(p+1)$, so $V_2\le(5+o(1))p^2/m^2$. Combining this with the Gram transfer only controls the original responses on the scale $p/m$. In particular the independent irreducible contribution matters to the constant but gives no new exponent here.

The [exact verifier](../../../scripts/probes/probe_paley_parity_check.py) checks the second and fourth moments and (5) on every support in the projective lines over $5,7,11$ and every signed weight vector with entries in $\{-2,0,1\}$ over $5,7$. In four more cases it expands the complete moment by direct enumeration of forms and compares with (1) including ordered tuple multiplicities.

| $p$ | $r$ | $m$ | Distinct contribution | All-even contribution |
|---:|---:|---:|---:|---:|
| 5 | 2 | 5 | 600 | 1,325 |
| 7 | 3 | 6 | 35,280 | 4,115,706 |
| 11 | 3 | 8 | 2,439,360 | 72,281,528 |
| 11 | 4 | 8 | 53,665,920 | 343,791,347,768 |
