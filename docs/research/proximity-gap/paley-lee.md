# Small Lee weights in the projective Paley code

Let $p\ge13$ be prime, $d=(p-1)/2$, and $I=\mathbb P^1(\mathbb F_p)$. Use the symmetric integer matrix
$$
 C(t,u)=\chi(t+u),\quad C(t,\infty)=C(\infty,t)=1,\quad C(\infty,\infty)=0
$$
for finite $t,u$, with $\chi(0)=0$. Let $D$ be evaluations of homogeneous binary forms of degree $d$ at $(t,1)$ and $(1,0)$. For every word in $D$, take its **centered** lift $x\in[-d,d]^I\cap\mathbb Z^I$. Write
$$
 L=\|x\|_1,\qquad c=Cx/p,\qquad h=|\operatorname{supp} c|.
$$
Then $L$ is its Lee weight. The [integral lift theorem](paley-integral-rs.md) gives integral $c$ and $x=Cc$. Changing the lift by a multiple of $p$ changes $c$ and can invalidate the conclusions about $h$.

**Exact low spectrum.** Strictly below $3d$, the nonzero words are precisely the following.

* A single signed column has weight $p$ and two distinct signed columns have weight $p+1$.
* Four distinct signed columns give all the other weights in the range. These additional levels are exactly
$$
    (3p+3-t)/2,\qquad 6<t\le 2\sqrt p,\quad t\equiv p+1\pmod4 .
$$
At each such level the number of words is
$$
  \frac{p(p^2-1)}3\,\#\{\lambda\in\mathbb F_p\setminus\{0,1\}: |a(E_\lambda)|=t\},
  \qquad E_\lambda:\ Y^2=X(X-1)(X-\lambda),
$$
where $a(E)=p+1-\#E(\mathbb F_p)$. In particular for $p\ge19$ the third nonzero Lee weight is $(3p+3-T)/2$ with $T$ the largest integer at most $2\sqrt p$ congruent to $p+1$ modulo four.

**The boundary.** At $3d$ there are two-row agreement words for every $p$. They reach absolute value $d$ in two coordinates and at most one elsewhere. There are also three-column words if $p\equiv3\bmod4$ and four-column words with $t=6$ if $p\equiv1\bmod4$. Excluding further words at equality uses one small finite enumeration. The strict spectrum is independent of that check.

**Asymptotic rigidity.** There are absolute constants $K,p_0$ such that for $p>p_0$, every nonzero word satisfying
$$
                          L\le 2p-K\sqrt p
$$
is either a sum of at most six distinct signed columns or one of the exact two-row agreement words. Conversely all those words lie in this range for sufficiently large $p$. This still leaves open Paley discrepancy at general polynomial sizes. A signed sum of $h$ columns has squared norm $ph$, and the desired discrepancy estimate must control prescribed coordinates even when the full Lee weight is much larger than $2p$.

The [periodic staircase method](paley-periodic-staircase.md) gives another proof of asymptotic rigidity and a [classification up to $35p/16-D\sqrt p$](paley-lee-gaps.md), including the exact offsets around $2p$.

These are written arguments. The companion integer probe checks finite cases. The asymptotic argument uses Hasse–Weil estimates and has no finite computational hypothesis.

## Why a small Lee word has signed coefficients

The quadratic character correlation gives $C^2=pI$. Indeed the finite off-diagonal correlation sums to $-1$ by dividing the two linear factors, and the infinite coordinate adds one. Each finite column modulo $p$ is the evaluation of $(X+uY)^d$, and the last column is the evaluation of $Y^d$. These span $D$ by the Vandermonde determinant and the nonvanishing of all binomial coefficients in degree $d<p$. Thus $Cx=0\bmod p$ for every integral lift of a word in $D$, and $c=Cx/p$ is integral with $x=Cc$. Conversely all $Cc$ with $c$ integral are lifts. For the general weighing-matrix results on the minimum Lee weight, reduction, self-duality and rank, see [Etzion, Vardy and Yaakobi, §II, Theorems 1, 2 and 4](https://arxiv.org/pdf/1210.5725#page=5). The particular polynomial description here gives Hamming weight at least $p+1-d=d+2$ for nonzero words, by the root bound for a binary form. We use no MDS claim about arbitrary conference matrices.

Throughout the small-weight range $L<2p$, the identity $p|c_i|\le L$ forces $c_i\in\{-1,0,1\}$. Put $S=\operatorname{supp}c$, $J=-S$ with $-\infty=\infty$, $y_t=|x_t|$ and $q=\min(h,d)$. Then
$$
 \sum_t y_t^2=ph,\qquad y_t\le q,\qquad y_t\equiv h-\mathbf1_J(t)\pmod2.       \tag{1}
$$
The use of centered representatives is essential for $y_t\le d$.

## Parity and Hamming bounds

If $h$ is odd, every $t\notin J$ has $1\le y_t\le q$, so $y_t^2\le(q+1)y_t-q$ there. On $J$ use $y_t^2\le qy_t$. Thus
$$
 (q+1)L\ \ge\ ph+q(p+1-h).
$$
For $h\le d$ this reads $(h+1)(L-3d)\ge(h-3)(d-h)$. For $h>d$ it gives $L\ge3d+h-d$.

For even $h$ and even $q$, on $J$ we have $1\le y_t\le q-1$, and elsewhere positive values lie between $2$ and $q$. Apply
$$
 y_t^2\le qy_t-(q-1)\quad(t\in J),\qquad
 y_t^2\le(q+2)y_t-2q\mathbf1_{\{y_t>0\}}\quad(t\notin J).
$$
There are at least $d+2-h$ nonzeros outside $J$, and $\sum_J y_t\ge h$. Summing yields
$$
 (q+2)L\ge ph+(q+1)h+q(p+3-2h).
$$
For $h\le d$ this says $(h+2)(L-3d)\ge(h-6)(d-h)$. For $h>d$ it gives $L\ge3d+h-d$.

If $h$ is even and $q$ odd, then $q=d<h$. On $J$ use $1\le y_t\le d$ and outside it use $2\le y_t\le d-1$ for each positive value. The two corresponding secant lines give
$$
 (d+1)L\ge ph+dh+(d-1)(p+3-2h)
          =(d+1)(3d+h-d)+2(h-2).
$$

It follows that only $h=1,2,4$ can contribute below $3d$. Single columns have weight $p$. Two signed columns agree on $d$ rows, disagree on $d$, and have distinct zero rows, giving weight $2d+2=p+1$.

## Four sites and every attainable trace

For $h=4$ write $g_u(t)=c_u C(t,u)$ and $\Phi=\sum_t\prod_{u\in S}g_u(t)$. On $J$, $y_t=1$ or $3$, so $4y_t-y_t^2=3$. Elsewhere $4y_t-y_t^2=4$ exactly when $y_t=2$ and is zero otherwise. This middle event is equivalent to $\prod g_u(t)=-1$. Thus
$$
              L=p+3+\frac{p-3-\Phi}2=\frac{3p+3-\Phi}2.               \tag{2}
$$

For projective normalization put $v_t=(t,1)$, $v_\infty=(1,0)$. Up to the fixed column sign $\chi(-1)$ at infinity, $C(t,u)=\chi(\det(v_t,v_{-u}))$. A projective change applied simultaneously to $t$ and the roots $-u$ therefore changes the matrix by permutations and row and column signs. This follows by taking determinants and accounting for the scalar needed to restore each standard representative. In particular absolute row sums with transported signs are preserved up to permutation. Products over an even number of columns change only by a common sign after reindexing.

Send an ordered triple of distinct roots to $\infty,0,1$ by the unique projective map doing so, and denote the fourth image by $\lambda$. The unsigned product sum then equals, up to a sign,
$$
 \sum_{t\in\mathbb F_p}\chi(t(t-1)(t-\lambda))=-a(E_\lambda).
$$
The missing projective row contributes zero. The three finite branch points give full rational two-torsion, so $4\mid p+1-a(E_\lambda)$. This congruence holds for either sign of the trace. The Hasse bound gives $|\Phi|\le2\sqrt p$.

Conversely for any $0<t\le2\sqrt p$ with $t\equiv p+1\bmod4$, we have $(p,t)=1$ since $p\ge13$. [Waterhouse, Theorem 4.1(1)](https://www.numdam.org/article/ASENS_1969_4_2_4_521_0.pdf#page=17) gives an elliptic curve over $\mathbb F_p$ with trace $t$. Its order is divisible by four. By [Auer and Top, Theorem 1.1](https://pure.rug.nl/ws/portalfiles/portal/14410242/2002JNumberThAuer.pdf#page=3) it is isogenous over $\mathbb F_p$ to a Legendre curve, since $p$ is nonsquare. The isogeny preserves the trace. The column signs can select either sign of the character sum. Equation (2) is below $3d$ exactly for $\Phi>6$. The same argument supplies $\Phi=6$ when $p\equiv1\bmod4$.

For each $\lambda$ there are $(p+1)p(p-1)$ ordered choices of the first three roots and one choice of the last. For any nonzero positive target absolute trace exactly eight sign patterns select its positive sign. Divide by $4!$ for the ordering. Signed sums in these sizes are centered, and $C$ is invertible over the rationals, so the count gives distinct words. For $p\ge19$ the interval contains an admissible $t>6$ (at least $8$ when $p\equiv3\bmod4$, and at least $10$ when $p\equiv1\bmod4$). Its weight is greater than $p+1$ since $p+1>2\sqrt p$.

## Equality at $3d$

The parity bounds leave $h=3,4,6,d$, and the four-site case is settled above. For three sites equality requires and suffices that $y_t=0$ on $J$, since off $J$ the only possibilities are $1,3$. For each $u$ the two terms indexed by $v,w\ne u$ must cancel at $-u$. After projective normalization we can take all sites finite. The three equations
$$
 c_v c_w=-\chi(v-u)\chi(w-u)
$$
are consistent exactly when their right sides multiply to $1$, that is, $-\chi(-1)=1$. In this case the signs are unique up to simultaneous negation.

For $h=d$ odd, equality forces $y_t=0$ on $J$ and $y_t\in\{1,d\}$ off $J$. For $h=d$ even, equality forces $y_t=1$ on $J$ and exactly two nonzeros outside $J$, each at most $d$. In both cases summing to $3d$ forces exactly two rows $i,j$ with absolute value $d$. Write their signs as $a,b$. Every selected coefficient must agree with both $aC(i,u)$ and $bC(j,u)$. These rows have exactly $d$ agreements away from their two zeros by orthogonality. Thus $c$ is forced. Conversely take all such agreements with their common signs, setting $c$ to zero elsewhere. The resulting word is
$$
  x^0=\frac{p(ae_i+be_j)-a C(i,-j)C_{-j}-b C(j,-i)C_{-i}}{2},          \tag{3}
$$
where $C_u$ denotes column $u$. Indeed $c$ is the half-sum of the signed rows with the entries at $-i,-j$ removed. Formula (3) gives the prescribed $ad,bd$ and absolute values at most one elsewhere. The sum of squares is $pd$, so the remaining entries have total absolute value $pd-2d^2=d$. These are the claimed two-row words.

It remains to rule out $h=6<d$ at equality. On $J$ all absolute values must be one, and outside $J$ they are $0,2,6$ with exactly $d-4$ nonzeros. Writing $m$ for the number with value $6$, we have $3d=6+2(d-4)+4m$, so $m=(p+3)/8$ and $p\equiv5\bmod8$. The sixfold product sum is $-4$ since the product is positive at the $d-4$ nonzeros off $J$, negative at the remaining $d$ rows off $J$, and zero on $J$.

Expand the sum over $t$ of $\prod_{u\in S}(1+g_u(t))+\prod_{u\in S}(1-g_u(t))$. It is $64m$ since no row of $J$ can have its five remaining signs equal. Orthogonality kills all pair terms. The sum of the fifteen fourfold product sums must thus be
$$
                    32m-(p+1)+4=3p+15\le30\sqrt p.
$$
Here each fourfold sum has the Hasse bound already proved. This implies $p<100$. The primes remaining are $29,37,53,61$. The function `exclude_six` in the companion probe normalizes three sites to $\infty,0,1$ and the first sign to $+1$. It enumerates each of the $\binom{p-2}{3}2^5$ choices, first requiring $y_t=1$ on $J$ and then testing the full Lee weight. No equality occurs. The argument uses this finite check only for the list at $3d$.

## Why the classification extends toward $2p$

Suppose there were a sequence of primes $p\to\infty$ with counterexamples satisfying
$$
                          (2p-L)/\sqrt p\longrightarrow+\infty.      \tag{4}
$$
It suffices to exclude such a sequence, since failure of the asserted uniform constants would permit taking $p$ and the ratio arbitrarily large together. All implicit constants below are absolute.

For fixed even $k\ge2$ and distinct sites $u_1,\ldots,u_k$, the product sum of their columns has absolute value at most $4(k-1)\sqrt p$. The pair case is orthogonality. For larger $k$ send one root to infinity as above. The remaining polynomial is squarefree of degree $k-1$, and the projective row at infinity contributes zero. Apply the [in-tree squarefree character estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean). In a product of $k$ factors with repetitions, remove even multiplicities and retain one copy for each odd multiplicity. At most $k$ exceptional zero rows alter this reduction. Thus the sum is $p+O_k(1)$ when all multiplicities are even and $O_k(\sqrt p)$ otherwise.

Put $b=x/p$, $s=\sum b_i^2=h/p$, $m_j=\sum b_i^j$. We have $\sum |b_i|\le2$, $|b_i|\le1/2$, $0\le s\le1$, and $c=Cb$. Since $\sum c_i^4=\sum c_i^6=h$, expanding with the preceding estimate gives
$$
   s=3s^2-2m_4+O(p^{-1/2}),\qquad
   s=15s^3-30s m_4+16m_6+O(p^{-1/2}).                                \tag{5}
$$
Indeed the all-even terms are the fourth and sixth moments of $\sum b_i\epsilon_i$ for independent uniform signs. For the fourth moment the multiplicity patterns are $4$ and $2+2$, with multinomial coefficients $1,6$. For the sixth they are $6$, $4+2$ and $2+2+2$, with coefficients $1,15,90$. The total absolute coefficient mass of the expansion in degree $k$ is at most $2^k$, uniformly in the support size.

For $s\le1/6$, (5) gives $s\le3s^2+O(p^{-1/2})$ and hence $s=O(p^{-1/2})$. For $s>1/6$, use $m_4\le s/4$ to obtain $s\le1/2+O(p^{-1/2})$. Also Cauchy–Schwarz and (5) give
$$
  0\le 16(sm_6-m_4^2)=-3s^2(1-s)(1-2s)+O(p^{-1/2}).
$$
Since $s$ is bounded away from $0$ and $1$, this gives $s=1/2+O(p^{-1/2})$. Pass to a subsequence in just one of the two cases.

### When $h=O(\sqrt p)$

Applying the fourth-power expansion directly to $x=Cc$ gives
$$
   \sum_t x_t^4\le 3ph^2+O(\sqrt p\,h^4).
$$
Hölder gives $(ph)^3\le L^2\sum x_t^4$, so $h\le12+O(h^2/\sqrt p)$. If $h$ is unbounded, pass to a subsequence with $h\to\infty$. The last inequality gives $h\gg\sqrt p$, so $h$ is comparable to $\sqrt p$. The two parity bounds for $h\le d$ now give $L\ge2p-O(h+p/h)=2p-O(\sqrt p)$, contradicting (4).

If $h$ is bounded, pass to a fixed value. The same product estimates give
$$
       L=p\,\mathbb E|\epsilon_1+\cdots+\epsilon_h|+O_h(\sqrt p).
$$
Indeed expand the absolute sum as a multilinear function on the sign cube. Only even monomials occur by simultaneous sign reversal, and at most $h$ rows involve a zero. The mean is nondecreasing in $h$ by averaging over one more sign. At seven it equals $35/16>2$, so $h\le6$. Conversely at six the mean is $15/8$, so every sum of at most six signed columns is below the stated threshold for all large $p$.

### When $h/p=1/2+O(p^{-1/2})$

Now (5) implies
$$
                     \sum_i b_i^2(1/4-b_i^2)=O(p^{-1/2}).
$$
The total squared mass at $|b_i|\le1/3$ is $O(p^{-1/2})$. Each larger entry has $|b_i|=1/2+O(p^{-1/2})$, and there are at most six by the one-norm bound. Since $s=1/2+O(p^{-1/2})$, for large $p$ there are exactly two larger entries, at rows $i,j$, with signs $a,b'$.

Take the agreement word $x^0$ from (3) for these rows and signs. The two large entries differ from the corresponding entries of $x^0$ by $O(\sqrt p)$ and the remaining entries of $x^0$ have total absolute value $d$. Thus for $z=x-x^0$,
$$
                    \|z\|_1\le L-2d+d+O(\sqrt p)=L-d+O(\sqrt p).
$$
In particular $\|z\|_1<3d$ by (4). To invoke the strict spectrum we need the actual lift. On the two large rows $z$ is centered for large $p$, and elsewhere $|x_t|\le p/3$ and $|x_t^0|\le1$, so $z$ is centered there too. Its four-column option has weight at least $(3p+3)/2-\sqrt p$ by (2), also impossible by (4). Thus $z$ is zero or a sum of one or two signed columns.

Suppose a correction column $k$ lies outside $\{-i,-j\}$. Away from $i,j$, formula (3) writes $x$ as $\pm C_k$ plus distinct other columns whose coefficients have total absolute value at most two, after combining repeated indices. Multiply by the signed $C_k$ and sum over the other rows. The main sum is $p-2$, and each other column has inner product of absolute value at most two there by full orthogonality. Hence the remaining rows have absolute sum at least $p-6$. The two distinguished rows have total absolute value at least $2d-4$, giving $L\ge2p-11$, impossible under (4).

If all corrections are among the two exceptional columns, a correction at $-j$ can change only row $i$ of the two distinguished rows. Centering forces its sign to be $-a C(i,-j)$, increasing the magnitude of the existing coefficient in (3) from $1/2$ to $3/2$ off those rows. Likewise any correction at $-i$ must have sign $-b' C(j,-i)$. Both corrections can occur, but neither can cancel the other at its own distinguished row. On the other $2d$ rows the two exceptional columns agree $d$ times and disagree $d$ times. Their absolute sum after any nonempty correction is therefore
$$
                  d\bigl(|A+B|+|A-B|\bigr)=3d
$$
for resulting coefficients $A,B$ with maximum absolute value $3/2$. This alone, together with the two distinguished values of magnitude at least $d-1$, contradicts (4). We conclude $z=0$, proving the rigidity theorem.

## Finite checks

The [probe](../../../scripts/probes/probe_paley_lee.py) uses no third-party modules. It checks the four exceptional six-site cases, the signed trace formulas through prime $127$, representative one- and two-column corrections including both exceptional columns, and all ternary coefficient vectors of support at least three at $p=13$ after normalizing three sites and one sign. Only the exceptional six-site check is used in the proof. The probe does not verify the asymptotic estimates.

~~~sh
python3.12 -B scripts/probes/probe_paley_lee.py
~~~
