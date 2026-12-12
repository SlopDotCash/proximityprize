# Joint positivity for selected sites and constant Paley columns

The [one-column construction](paley-signed-sampling.md) is detected by squaring a sum over all columns. Can one force a saving by testing arbitrary global squares involving both selected sites and exceptional columns? There is a distinction between the degrees of those squares. We give a signed law that passes a prescribed range of degrees, with arbitrary mixed coefficients. Its first failure on powers of the exceptional count occurs immediately above that range.

## Statement

Work over odd primes. For a subset $A$ put
$$
 X_x=\mathbf1_{x\in A},\quad c_y(x)=\chi(x-y),\quad
 Y_y=\mathbf1_{\{c_y(x)=1\text{ for every }x\in A\}},\quad N=\sum_y Y_y.
$$
In particular the $Y$ variables are determined by the $X$ variables. A genuine $A$ of size $m$ with $N\ge m$ would supply an all-positive $m$-by-$m$ rectangle.

Fix a positive integer $d$ and constants
$$
 0<\beta<1/(8d),\qquad 0<\kappa<1/2-(2d+1)\beta.
$$
Put $m=\lfloor p^\beta\rfloor$, $w=4m$, $\theta=w/p$, $h=2d$. For all sufficiently large $p$ there is a normalized signed law $\mu$ on actual $m$-subsets such that

* Every observation of the membership and joint ternary histogram on up to $\lfloor\kappa\log_2p\rfloor$ named columns has nonnegative mass.
* For every real polynomial $F(X,Y)$ of degree at most $d$ in the $X$ variables and separately at most $d$ in the $Y$ variables,
  $$
                              \mathbb E_\mu F^2\ge0.                   \tag{1}
  $$
  Arbitrary coefficients on all the labels are allowed, including products of site and column variables.
* $\mathbb E_\mu N=w+o(1)$. In particular every $S_r$ in the [sampling note](paley-signed-sampling.md) has expectation at least $w-o(1)$, by positivity on each single-column histogram. But
  $$
               \operatorname{Var}_\mu(N^{d+1})=-(1+o(1))w^{2d+2}.      \tag{2}
  $$

These assertions concern a restricted set of tests. They leave open the conjecture for genuine subsets, and say nothing about positivity on unrestricted polynomials. The range of $\beta$ depends on $d$. In particular the assertion about the $Y$ variables does not test general high powers of a row sum as polynomials in the $X$ variables.

## Prescribe the first factorial moments

For $0\le l\le h$ choose a uniform $l$-subset $J$ of columns. Then choose $A$ uniformly among the $m$-subsets of
$$
             C_J=\{x:c_y(x)=1\text{ for all }y\in J\}.
$$
Call this experiment $Q_l$. For $l=0$ it is uniform on all $m$-subsets. The [split character estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) gives $|C_J|=p2^{-l}+O_d(\sqrt p)$ by expanding the indicators off $J$. The same estimate holds for any prescribed signs and with sites and columns interchanged.

Define the weights by
$$
 \sum_{l=0}^h\lambda_l z^l
       =\sum_{a=0}^h\binom pa\theta^a(z-1)^a,\qquad
 \mu=\sum_l\lambda_l Q_l .
$$
They sum to one, $\sum_l|\lambda_l|=O_d(w^h)$ and
$\sum_l\lambda_l(l)_a=(p)_a\theta^a$ for $a\le h$, by taking derivatives at one. Falling factorials are denoted by $(v)_a$.

Every $y\in J$ has $Y_y=1$. The chance of any extra constant positive column under any $Q_l$ is at most
$$
             p(1/2+O_d(p^{-1/2}))^m,
$$
by sampling without replacement from $C_J$. This absorbs every fixed power of $p$, even after taking absolute weights. Thus for any fixed $a$, $\mathbb E_\mu(N)_a$ equals $(p)_a\theta^a$ for $a\le h$ and zero for $a>h$, up to errors smaller than every inverse power. Expanding ordinary powers in falling factorials gives $\mathbb E_\mu N^{d+1}\sim w^{d+1}$ and $\mathbb E_\mu N^{2d+2}=O_d(w^{2d})$. This proves (2).

## Positivity on local observations

Fix $t\le\kappa\log_2 p$ labels $T$. In each experiment separate according to the exact subset $D=J\cap T$, say $|D|=a$. For any given observation compare the conditional probability given $D$ and $l$ with the probability when planting just $D$. For $l\ge a$ the ratio is
$$
   1+O_d\left(m(t+1)2^t/\sqrt p+m^2 2^t/p\right).                    \tag{3}
$$
If planting just $D$ forbids the observation, it remains forbidden. To prove (3), the observation fixes $R=A\cap T$ and the cell counts on the remaining $m-|R|$ positions. For any choice of the $l-a$ additional columns outside $T$, each compatible cell size is multiplied by
$2^{-(l-a)}(1+O_d((t+1)2^t/\sqrt p))$ by the split estimate. The total population changes by $2^{-(l-a)}(1+O_d(p^{-1/2}))$. Taking ratios of the binomial counts as in [the one-column proof](paley-signed-sampling.md#full-histograms-on-named-columns) leaves the factor $2^{(l-a)|R|}$ and the error in (3). Compatibility of $R$ with the additional columns has probability $2^{-(l-a)|R|}(1+O_d((t+1)2^t/\sqrt p))$ by the same estimate in the column variable. This cancels the factor, proving (3).

By inclusion-exclusion the exact signed weight of this choice of $D$ is
$$
         \theta^a\sum_{b=0}^{h-a}(-1)^b\binom{t-a}b\theta^b
                =(1+o(1))\theta^a.
$$
The absolute weights total $O_d(w^h p^{-a})$, since containing $D$ costs $O_d(p^{-a})$ under each experiment. Multiplying the error in (3) by $w^{h-a}$ still gives $o(1)$ by the exponent assumptions. Hence each group of terms gives nonnegative mass.

## The moment matrix

Write $X_S=\prod_{x\in S}X_x$, $Y_T=\prod_{y\in T}Y_y$ and $u_s=(m)_s/(p)_s$. A pair $(S,T)$ is feasible if every entry on $S\times T$ equals one. Otherwise $X_SY_T$ vanishes identically. On feasible pairs of sizes $s,t\le h$ we have uniformly
$$
  \mathbb E_\mu X_SY_T
      =u_s 2^{st}\theta^t\big(1+O_d(w^{h-t}/\sqrt p)\big).              \tag{4}
$$
Indeed replace $Y_T$ by $\mathbf1_{T\subseteq J}$ with negligible error. Conditional on $T\subseteq J$, the additional $l-t$ columns respect $S$ with probability
$2^{-s(l-t)}(1+O_d(p^{-1/2}))$. Then the probability of selecting $S$ is $(m)_s/(|C_J|)_s=u_s2^{sl}(1+O_d(p^{-1/2}))$. Sum the weights using the factorial moment identity for $t$ and the absolute bound as above.

We may take all monomials to be multilinear with $|S|=d$ and $|T|\le d$. For $|S|<d$ use the pointwise identity
$$
    \sum_{S'\supseteq S,\ |S'|=d} X_{S'}=\binom{m-|S|}{d-|S|}X_S.
$$
Keep only feasible indices. Normalize their monomials as
$$
       V_{S,T}=\frac{X_SY_T}{\sqrt{u_d}\,2^{d|T|}\theta^{|T|/2}} .
$$
For two indices write $I=S\cap S'$, $J_0=T\cap T'$, $i=|I|$, $j=|J_0|$, $t=|T|$, $t'=|T'|$. Define
$$
 H_{S,T;S',T'}=\frac{u_{2d-i}}{u_d}2^{-ij}\theta^{(t+t')/2-j}.
$$
With $G(x,y)=2\mathbf1_{c_y(x)=1}$, equation (4) gives
$$
 \begin{aligned}
 \mathbb E_\mu V_{S,T}V_{S',T'}&=H_{S,T;S',T'}\,P_{S,T;S',T'}+E_{S,T;S',T'},\\
 P_{S,T;S',T'}&=
  \prod_{x\in S\setminus I,\ y\in T'\setminus J_0}G(x,y)
  \prod_{x\in S'\setminus I,\ y\in T\setminus J_0}G(x,y),\\
 |E_{S,T;S',T'}|&\ll_d H_{S,T;S',T'}\,w^{h-t-t'+j}/\sqrt p.
 \end{aligned}                                                       \tag{5}
$$
The two products account for exactly the entries missing from the two feasible rectangles. The common $i$-by-$j$ rectangle is counted twice in the normalization, explaining $2^{-ij}$.

### A lower bound for the reference matrix

First allow all indices, including the infeasible ones, in $H$. On the integer square $0\le i,j\le d$ expand
$$
      \frac{u_{2d-i}}{u_d}\,(2^{-i}/\theta)^j
          =\sum_{a\le i,b\le j}c_{ab}\binom ia\binom jb .
$$
For each $a,b$, binomial inversion gives
$c_{ab}=(1+o(1))(u_{2d-a}/u_d)(2^{-a}/\theta)^b>0$.
Indeed the terms strictly below $(a,b)$ have ratios $O_d(m/p+\theta)$ to the top term. Each summand gives a positive semidefinite matrix after multiplying by $\theta^{(t+t')/2}$, by counting common subsets of each type.

Retain just $a=d$. This gives separate blocks for each $S$. Within a block the resulting quadratic form at $v$ is bounded below by a fixed positive multiple of
$$
   \sum_{|B|\le d}\left|\sum_{T\supseteq B,\ |T|\le d}
                   \theta^{(|T|-|B|)/2}v_T\right|^2.
$$
The displayed change of variables is invertible by replacing $\sqrt\theta$ with $-\sqrt\theta$, by subset inversion. Its inverse from level $t$ to level $b\le t$ has operator norm $O_d((p\theta)^{(t-b)/2})$, by the geometric mean of the maximum absolute row and column sums. Thus $\lambda_{\min}(H)\gg_d w^{-d}$, also on the feasible principal submatrix.

### Controlling all the off-diagonal interactions

Fix $t,t',i,j$ first, then fix $I,J_0$ of sizes $i,j$. Restrict rows and columns to indices containing these two sets and impose exact intersection by zeroing entries with any further shared site or shared column. For each fixed pair of anchors there are at most $O_d(p^{D_1})$ rows and $O_d(p^{D_2})$ columns, where
$$
                   D_1=d-i+t-j,\qquad D_2=d-i+t'-j .
$$
An operator norm estimate uniform in the anchor labels loses only a constant when summed over them. Indeed each index contains $O_d(1)$ possible anchors. Apply Cauchy–Schwarz to the sum over anchors of the restricted row and column vector norms.

For the error matrix in (5), multiply the entrywise bound by $O_d(p^{(D_1+D_2)/2})$. Since $u_{2d-i}/u_d\ll_d(m/p)^{d-i}$ this yields
$$
   \|E\|\ll_d \max_{i,j,t,t'}m^{d-i}w^{h-(t+t')/2}/\sqrt p
                      \ll_d m^d w^{2d}/\sqrt p .                       \tag{6}
$$
Here and below there are only boundedly many choices of the sizes.

To control the entrywise product $H(P-1)$ expand each $G=1+\chi(x-y)-\mathbf1_{x=y}$. Every remaining term contains a distinguished cross factor $\chi(x-y)$ or $-\mathbf1_{x=y}$, involving a private variable on each side. Order the private labels within each set. Freeze every private variable except this pair. All other factors are bounded and depend on at most one of the two free variables. This includes feasibility, order, and the masks imposing exact intersection, because the free indices have **different types** and each cross factor occurs only once. Thus this restricted matrix has norm $O_d(\sqrt p)$ by the two-point character identity, with the equality matrix costing at most one. Summing over the frozen variables by Cauchy–Schwarz gives $O_d(p^{(D_1+D_2-1)/2})$: there are at most $O_d(p^{D_1-1})$ row groups and $O_d(p^{D_2-1})$ column groups. Multiplying by the coefficient $H$ and summing the anchors yields
$$
       \|H(P-1)\|\ll_d m^d w^d/\sqrt p.                               \tag{7}
$$
Since $w=4m$ and $4d\beta<1/2$, both (6) and (7) are $o(w^{-d})$. This proves (1).

The result is a written argument. It separates the global tests on one column at a time from squares involving arbitrary pairs of small sets of labels. A proof of discrepancy can still use degrees that grow as $\beta$ decreases, or inequalities involving the complete response vector beyond this family.

## Finite check with an exact matrix certificate

The [verifier](../../../scripts/probes/probe_paley_joint_positivity.py) uses $p=31$, $m=4$, $d=1$ and $w=5/2$. This is a finite example of the same recipe, with its own parameters. It enumerates all 31,465 subsets. Each column has 15 positive entries and any two have seven common positive entries. Hence the weight of $A$ is
$$
       \frac{\lambda_0}{\binom{31}4}
       +\frac{\lambda_1 N}{31\binom{15}4}
       +\frac{\lambda_2\binom N2}{\binom{31}2\binom74}.
$$
All 85 possible histograms on two named columns have strictly positive mass. Translations and square dilations take $\{0,1\}$ to every unordered pair, which the verifier checks. There are 496 basis elements after contraction, consisting of $X_x$ and the feasible $X_xY_y$. Their entire Gram matrix is positive definite. However
$$
       \operatorname{Var}_\mu(N^2)=-\frac{32024303445}{107083399696}.
$$

To check definiteness the verifier first clears the positive common denominator and scales by $2^{48}$. At each positive pivot it forms the entrywise floor of the Schur complement of dimension $k$ and subtracts $k$ from the diagonal. The discarded difference is positive semidefinite by diagonal dominance, since the symmetric rounding error has entries in $[0,1)$. Thus each step uses an integer lower bound in matrix order. All 496 pivots are positive, proving the claim by backwards induction.
