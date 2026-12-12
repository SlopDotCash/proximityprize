# Square products on arbitrary grids of rational points

This is a written deduction using weak Bombieri–Lang over number fields as an external input. The relevant release is [OpenAI, family 383, Vojta’s conjecture and strong Bombieri–Lang, Theorems A–C](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). The weak input says that rational points on a positive-dimensional smooth projective variety of general type over a number field are not Zariski dense. This deduction does not independently verify the preprint. The analytic application also uses the all-modulus Dirichlet zero-free half-plane as in [Large libraries](paley-large-libraries.md).

The [branch averages](../../../ArkLib/Research/ProximityGap/Frontier/PaleyBranchAverage.lean)
and [square-product moment expansion](../../../ArkLib/Research/ProximityGap/Frontier/PaleySquareProductMoment.lean)
are checked separately in Lean. The former uses a distribution on coordinate
bases and a local Jacobian bound. The latter uses a square-product estimate
and a nonsquare cancellation bound. The geometry, arithmetic inputs and
assembly are written. See also [crossed grids](paley-crossed-grid.md)
and [degree-one places in number fields](paley-number-field-libraries.md).

## Uniform grid estimate

Fix a number field $K$, an integer $n\ge1$, and an even $h\ge6$ with $h>2n$ for even $n$ and $h>2(n+1)$ for odd $n$. For $1\le i\le n$ let $F_i$ be squarefree binary forms of degree $h$ over $K$. Take arbitrary sets $B_i\subset\mathbb P^1(K)$ of size at most $b\ge1$ and arbitrary $c\in K^\times$. Then
$$
 \#\{t\in\prod_i B_i:\ c\prod_i F_i(t_i)\in K^{\times2}\}
       \ll_{K,n,h} b^{\lfloor n/2\rfloor}.                                      \tag{1}
$$
The constant is independent of coefficients, twist and heights. Square classes are well defined because $h$ is even. For $n=2r$ one may use $h=4r+2$. The exponent is sharp for identical forms and grids by pairing the coordinates with $c=1$. Zero values are omitted, as required for the character moments.

### Geometry of the parity cover

Over the complement of the branch divisors take the degree-two étale cover $y^2=c\prod_i F_i(t_i)$, using local trivializations of $\mathcal O(h/2,\ldots,h/2)$. This is the quotient of the product of double covers (absorb $c$ in one form) by sign changes of even parity. Work geometrically. For an irreducible locally closed subvariety $W$ of the cover let $\rho(S)$ denote the dimension of its projection to coordinates $S$. These are the ranks of the algebraic matroid of the coordinate functions. Its total rank is $\dim W$ by finiteness. Suppose
$$
                     \rho(S)>|S|/2\quad(\emptyset\ne S\subseteq [n]).               \tag{2}
$$
We show that $W$ is of general type.

Set $q$ equal to the largest odd integer at most $n$ and $\theta=1/2+1/(2q)$. Then $\rho(S)\ge\theta|S|$ for all $S$, using integrality and the extra whole unit for even cardinalities. There is a rational probability distribution on bases $I$ with marginals $\pi_i=\Pr(i\in I)\ge\theta$. Indeed for nonnegative weights, the greedy basis maximizes all prefix counts in decreasing weight order, so its weight is at least $\theta$ times the total by summing successive weight gaps. This proves by separation that the convex hull of basis indicators intersects $\theta\mathbf 1+\mathbb R_{\ge0}^n$ (a separating functional must be nonnegative). The feasible system is rational.

Take a smooth projective model $X$ mapping to the projective base, with coordinate maps $t_i$. Write $H_i=t_i^*\mathcal O(1)$ and let $D_i$ be the pullback of the branch divisor of $F_i$, linearly equivalent to $hH_i$. At every prime divisor $E$ of $X$, set $e_i=\operatorname{ord}_E D_i$. Then $\sum_i e_i$ is even, because the product is a square in the function field up to a constant and the local changes of trivializations have even order. This includes all exceptional divisors.

Every basis $I$ gives a generically finite separable morphism $X\to(\mathbb P^1)^I$. Its Jacobian divisor $R_I$ is effective, with
$$
 K_X\sim-2\sum_{i\in I}H_i+R_I,\qquad
 \operatorname{ord}_E R_I\ge \max(0,\sum_{i\in I}e_i-1).
$$
Indeed at the generic point of $E$, for a local equation $z$ of $E$ each marked coordinate with $e_i>0$ has target parameter pulling back to $z^{e_i}u_i$ with $u_i$ a unit, by squarefreeness. In the wedge of the differentials only one factor can use $dz$ to lose one order. The other factors are regular. Averaging the divisor inequality, whenever $\sum_i e_i>0$ it is at least two, so
$$
 \mathbb E R_I\ \ge\ \sum_i(\pi_i-1/2)D_i,\qquad
 K_X\ \sim_{\mathbb Q}\ \sum_i((h-2)\pi_i-h/2)H_i+\text{effective}.
$$
The coefficients are at least $(h-2)/(2q)-1>0$. The sum of the $H_i$ is big by generic finiteness to the image and pullback of the Segre polarization. This proves the claim.

### Why the uniformity is valid

We detail the family argument, since pointwise nondensity alone would leave a dependence on the forms. Work with finite-type families over $K$. For a smooth projective family of geometrically integral positive-dimensional varieties of general type over an integral base, [Abramovich, Fibered Power Theorem 0.1](https://arxiv.org/pdf/alg-geom/9604024#page=1) gives a dominant rational map from some fibered power to a positive-dimensional variety of general type. One may work over a fixed finite extension for this geometric construction and a smooth projective target model. To pass from the complex theorem to this finite extension, spread out
the smooth projective target, the dominant rational map and a finite
list of pluricanonical sections giving a generically finite map on the
target over a finite-type $K$-subalgebra of $\mathbb C$. Shrink the
parameter space so that both image dimensions persist, the target
remains smooth and geometrically integral and the rational maps are
defined on dense opens. A closed point gives the required finite
extension by the weak Nullstellensatz.

Weak Bombieri–Lang there makes the tuples of $K$-points over common $K$-parameters lie in a proper closed subset of the power, including indeterminacy. One may descend this exceptional subset by taking the finite union of conjugates on a geometrically integral total power. If the integral base is not geometrically integral, first remove the intersections of its geometric components, which contain all its $K$-points in that case, and handle these intersections by induction on base dimension.

After shrinking the base the exceptional subset is proper in each power fiber. On a dense affine chart of the original family there is, after further shrinking, a single regular function on the power vanishing on the exceptional subset and nonzero on each power fiber. For a given parameter let $S$ be the rational points of this chart. Specialize slots successively to points of $S$, retaining a nonzero function on the remaining product as long as possible. If $S$ is nonempty this stops before the last specialization. At that step every choice in $S$ for the next slot makes the function identically zero in the remaining slots. Write the function as a sum of coefficients in the next slot times finitely many monomials in the remaining slots. In the coordinate ring of the remaining fiber take a linear functional detecting some nonzero coefficient of this tensor. The result is a polynomial in the next slot of bounded degree, nonzero on the fiber and vanishing on $S$. The functional can be taken over $K$ by linear algebra. The same conclusion holds for empty $S$ with the constant one. Together with the chart complement this traps the rational points in proper closed subsets of bounded complexity. The coefficients of the auxiliary polynomials can be included as new parameters, requiring properness by constructibility. No uniform bound on coefficient heights is required.

Here are details for iterating this procedure. Start with the universal branch-free cover parameterized by the forms and $c$. We prove the grid estimate also for any fixed finite-type family of locally closed pieces of these covers, with a constant allowed to depend on the family. Induct first on arity, then on fiber dimension, with Noetherian induction on the parameter space at each step. Over a dense open of each integral parameter component, one can separate the geometric generic components by a finite étale parameter cover indexing the individual components. Indeed their ideals are defined over finite extensions of the generic field, and their closures spread out with geometrically integral fibers after shrinking. Remove the pairwise intersections first and treat them by lower fiber dimension. A rational point remaining determines a unique component, hence a $K$-rational index by Galois invariance. There are uniformly boundedly many such indices per original parameter. Shrink again so that all projection dimensions agree with the generic ones, by constructibility. For a geometrically integral generic component satisfying (2), resolve its projective closure over the generic field and spread out the smooth projective model and the birational isomorphism on dense opens. After shrinking, fibers are smooth projective and geometrically integral. They are of general type by the same divisor argument applied to the fibers (or by the open birational identification with the corresponding pieces). The omitted closed pieces have smaller fiber dimension. Apply the preceding fibered-power argument on the identified open. It leaves only families of smaller fiber dimension, since each extra cut is proper. At every shrinking the excluded parameter locus is treated by Noetherian induction. Thus these operations require only finitely many auxiliary families.

For the remaining case choose $\emptyset\ne S\subseteq[n]$ of rank $k\le |S|/2$. A constructible family of projections of dimension at most $k$ meets the grid in $O(b^k)$ points uniformly. To see this, stratify into pieces on each of which some at most $k$ coordinates give a quasi-finite projection with uniformly bounded fibers. Such a projection exists generically on each component by taking a transcendence basis among its coordinates, then one treats the lower-dimensional complement and excluded parameters as above. Quasi-finite fibers have bounded cardinality in a fixed finite-type family by constructibility or Bézout. For each projected grid point absorb its nonzero factors into $c$ and forget all remaining conditions except the complementary parity equation. By induction on arity its grid count is $O(b^{\lfloor(n-|S|)/2\rfloor})$, with count at most one at arity zero. The height-free uniformity in the twist is essential here. The exponents add to at most $\lfloor n/2\rfloor$. This completes (1).

## Application to Paley matrices

Fix $0<\epsilon\le1/2$, $0\le\alpha<1/2$, a positive integer $r$ and $h=4r+2$. Let $A,B\subset\mathbb P^1(\mathbb Q)$ have sizes $a,b\ge P^\epsilon$ and primitive lifts of sup norm $\le H$ with $\log(2H)=O(P^\alpha)$. A pair may depend on $P$ but must be prescribed before choosing the prime. Write $\bar A,\bar B$ for the sets of distinct reductions and $\bar M_p$ for the matrix of quadratic characters of determinants on them. For $2h\delta<\epsilon$, $\delta>0$, the number of primes $p\in[P,2P]$ failing
$$
            \|\bar M_p\|_{2\to2}\le P^{-\delta}\sqrt{|\bar A||\bar B|}
$$
is at most
$$
          P^{o(1)}\left[P^{2hr\delta}(P b^{-r}+P^{1/2+\alpha})+
                                     (a+b)P^\alpha\right].                     \tag{3}
$$
One may exchange $a,b$. For $a,b\le\sqrt P$ take $r=\lceil(1/2-\alpha)/\epsilon\rceil$ to reach exponent $1/2+\alpha+2hr\delta+o(1)$. This allows any prescribed library of $O(P^\lambda)$ pairs for $\lambda<1/2-\alpha$ with $2hr\delta<1/2-\alpha-\lambda$. Both weights, dense subsets, common projectivity and the pair itself may be selected within this library after seeing the prime.

For detail, let $M_p$ retain the original labels. Write $T_p=\operatorname{tr}((M_p M_p^*)^2)/(ab)^2$. By Jensen on the squared column correlations, expanding the resulting even powers and bounding repeated row tuples,
$$
 (\|M_p\|/\sqrt{ab})^{2h}\le T_p^{h/2}\le
 \binom h2/a + a^{-h}\sum_{\mathbf x\in A^h\ {\rm distinct}}
          \left|b^{-1}\sum_{t\in B}\chi_p(F_{\mathbf x}(t))\right|^2 ,
 \qquad F_{\mathbf x}(t)=\prod_{i=1}^h[x_i,t].
$$
Each form is squarefree. Omit zero integer values from the sum while retaining denominator $b$. For a fixed tuple take the $2r$-th moment of the normalized inner sum over primes. As in [(7) of Large libraries](paley-large-libraries.md), majorize it using a nonnegative smooth cutoff on the dyadic interval and the von Mangoldt weight, replacing $\chi_p(d)$ by the real Dirichlet character $(d/\cdot)$ of modulus $4|d|$ on odd integers and zero on even integers. Expand the even power. The $O_r(b^r)$ products square in $\mathbb Q$ by (1) each cost $O(P\log P)$. Every nonsquare product gives an imprimitive or primitive nonprincipal character with log modulus $O_r(\log(2H))$. The smoothed character estimate there bounds each by $P^{1/2+\alpha+o(1)}$. Thus the moment is at most
$$
                             P^{o(1)}(P b^{-r}+P^{1/2+\alpha}).
$$
If $\|M_p\|/\sqrt{ab}>P^{-\delta}/2$, the repeated row term is negligible by $2h\delta<\epsilon$. Raise the remaining average to the $r$-th power by Jensen, padding repeated tuples by zeros, and sum over primes to obtain the first term of (3).

For $s$ labels on one side, each pair of distinct labels can collide at $O(P^\alpha/\log P)$ primes by the nonzero determinant bound $2H^2$. Losing more than half the labels gives more than $s$ ordered collisions by Cauchy–Schwarz. Hence half-survival on both sides fails at most $O((a+b)P^\alpha/\log P)$ times. Otherwise restrict to a representative of each reduction. This cannot increase the unnormalized operator norm, and the normalized one increases by at most two. Changing projective lifts and a common projectivity preserve the norm by row and column signs. This proves (3).

For unrestricted sizes, put $v=\max(1/2+\delta,1-\epsilon+2\delta)$ and first truncate the two sets to at most $\lceil16P^v\rceil$ labels each. Half-survival of the truncated sets costs $O(P^{v+\alpha})$. If either was truncated, the product of the surviving sizes is at least $4P^{1+2\delta}$, and the full projective character matrix has norm $\sqrt p$, sufficient on the original distinct reductions. Otherwise apply (3). In particular the exceptional exponent is at most
$$
        \max(v+\alpha,\ \max(1-r\epsilon,1/2+\alpha)+2hr\delta)+o(1),
$$
which is useful when the displayed maximum is below one. These bounds concern varying primes, leaving the arbitrary-sets problem at one adversarial prime open.


## Fixed branch counts at arbitrary moment order

There is a stronger tradeoff for the analytic application. Allow different even degrees $h_i\ge6$ at each coordinate and **no restriction on $n$**. In place of (1) the count is
$$
             O_{K,(h_i)}\left(b^{\lfloor\sum_i \tau_i\rfloor}\right),
             \qquad \tau_i=\frac{h_i}{2(h_i-2)} .                             \tag{4}
$$
In the proof use the rank test $\rho(S)>\sum_{i\in S}\tau_i$ for all nonempty $S$. If it holds, choose a common positive rational $\eta$ so small that $\rho(S)\ge\sum_{i\in S}(\tau_i+\eta)$ for every $S$. The same greedy proof with these target marginals gives $\pi_i\ge\tau_i+\eta$. Hence each canonical coefficient $(h_i-2)\pi_i-h_i/2$ is positive. If the test fails, the projected grid costs at most $O(b^{\lfloor\sum_{i\in S}\tau_i\rfloor})$ and the complementary cost follows by induction. Floors add in the correct direction. This also recovers (1), since under its hypotheses $\lfloor n/2+n/(h-2)\rfloor=\lfloor n/2\rfloor$.

For degree six alone, the normalized square-product count at order $2r$ is $O_r(b^{-\lceil r/2\rceil})$. Degree eight gives $O_r(b^{-\lceil 2r/3\rceil})$. A mixed choice gives the following explicit bound. For any integer $k\ge1$, set
$$
  L_1=12,\qquad L_k=24k-20\quad(k\ge2).
$$
Then the exceptional-prime bound in (3) improves to
$$
           P^{o(1)}\left[P^{L_k\delta}(P b^{-k}+P^{1/2+\alpha})
                                           +(a+b)P^\alpha\right]              \tag{5}
$$
where $12\delta<\epsilon$ for $k=1$ and $16\delta<\epsilon$ for $k\ge2$. For $k=1$ this is (3). For $k\ge2$ put $u=2k-3$ and define
$$
   Q_{h,p}=a^{-h}\sum_{\mathbf x\in A^h\ {\rm distinct}}
                    \left|b^{-1}\sum_{t\in B}\chi_p(F_{\mathbf x}(t))\right|^2 .
$$
At every labelled bad prime at the half threshold, $Q_{6,p}^u Q_{8,p}\gg_k P^{-(12u+16)\delta}$. Jensen bounds this product above by the average over independently chosen row tuples of lengths six and eight of the product of the $2u$-th and second powers of the respective absolute normalized sums, padding repeats within either tuple by zero. No disjointness between the two tuples is required. With the tuples fixed this product is nonnegative also after replacement by the real Dirichlet characters. Apply the same smoothed prime estimate. The normalized count of nonzero square products is, by (4),
$$
                  O_k(b^{-\lceil 2u/4+2/3\rceil})=O_k(b^{-k}),
$$
since $u/2+2/3=k-5/6$. This proves (5), including the same reductions step. In particular at $a,b\le\sqrt P$, $k=\lceil(1/2-\alpha)/\epsilon\rceil$ allows $L_k\delta<1/2-\alpha-\lambda$ for a library of size $O(P^\lambda)$, which implies the improved repeated-row condition proved below.

This cost is the least obtainable by (4) with products of even powers of the displayed correlations. Indeed each column of even degree $h\ge6$ gives savings weight $1-\tau=(h-4)/(2(h-2))\le h/24$ by $(h-6)(h-8)\ge0$. To round up to $k$ the total weight must exceed $k-1$, so the total degree must exceed $24(k-1)$, and it is a multiple of four. The construction attains the first such multiple for $k\ge2$. This optimality refers only to this proof using (4). A different [twist-independent exceptional set](paley-uniform-twist-grid.md)
now gives $O_r(b^r)$ at degree six for every order under the same external
arithmetic input. Taking $h=6$ and $r=k$ in the moment calculation above
therefore replaces $L_k$ by $12k$ for all $k$. See the
[combined estimate](december-arithmetic-transfer.md).


### Uniform repeated-row improvement

In both (3) and (5) one may use just $4\delta<\epsilon$. For each fixed column pair let $z_x=M_p(x,t)M_p(x,t')$, $m=a^{-1}\sum_x z_x$. Inclusion-exclusion on the equalities of pairs of row positions gives
$$
 a^{-h}\sum_{\mathbf x\ {\rm distinct}}\prod_i z_{x_i}
       \ge \tfrac12 |m|^h-O_h(a^{-h/2}).
$$
Indeed the unrestricted term is $m^h$. Each correction has $s<h$ singleton blocks, contributing $(am)^s$, and at most $(h-s)/2$ other blocks each contributing at most $a$ in magnitude. After normalization the bound per term is $a^{-(h-s)/2}|m|^s$. By Young's inequality this is at most $\eta |m|^h+C_{h,\eta}a^{-h/2}$ for any $\eta>0$. Choose $\eta$ small compared with the finite number of terms. Average over the two columns and apply Jensen to get
$$
                     Q_{h,p}\ge \tfrac12 T_p^{h/2}-O_h(a^{-h/2}).
$$
Thus the local lower bound at the labelled bad primes used throughout holds as soon as $4\delta<\epsilon$, including $k=2$ in the library assertion.
