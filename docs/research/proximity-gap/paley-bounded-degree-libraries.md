# Uniformity over all number fields of bounded degree

This supplements [the square-product grid argument](paley-grid-moments.md) and [the number-field prime estimate](paley-number-field-libraries.md). It uses the same external weak Bombieri–Lang input from [family 383](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) and, only in the prime estimate, the Dedekind zero statement of [family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md). These are written deductions.

Fix $D\ge1$. In the grid argument replace the constant depending on $K$ by one depending only on $D$ whenever $[K:\mathbb Q]\le D$. In particular, for arbitrary even degrees $h_i\ge6$, squarefree binary forms $F_i$ over such a field, $c\in K^\times$ and $B_i\subset\mathbb P^1(K)$ of size at most $b$,
$$
 \#\{(t_i)\in\prod_i B_i:\ c\prod_i F_i(t_i)\in K^{\times2}\}
 \ll_{D,(h_i)} b^{\left\lfloor\sum_i h_i/(2(h_i-2))\right\rfloor}.
$$
All parameters including the field may vary. There is no discriminant or height condition here. The number-field prime estimate under its original archimedean height condition also becomes uniform for $[K:\mathbb Q]\le D$, without an extra discriminant condition.

## Subvarieties dominating every factor

Over an algebraically closed field of characteristic zero, let $Z$ be an irreducible subvariety of a product of varieties of general type, dominant onto every factor. Then $Z$ is of general type. We use general type in the birational sense, on smooth projective models.

Induct on the number of factors. The image $Z'$ on dropping the last factor is of general type by induction. Write $X$ for the last factor. On smooth projective models use the Stein factorization of the projection to $Z'$ and resolve to obtain $q:Z\to Y$ with connected general fiber, and $f:Z\to X$. Here $Y$ is of general type because it is generically finite and dominant over $Z'$. The joint map to $Y\times X$ is generically finite onto its image. If the general fiber of $q$ is zero dimensional the claim follows immediately. Otherwise let $F$ be a smooth general fiber of dimension $m$ and $l=\dim X$. The restriction $f|_F$ is generically finite onto its image, so $m\le l$.

The cotangent sequence on $F$ has trivial subbundle $V\otimes\mathcal O_F$, where $V$ is the cotangent space of $Y$ at the base point, and quotient $\Omega^1_F$. Its $l$-th exterior power has a canonical quotient of highest possible relative degree. Consider
$$
 (f|_F)^* K_X\ \longrightarrow\
 (\Omega_Z^l)|_F\ \longrightarrow\ (\bigwedge^{l-m}V)\otimes K_F.
$$
This composite is nonzero generically. Indeed the differential of $f$ has rank $l$, and its restriction to the vertical tangent space has rank $m$ at a general point. Take a basis of vertical vectors and complete their images to a basis of the target tangent space using $l-m$ further vectors. Evaluation on these vectors detects the displayed quotient. By Kodaira's lemma write $K_X\sim_{\mathbb Q} A+E$ with $A$ ample and $E$ effective. The general $F$ is not mapped into $E$ since $f$ dominates $X$. The pullback of $A$ to $F$ is big by generic finiteness onto the image. Thus $(f|_F)^*K_X$ is big, and a nonzero component of the composite makes $K_F$ big as well. Now [Viehweg's addition theorem, Satz III](https://doi.org/10.1515/crll.1982.330.132) gives general type for $Z$ from the base and general fiber. One can work over $\mathbb C$ after spreading out to a finitely generated field and embedding it in $\mathbb C$.

## The uniform proper cut

Use the following strengthening of the family step in the grid argument. In a fixed quasi-projective family $X\to B$ over $\mathbb Q$ with positive-dimensional geometrically integral fibers of general type, the $K$-points of each $X_b$ for $b\in B(K)$ lie in a proper closed subset of uniformly bounded complexity defined over $K$, simultaneously for all $[K:\mathbb Q]\le D$. It suffices that the general-type property hold on the strata under consideration. Bounded complexity means containment in one of a fixed finite list of algebraic families of such cuts, with variable coefficients. The fields may have arbitrarily large discriminant. Compare [Abramovich–Voloch, §§1.3 and 3.2](https://nyjm.albany.edu/j/1996/Abramovich-Voloch.pdf), whose Theorem 1.7 concerns fibers all of whose positive-dimensional subvarieties are of general type. We give the argument for proper cuts to allow exceptional subvarieties.

Fix $1\le d\le D$. Over the open parameter space of monic separable polynomials of degree $d$ take the universal finite étale algebra $\mathcal A$. Form the relative Weil restrictions of $X$ and $B$ after base change to $\mathcal A$. This gives one finite-type family over $\mathbb Q$. In affine charts the construction amounts to writing coordinates in the power basis and reducing equations modulo the monic polynomial. After passing to the finite étale cover ordering the roots the family is just the product of the $d$ factors. By the primitive element theorem every degree-$d$ field and $b\in B(K)$ give a rational parameter. The rational points of that fiber are the tuples $(\sigma x)_\sigma$ for $x\in X_b(K)$, indexed geometrically by embeddings $\sigma:K\hookrightarrow\overline{\mathbb Q}$. In particular all the factors are conjugate.

Work over the rational parameter space and repeatedly apply the **fixed-field** proper-cut argument of the grid note, with ground field $\mathbb Q$. At any stage the pieces in the geometric fibers are subvarieties of the product. Stratify so geometric components, their dimensions and the dimensions of their projections to individual factors are controlled. The test of dominance onto every factor is invariant under permutation, so it can be checked after ordering roots and descends. Over a dense open of each parameter stratum the component indices form a finite étale family. Treat intersections of distinct components by lower fiber dimension. A rational point outside these intersections determines a unique geometric component, hence a rational index. This permits applying the rational-cut argument over that parameter space even when the conjugate factors themselves are not individually defined over $\mathbb Q$.

If the component dominates every factor, the preceding lemma makes it of general type. The fixed-field cut, using [Abramovich's fibered power theorem](https://arxiv.org/pdf/alg-geom/9604024#page=1) and weak Bombieri–Lang, puts its rational points into proper closed subsets of bounded complexity. Apply the same procedure to those subsets. The cuts can be chosen with rational coefficients for each rational parameter, so they become auxiliary rational parameters for the next step. As in the grid proof, include chart complements and components removed in passing to smooth models, and handle excluded parameter loci by Noetherian induction. Dimension drops at every proper cut. Throughout, one chooses a bounded number of pieces covering the rational points for the **whole fiber** at the given parameter, rather than choosing a new cut for each point.

At termination every remaining piece has nondense projection to at least one factor, since every factor has positive dimension. For each such piece project to one deficient factor and take the closure. These proper subsets have uniformly bounded complexity by constructibility in the fixed families after ordering the roots, or by elimination in fixed affine charts. Transport the chosen factor back to $X_b$ by an automorphism of $\overline{\mathbb Q}$ extending $\sigma^{-1}$ on $\sigma K$. All the original $x$ whose tuples were on that piece belong to this transported proper subset. The automorphism is chosen once per piece.

For clarity, on a dense affine chart one obtains a polynomial of bounded degree over $\overline{\mathbb Q}$, vanishing on the transported subset and nonzero on the chart of $X_b$. Expand its finitely many coefficients in a $K$-basis of their span. Every resulting $K$-polynomial vanishes on the relevant $K$-points, and at least one is nonzero on $X_b$. Choose such a polynomial for each piece, take the product and add the chart complement. Geometric integrality guarantees properness. The number and degrees of factors were bounded, giving the asserted uniform cut. This descent avoids any bound on the degree of a field of definition for the individual projected components.

Apply this cut at each general-type step in the proof of the grid bound. The initial family is defined over $\mathbb Q$, with all forms and the twist recorded as parameters. So are the auxiliary families, since one can parameterize polynomials by their coefficients and stratify by geometric fiber dimension. For $K$-rational points on a union of components take the same unique-index step over $K$, treating intersections separately. All ordinary projection counts are geometric, and fixing low-rank coordinates only changes the twist inside $K$. Thus the arity and dimension inductions are uniform in the field.

## Why discriminants can be omitted in the prime estimate

Suppose the integral lifts have all conjugates bounded by $H\ge1$, as in the number-field note. First replace $K$ by the subfield $K_0$ generated over $\mathbb Q$ by the entries of the lifts. Every degree-one prime of $K$ contracts to a degree-one prime of $K_0$. Projective reduction is compatible with this restriction, including a site with both lift entries divisible at the prime, since one can normalize over the smaller local field first. Thus counting exceptional rational primes for $K_0$ suffices. Use the grid estimate over $K_0$ itself.

Write $d=[K_0:\mathbb Q]$. When $d>1$ select at most $M=\binom d2$ entries separating all pairs of embeddings of $K_0$, one for each pair if necessary. A linear combination of these entries with coefficients in $\{0,\ldots,M\}$ separates all embeddings simultaneously. Each forbidden equality cuts out a proper linear hyperplane containing at most a $1/(M+1)$ fraction of this coefficient grid. The resulting algebraic integer $\theta$ generates $K_0$ and every conjugate has magnitude at most $M^2H$. Consequently
$$
 |\Delta_{K_0}|\le |\operatorname{disc}(\mathbb Z[\theta])|
              \le (2M^2H)^{d(d-1)} .
$$
For $d=1$ the discriminant is one. All embeddings of $K_0$ extend to $K$, so the original height envelope suffices.

For the sharper $L_k$ below, use the [uniform twist version](paley-bounded-field-twists.md)
of the geometric argument, giving $O_k(b^k)$ nonzero square products
of $2k$ sextic values with constants uniform for degree at most $D$.
The above grid estimate alone gives the older cost $L_1=12$ and
$L_k=24k-20$ for $k\ge2$ by (5) of the grid note.

In each fixed moment a nonzero product $u$ of determinants satisfies $\log|N_{K_0/\mathbb Q}u|\ll_{D,k}\log(2H)$. For a nonsquare product the quadratic extension has absolute discriminant at most $|\Delta_{K_0}|^2|N_{K_0/\mathbb Q}(4u)|$. Thus both log discriminants are $O_{D,k}(\log(2H))$. The explicit prime ideal estimate in the companion note has uniform degree and discriminant dependence, and the collision estimates use only the norm envelope. With $\log(2H)=O(P^\alpha)$ the resulting exceptional bound is therefore still
$$
 P^{o(1)}\left[P^{L_k\delta}\left(P b^{-k}+P^{1/2+\alpha}\right)+(a+b)P^\alpha\right],
 \qquad L_k=12k.
$$
Here $a,b\ge P^\epsilon$, $0<4\delta<\epsilon\le1/2$, $0\le\alpha<1/2$, and $k\ge1$ is fixed. A prescribed library may now use different fields of degree at most $D$ for different pairs, even as $P$ varies. The argument still fixes the library before selecting the prime.
