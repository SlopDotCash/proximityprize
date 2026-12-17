# Paley libraries in a fixed number field

This written transfer combines the [grid estimate](paley-grid-moments.md) using family 383 with the [Dedekind zeta statement of family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md). Both are external inputs here. No verification of their proofs is claimed in this note.

Let $K$ be any fixed number field, $0\le\alpha<1/2$, $0<\epsilon\le1/2$ and $4\delta<\epsilon$ with $\delta>0$. Prescribe $A,B\subset\mathbb P^1(K)$ of sizes $a,b\ge P^\epsilon$ before selecting the rational prime. Assume integral lifts with all archimedean conjugates bounded in absolute value by $H$, where $\log(2H)=O(P^\alpha)$. For every degree-one prime ideal $\mathfrak p$ above $p\in[P,2P]$, reduce projectively and take distinct sites. The matrix $\bar M_{\mathfrak p}$ of quadratic characters of determinants satisfies
$$
 \|\bar M_{\mathfrak p}\|\le P^{-\delta}\sqrt{|\bar A||\bar B|}
$$
simultaneously at all such ideals, except for at most
$$
 P^{o(1)}\left(P^{L_k\delta}(P b^{-k}+P^{1/2+\alpha})+(a+b)P^\alpha\right)
$$
rational primes, for every fixed $k\ge1$, with $L_k=12k$ by the [uniform twist proof](paley-uniform-twist-grid.md). This includes all choices of a common projectivity after seeing the prime. In particular $K=\mathbb Q(i)$ permits either choice of a square root of $-1$ modulo each prime $p\equiv1\pmod 4$ in evaluating a whole template of Gaussian rational labels. The library union bound of (5) of the grid note is unchanged.

## Arithmetic proof

For a nonzero algebraic integer $D$ with $\log |N_{K/\mathbb Q}D|\ll P^\alpha$, nonsquare in $K$, one has
$$
 \sum_{P\le N\mathfrak p\le 2P,\ f(\mathfrak p)=1}
               \chi_{\mathfrak p}(D)\log N\mathfrak p
              \ll_{K} P^{1/2+\alpha+o(1)}
$$
with dependence also on the norm envelope. Indeed take $L=K(\sqrt D)$. The relative discriminant divides $(4D)$ by the order spanned by $1,\sqrt D$, so $|\Delta_L|\le |\Delta_K|^2 |N_{K/\mathbb Q}(4D)|$. By [Grenié and Molteni, Corollary 1.2](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=3), applied with the external Dedekind zero statement, for $F=K,L$ and $x\asymp P$,
$$
 \psi_F(x)=x+O\left(\sqrt x (\log x\log|\Delta_F|+[F:\mathbb Q]\log^2 x)\right).
$$
Subtract the dyadic differences for $L$ and $K$. Terms supported on rational prime powers of exponent at least two total $O_K(\sqrt P\log^2 P)$, by summing over rational primes at most $\sqrt{2P}$. Above a degree-one prime ideal of $K$ away from $2D$ the number of degree-one primes of $L$ above it is two or zero according as $D$ is a square or nonsquare in the residue field. Subtraction therefore gives precisely the character. The omitted primes over $2D$ cost $O_K(1+\log |N_{K/\mathbb Q}D|)$. For square $D$ the elementary $O_K(P\log P)$ bound suffices.

Use the repeated-row improvement and the even moment from the grid note with $h=6$, $r=k$, now summed with weight $\log N\mathfrak p$ over degree-one prime ideals. The lifts of labels for computing matrix entries are locally primitive at the ideal in question, so all reductions exist. Upon expanding each fixed term, first discard any identically zero determinant product. Otherwise $D$ is the product of the indicated determinants of the prescribed integral lifts, satisfying the required norm envelope by fixed degree and the archimedean bounds. At primes not dividing $D$, each involved lift is already locally primitive, and the term equals $\chi_{\mathfrak p}(D)$, choosing the prescribed lift when primitive. At primes dividing $D$ the weighted error is $O(\log|N_{K/\mathbb Q}D|)$ per term. This avoids any assumption on the class group. Estimate nonsquares by the preceding sum and count squares by the grid theorem over $K$. All moment normalizations are unchanged. Finally each collision of distinct labels implies divisibility of their nonzero integral determinant, even for nonprimitive lifts. Thus the half-survival argument applies by the same norm bound. Counting bad ideals bounds the number of bad rational primes.

The [uniform version](paley-bounded-degree-libraries.md) allows the field to vary with bounded degree. The prime can still have no degree-one place, and the assertion gives no estimate for templates chosen arbitrarily at a single prime.
