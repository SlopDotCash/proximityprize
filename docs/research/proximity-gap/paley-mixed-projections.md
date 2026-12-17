# Mixed moments for projected Paley matrices

The [paired-arrangement bound](paley-paired-arrangement.md) can be
sharpened on a set with every $d+1$ distinct sites affinely independent.
A single bad intersection in the hyperplane arrangement need not
spoil cancellation. To obstruct the argument, bad intersections must
cover all the indices outside one basis.

Two consequences follow.

* For any prescribed $A\subseteq\mathbb F_p$ of size $m\ge p^\epsilon$,
  $0<\epsilon\le1$, and prescribed $g:A\to\mathbb F_p$, set
  $f_v(a)=g(a)+v_1a+v_2a^2+v_3a^3$. Put
  $r=\max(3,\lceil2/\epsilon\rceil)$. For all but
  $O_\epsilon(p^{3-\epsilon})$ triples $v$, simultaneously for all
  $B$ of size at least $p^\epsilon$,
  $$
        \frac{\|(\chi(f_v(a)-b))_{a\in A,b\in B}\|_{\rm op}}
             {\sqrt{m|B|}}\ll_\epsilon p^{-\epsilon/(4r)} .
  $$
  The previous choice was $r=\lceil5/\epsilon\rceil$.
* With a higher moment we can also multiply entries by any prescribed
  bounded matrix, then choose an arbitrary injection of the columns
  into the field after seeing $v$. The result allows an adaptive
  rational function of bounded degree in higher dimensions.

These are written results using the same étale cohomology input.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPairedArrangement.lean)
checks the new mixed replacement argument. The
[probe](../../../scripts/probes/probe_paley_mixed_projections.py)
checks the color choices, parameter comparison and two finite expansions
of the moments.

## One and two parameter averages

Fix $d\ge2$, $D=d+1$, $N=2r>D$, and $t,s\ge2$. Let $X$ be a set of
$m\ge D$ sites in $\mathbb F_p^d$ such that every $D$ distinct sites
are affinely independent. Prescribe any $g:X\to\mathbb F_p$.
Write $f_v(x)=g(x)+v\cdot x$ and $\mathcal P_t$ for all monic squarefree
polynomials of degree $t$. With independent uniform parameters $v,w$,
$$
 \begin{aligned}
 \mathbb E_v\sum_{P\in\mathcal P_t}
   |\mathbb E_X\chi(P(f_v))|^N
      &\ll p^{t-D/2}+p^t m^{-r},\\
 \mathbb E_{v,w}\sum_{P\in\mathcal P_t,Q\in\mathcal P_s}
   |\mathbb E_X\chi(P(f_v))\chi(Q(f_w))|^N
      &\ll p^{t+s-D}+p^{t+s}m^{-r}.                               \tag{1}
 \end{aligned}
$$
Constants can depend on the fixed indices. We take $p$ sufficiently
large, in particular $p>\max(t,s)$. Restricting to split quadratics
and multiplying by two gives the ordered off-diagonal Gram moment.

### Keep distinct sites in the expansion

For $u:X\to[-1,1]$, $S=\mathbb E_X u$, we have
$$
 S^N\le 2m^{-N}\sum_{x_1,\ldots,x_N\text{ distinct}}\prod_i u(x_i)
                                      +O_N(m^{-r}).               \tag{2}
$$
Indeed use inclusion-exclusion for equalities between sites.
A partition with $j$ nonsingleton and $l$ singleton blocks contributes
at most $m^{j+l-N}|S|^l$ in absolute value, with $2j+l\le N$.
Each correction is bounded by
$\delta |S|^N+C_{\delta,N}m^{-N/2}$ by Young's inequality. Take
$\delta$ small enough for all corrections together.

### Complete polynomials including nonsplit ones

For a fixed distinct tuple $\mathbf x$ let
$$
 L_t(\mathbf x)=
 \mathbb E_v\sum_{P\in\mathcal P_t}\prod_i\chi(P(f_v(x_i))).
$$
Write $P(Z)=P_0(Z+c)$ uniquely with $P_0$ monic and its roots
$u_1,\ldots,u_t$ summing to zero. Over the algebraic closure the
hyperplanes in the complete sum over $(v,c)$ for fixed $P_0$ are
$$
               v\cdot x_i+c=u_j-g(x_i).
$$
The arrangement and the double cover are defined over $\mathbb F_p$
even when the individual roots are permuted by Frobenius. The
[cohomology and residue argument](paley-paired-arrangement.md#the-algebra-of-the-complement)
is geometric. Thus the complete sum is $O(p^{(D+1)/2})$ in general
and $O(p^{D/2})$ if the degree $D-1$ cohomology of multiplication by
the cover class vanishes. The trace on the complement is unchanged
since the equation of the cover uses the product of all factors.

For a proposed mixed incidence on $D+1$ indices let $\lambda_i$ be
their affine dependence, unique up to scale with every coefficient
nonzero. If the assigned colors are $j(i)$, then
$$
    \sum_j s_j u_j=\sum_i\lambda_i g(x_i),\qquad
    s_j=\sum_{i:j(i)=j}\lambda_i .                                \tag{3}
$$
If some $s_j\ne0$ the left side is nonconstant on the centered-root
hyperplane, since $\sum s_j=0$ and $p>t$. Multiply the difference of
the two sides over all permutations of the roots. This symmetric
polynomial remains nonzero on that hyperplane, hence gives a nonzero
polynomial in the $t-1$ free coefficients of $P_0$. Its degree is
bounded. All such incidences together therefore exclude only
$O(p^{t-2})$ centered polynomials per tuple. Their contribution to
$L_t$ is $O(p^{-d+t-2+(D+1)/2})=O(p^{t-D/2-1/2})$.

For the remaining polynomials each mixed incidence requires a
nonconstant binary assignment on its $D+1$ sites to be affine.
Indeed the indicator of any used color annihilates $\lambda$, so
belongs to the image of the affine evaluation map.

### A nonzero coefficient needs many bad intersections

Use the [auxiliary algebra and erasure differential](paley-paired-arrangement.md#why-the-mixed-coefficients-suffice)
$T,\partial$ from the paired argument. If exactness fails in degree
$D-1$ of the complement, there is a nonzero $w=\partial u$ in $T^D$
mapping to zero in the complement algebra. Otherwise exactness of $T$
would suffice. For every word with nonzero coefficient in $w$, its
$D$ hyperplanes must meet an additional hyperplane. In the absence of
one, iterated residues recover that coefficient.

Choose such a word with index set $I$. For any unused index $k$ choose
a color so that replacing **any** letter by this new letter gives a
mixed word. Either of two distinct colors can be tried. If both fail
then after two erasures a remaining old letter would have to have
both colors, impossible since $D\ge3$. On adjoining the new letter
the corresponding coefficient of $\partial w$ vanishes. Erasing the
new letter contributes the original nonzero coefficient, so some
replacement is nonzero. This is the Lean lemma `mixed_replacement`.

Thus every $k\notin I$ participates in a mixed incidence on
$$
               (I\setminus\{i\})\cup\{k,\ell\}
$$
for some $i\in I$ and some additional index $\ell$, possibly $i$.
Parallel hyperplanes of the same index are disjoint. Each such
constraint involves at most two indices outside $I$.

Fix the index patterns and binary assignments, with only boundedly
many choices. Reveal $I$ first. Keep selecting constraints introducing
at least one fresh index until all are covered. In each selected
constraint leave one fresh site until last. The other $D$ distinct
sites determine the affine functional realizing the binary assignment.
A constant functional cannot extend to a mixed assignment. Otherwise
the fresh site lies on a hyperplane containing at most $D-1$ sites of
$X$. Consequently the number of such distinct tuples divided by
$m^N$ is
$$
       O(m^{-a}),\qquad a=\lceil(N-D)/2\rceil=r-\lfloor D/2\rfloor .
$$
The count used here depends only on the sites. It works simultaneously
for the two degrees in (1).

### Absorbing the exceptional tuples

Outside this tuple class we have $|L_t|\ll p^{t-D/2}$, including the
exceptional centered polynomials already charged. On the class use
$|L_t|\ll p^{t-(D-1)/2}$. In the second expansion the complete sums
factor as $L_t(\mathbf x)L_s(\mathbf x)$. Thus for $j=1,2$ independent
parameters and total degree $b=t$ or $t+s$, (2) gives the bound
$$
        O(p^{b-jD/2}+p^{b-j(D-1)/2}m^{-a}+p^bm^{-r}).
$$
Since $Da\ge r$ for $2r>D$, the middle term is absorbed by the first
when $m\ge p^{jD/(2r)}$ and by the last otherwise. This proves (1).

For the cubic consequence use $D=4$, $t=2$. The first moment in (1)
is $O(1)$ at the stated choice of $r$. Markov and the
[off-diagonal Gram inequality](paley-paired-arrangement.md#cubics-with-a-fixed-denominator)
give the result, since the cubic curve satisfies the independence
hypothesis by Vandermonde. The argument also works for the fixed
denominators there, which preserve that independence.

## Adaptive rational functions with a fixed matrix of weights

Let $J$ have size $1\le n\le p$. Fix an arbitrary complex matrix $H$
on $X\times J$ with $|H|\le1$. For each $v$ allow a nonconstant rational
function $R_v$ of degree at most $k$, and any injection $y_v:J\to\mathbb F_p$.
Define, with zero at poles,
$$
 A_v(x,b)=\chi(R_v(f_v(x))-y_v(b)),\quad
 D_v(H)=\sup_{R_v,y_v}\frac{\|H\circ A_v\|_{\rm op}}{\sqrt{mn}},
$$
where $\circ$ is entrywise multiplication. For $D\ge4k$ and
$m^r\ge p^{4k}$, still requiring $2r>D$, we have
$$
                        \mathbb E_v D_v(H)^{4r}\ll 1/n .           \tag{4}
$$
In particular in dimension three one can take $k=1$, $m\ge p^\epsilon$
and $r=\lceil4/\epsilon\rceil$. A fixed $H$ may be chosen in terms
of the source and an arbitrary target rectangle. Only the rational
map, column labels and operator test vectors vary with $v$.

Choose maximizing parameters. Write $R_v=A/B$ in reduced form of
degree $l$. Discard $O_k(1)$ columns for which $A-y_v(b)B$ has degree
below $l$ or is not squarefree. The leading coefficient removes at
most one value. A repeated root must be a zero of $A'B-AB'$, a
nonzero polynomial for $p>k$, and cannot be a pole. Each such root
specifies just one value. The discarded matrix has squared normalized
operator norm $O_k(1/n)$ by its Frobenius norm.

On retained columns the denominator contributes only a common row
factor of modulus at most one, including zeros at poles. Remove that
factor for an upper bound. Distinct polynomials $A-y_v(b)B$ are
coprime. For $b\ne c$ write $P_{v,bc}$ for their monic normalized
product, in $\mathcal P_{2l}$. For fixed $v$ the multiplicity of this
label among ordered pairs is at most two, since any root specifies
its original column. Define
$$
 C_v(b,c)=\mathbb E_X\overline{H(x,b)}H(x,c)\chi(P_{v,bc}(f_v(x))),
 \qquad S_v=n^{-2}\sum_{b\ne c}|C_v(b,c)|^N .
$$
Set $C_v$ to zero if either column was discarded. Leading coefficient
signs do not affect the absolute values. The Gram estimate gives
$D_v(H)^2\ll_k 1/n+S_v^{1/N}$.

For a fixed pair expand $|C_v|^N=C_v^r\overline{C_v}^{\,r}$ over
$N$ independent rows. Its factors from $H$ are independent of $v$
and bounded by one in modulus. Apply Cauchy–Schwarz on row tuples to
remove these factors after averaging over $v$. Opening the square
introduces a second independent projection and gives
$$
 (\mathbb E_v |C_v(b,c)|^N)^2
 \le\mathbb E_{v,w}
  \left|\mathbb E_X\chi(P_{v,bc}(f_v))\chi(P_{w,bc}(f_w))\right|^N .
$$
Use zero on the right for a discarded pair in either projection.
By Cauchy–Schwarz over pairs, the bounded multiplicity just proved,
and (1) summed over the boundedly many even degrees up to $2k$,
$$
    (\mathbb E_v S_v)^2
          \ll n^{-2}(p^{4k-D}+p^{4k}m^{-r})\ll n^{-2}.
$$
Raising the Gram bound to power $N$ proves (4).

## What this says about averaging copies

Consider a signed sum
$$
       U(x,b)=\mathbb E_v a_v u_v(x) z_v(b) A_v(x,b)
$$
with both vertex vectors of normalized $L^2$ norm at most one.
Choose a single $H$ such that $HU=|U|$ entrywise. This choice is
allowed since it is common to all parameters in (4). Operator duality
and Hölder give
$$
 \mathbb E_{X,J}|U|\ll n^{-1/(4r)}\|a\|_{4r/(4r-1)} .
$$
If $|a|$ is constant on a fraction $\sigma$ of parameters and zero
elsewhere, the bound becomes
$O((\sigma n)^{-1/(4r)}\mathbb E|a|)$. Thus a diffuse combination of
low total variation cannot reproduce a prescribed matrix with large
average absolute value. This also allows unrelated adaptive column
injections, beyond the [projective-copy count](paley-projection-count.md).
The bound permits concentration on one vector. In particular none
of these averages rules out a biased identity projection.
