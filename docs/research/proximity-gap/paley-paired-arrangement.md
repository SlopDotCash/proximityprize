# Cubic projections against an adaptive second set

Let $\chi$ be the quadratic character of an odd prime field, extended
by zero. Fix $0<\epsilon\le1$ and **prescribe** a set
$A\subseteq\mathbb F_p$ of size $m\ge p^\epsilon$ and an arbitrary
function $g:A\to\mathbb F_p$. Put $r=\lceil5/\epsilon\rceil$.
For all but $O_\epsilon(p^{3-\epsilon})$ triples $v$,
$$
 f_v(a)=g(a)+v_1a+v_2a^2+v_3a^3
 \quad\Longrightarrow\quad
 \sup_{|B|\ge p^\epsilon}
 \frac{\|(\chi(f_v(a)-b))_{a\in A,b\in B}\|_{\rm op}}{\sqrt{m|B|}}
 \ll_\epsilon p^{-\epsilon/(4r)} .                                  \tag{1}
$$
The [mixed moment refinement](paley-mixed-projections.md) now allows
$r=\max(3,\lceil2/\epsilon\rceil)$ in (1) and gives an additional
estimate with arbitrary prescribed entrywise weights.

Rows keep their original labels. The second set and both vertex weights
may be chosen after seeing $v$. The same conclusion holds with a
prescribed cubic denominator as described below.

This is a **written proof** using étale cohomology. The
[Lean file](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPairedArrangement.lean)
covers the coefficient recovery in the mod-two argument. The
[probe](../../../scripts/probes/probe_paley_paired_arrangement.py)
tests finite ranks, sums and a limitation of the conclusion.
Neither verifies the cohomological estimate in Lean.

## Why consider a double cover?

The [moving-pencil argument](paley-pencil-moments.md) averages over
both generators of a pencil. Fixing one generator leaves fewer parameters.
After opening the Gram moment the relevant sum is now a product of
characters of affine forms, with two parallel hyperplanes for every
sampled row. [Rojas-León's Corollary 2](https://arxiv.org/pdf/2106.05339#page=3)
gives square-root cancellation when the affine arrangement is in
general position among translates. Here an entire family of the
hyperplanes can pass through one point. For example all equations of
the form $v\cdot x_i+c=0$ pass through the origin.

The idea is to track the two parallel hyperplanes by different colors.
The top-degree relations caused by the concurrent hyperplanes involve
only one color. A relation coming from multiplication by the class of
the double cover has to involve both colors. This gives cancellation
even with those concurrent families. The same argument works with
more than two colors and yields joint sign statistics.

## The character sum for parallel families

Fix $D\ge3$, $N>D$, $t\ge2$. On $\mathbb A^D$ let $L_1,\dots,L_N$
be linear forms with every $D$ independent. Take $t$ distinct values
$b_{ij}$ for each $i$ and consider $H_i^j=\{L_i=b_{ij}\}$.
Suppose no $D+1$ distinct indices have a common point with a choice
of colors $j$ that is nonconstant. Then
$$
 \left|\sum_{z\in\mathbb F_p^D}
          \prod_{i=1}^N\prod_{j=1}^t \chi(L_i(z)-b_{ij})\right|
             \ll_{D,N,t}p^{D/2}.                                    \tag{2}
$$
Without the extra hypothesis, the bound $O_{D,N,t}(p^{(D+1)/2})$
holds. This weaker bound also applies to $t=1$.

### The algebra of the complement

Let $U$ be the complement of the hyperplanes. All cohomology groups
in this argument are geometric étale groups. On the algebraic closure
choose compatible roots of unity to identify the Tate twists when
computing dimensions. Write $A^\bullet=H^\bullet(U,\mathbb F_2)$ and
$e_i^j$ for the Kummer class of $L_i-b_{ij}$.

The corresponding cohomology over $\mathbb Z_2$ is free and generated as
an algebra by the degree-one classes. Here are details using the
[Gysin sequence and purity](https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=108).
For an affine arrangement delete one hyperplane. Its remaining open
part in the deletion complement is itself an arrangement complement
inside the hyperplane, disregarding empty and duplicate restrictions.
Induct on the number of hyperplanes, starting with affine space.
Every generator on this open part lifts from the deletion complement.
Cup products of lifts with the Kummer class of the deleted equation on
$U$ therefore map onto the cohomology of the open part under residue,
since that class has residue one. This works in every degree. The
Gysin sequences reduce to short exact sequences with free outer terms
and the indicated products supply the new generators. The same proof
works modulo two, with identical ranks.

Products using one index twice vanish by pullback from a punctured
affine line. Thus we have a surjection onto $A^\bullet$ from
$$
 T=\bigotimes_{i=1}^N
       \left(\mathbb F_2\oplus\bigoplus_{j=1}^t\mathbb F_2 e_i^j\right),
$$
where in each factor all positive-degree products vanish. The map is
an isomorphism through degree $D-1$. Indeed the flat cut out by any
such monomial has the indicated codimension and is contained in no
other hyperplane, by independence and parallelism. Near a generic point
of this flat, iterated residues along the transverse hyperplanes extract
precisely this monomial's coefficient. The other equations are units
there. This also works in degree $D$ for each mixed monomial under
the hypothesis of (2). Thus in degree $D$ the kernel is supported
on monochromatic monomials.

### Why the mixed coefficients suffice

Let $\omega=\sum_{i,j}e_i^j$ and let $\partial$ denote multiplication
by $\omega$. Then $\partial^2=0$. On $T$ the complex is a tensor product
of the two-term complexes $\mathbb F_2\to\mathbb F_2^t$ taking one to
the all-ones vector. Each is injective in degree zero, so the tensor
product is exact below degree $N$.

Suppose $u\in T^{D-1}$ and $w=\partial u$ maps to zero in $A^D$.
Every mixed coefficient of $w$ is zero. Take any monochromatic word
$S$ of degree $D$ and add a letter $x$ of another color with an unused
index. Such an index exists since $N>D$. The coefficient of
$\partial w$ on $S\cup\{x\}$ is zero. The term erasing $x$ gives
$w_S$ and all other terms are mixed, so $w_S=0$. The Lean lemmas
`step_step` and `one_color` prove this erasure argument. It follows
that $w=0$ already in $T$. Exactness there proves
$$
            H^j(A^\bullet,\omega\cup-)=0\qquad(j<D).                 \tag{3}
$$
Without the hypothesis on mixed intersections, exactness through
$j<D-1$ still follows from the isomorphism through degree $D-1$.

### From the double cover to a trace

Over $U$ take the finite étale double cover
$\pi:Y\to U$ given by $s^2=\prod_{i,j}(L_i-b_{ij})$. The permutation
sheaf modulo two is an extension of the constant sheaf by itself.
Indeed the invariant line is generated by $(1,1)$ and the quotient
map adds the two coordinates. A local choice of a sheet splits this
quotient. On changing sheets the splitting changes by $(1,1)$, so
the extension class is exactly the class $\omega$ of the cover.
The connecting map is cup product by this extension class.
The long exact sequence gives
$$
 b_j(Y,\mathbb F_2)-b_j(U,\mathbb F_2)
           =\dim H^j(A^\bullet,\omega\cup-).
$$
This is the étale version of the double-cover calculation in
[Yoshinaga, Theorem 3.7](https://arxiv.org/pdf/1902.06256#page=8).
Here the argument takes place directly in odd characteristic.

Over $\mathbb Q_2$ the permutation sheaf splits into the constant
sheaf and the quadratic local system $\mathcal L$. By
[reduction modulo two](https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=125),
$b_j(Y,\mathbb Q_2)\le b_j(Y,\mathbb F_2)$, with equality for $U$
by freeness. Subtracting gives
$$
      \dim H^j(U,\mathcal L)
             \le \dim H^j(A^\bullet,\omega\cup-).
$$
The right side is bounded in terms of $D,N,t$ and vanishes above $D$
by the deletion argument. By (3) and Poincaré duality for the smooth
$D$-fold $U$, compactly supported cohomology of this self-dual
local system occurs only in degree $D$, or in degrees $D,D+1$ for
the weaker bound. The trace function on $U$ is precisely the
character product, zero off $U$ by extension by zero. Apply the
[Grothendieck trace formula](https://www.math.univ-paris13.fr/~nocera/Notes/Sheaves-functions.pdf#page=5)
and [Deligne's weight bound](https://www.numdam.org/item/PMIHES_1980__52__137_0/)
for a sheaf pure of weight zero. In degree $j$ the eigenvalues have
absolute value at most $p^{j/2}$. This proves (2) and the weaker bound.

## Projecting an arbitrary nonconcentrated source

Let $d\ge2$, $D=d+1$ and $N=2r>D$. Fix nonempty $X\subseteq\mathbb F_p^d$
and an arbitrary offset function $g$ on $X$. Write
$$
 \rho=\max_{\Pi\text{ affine hyperplane}}\frac{|X\cap\Pi|}{|X|},
 \qquad f_v(x)=g(x)+v\cdot x .
$$
For ordered $t$-tuples $\mathbf y$ of distinct field elements define
$$
 K_v(\mathbf y)=\mathbb E_{x\in X}\prod_{j=1}^t\chi(f_v(x)-y_j),
 \qquad V_{r,t}(v)=\sum_{\mathbf y}|K_v(\mathbf y)|^{2r}.
$$
For $t\ge2$ the estimate is
$$
   \mathbb E_v V_{r,t}(v)
       \ll_{d,r,t} p^{t-D/2}+p^t\rho^{N/(D+1)}.                     \tag{4}
$$
For $t=1$ replace the first term by $p^{1-d/2}$.

### Excluding bad tuples without paying for them individually

Sample $N$ points of $X$ independently. Call a tuple good if every
at most $D$ of its entries are affinely independent and on no $D+1$
entries is a nonconstant binary assignment the restriction of an
affine functional. For any $u:X\to[-1,1]$ of mean $S$,
$$
 S^N\le2\mathbb E_{\mathbf x}
      \left[\mathbf1_{\rm good}\prod_i u(x_i)\right]
       +O_{D,N}(\rho^{N/(D+1)}).                                    \tag{5}
$$
To see this use inclusion-exclusion with two types of local events.

* A specified set of at most $D$ entries has a **minimal** affine
  dependence, including coincidence of two sites.
* A specified mixed binary assignment on $D+1$ entries is affine
  there and every $D$ of those entries are affinely independent.

In either event, fixing all but one entry in its support leaves at
most a $\rho$ proportion of choices for the last one. In the first
case it lies in a proper affine span. In the second the remaining
$D$ points determine the functional. A nonconstant functional requires
the last site to be on a specified hyperplane. A constant functional
cannot realize the mixed assignment.

For any nonempty intersection whose union of supports has size $j$,
select events in turn, each introducing a fresh index, until this
union is covered. At least $j/(D+1)$ events are selected. Reveal
their new variables in sequence, leaving one fresh variable last in
each event. This bounds the intersection probability by
$\rho^{j/(D+1)}$. Untouched variables still contribute $S^{N-j}$.
With at most $C=C(D,N)$ correction terms the total is at most
$\tfrac12|S|^N$ if $|S|\ge2C\rho^{1/(D+1)}$. Otherwise every
correction is $O_{D,N}(\rho^{N/(D+1)})$. This proves (5).

### Opening the moment

Apply (5) to the product defining $K_v$. For a fixed good tuple,
write $h_1=0,\ h_j=y_j-y_1$ and $c=-y_1$. The $N$ linear forms
$L_i(v,c)=v\cdot x_i+c$ on $D$ variables have the independence
required for (2). The levels are $b_{ij}=h_j-g(x_i)$.

Fix any $D+1$ indices and a mixed choice $j(i)$ of colors.
The affine dependence of these sites is unique up to scaling, with
coefficients $\lambda_i$. Simultaneous incidence requires
$$
        \sum_i\lambda_i h_{j(i)}=\sum_i\lambda_i g(x_i).
$$
For every used color the sum of the corresponding coefficients is
nonzero. Otherwise the binary indicator of that color would annihilate
the dependence and hence be affine on those sites. In particular the
equation involves some $h_j$ with $j\ne1$. Taking the union over the
boundedly many choices excludes $O_{D,N,t}(p^{t-2})$ vectors of
differences. The remaining $O(p^{t-1})$ vectors satisfy (2).
Thus the contribution of the good tuple to the sum over columns
averaged over $v$ is bounded in absolute value by a constant times
$$
 p^{-d}\left(p^{t-1}p^{D/2}+p^{t-2}p^{(D+1)/2}\right)
           \ll p^{t-D/2}.
$$
For $t=1$ use just the weaker bound. Summing the error term of (5)
over the ordered columns proves (4).

## Consequences

### Cubics with a fixed denominator

For the cubic curve $X=\{(a,a^2,a^3):a\in A\}$ one has $\rho\le3/m$.
Taking $t=2$ in (4) gives
$$
       \mathbb E V_{r,2}\ll_r 1+p^2(3/m)^{2r/5}.
$$
This is bounded for the chosen $r$ in (1). Markov gives
$V_{r,2}\le p^\epsilon$ outside a fraction $O_\epsilon(p^{-\epsilon})$.
For any $B$ of size $b$ let $M$ be the projected matrix. The
[off-diagonal Gram argument](paley-pencil-moments.md) gives
$$
 \frac{\|M\|_{\rm op}^2}{mb}
      \le\frac1b+\left(\frac{V_{r,2}}{b^2}\right)^{1/(2r)} .
$$
Indeed $M^\top M/m$ has diagonal at most one. Bound the off-diagonal
operator norm by the Frobenius norm and then apply Hölder. This proves
(1) simultaneously for all $B$, including any choice based on $v$.
Uniform discrepancy with arbitrary bounded vertex weights follows
by Cauchy–Schwarz.

More generally fix a nonzero binary cubic $Q$ and a prescribed subset
$A$ of the projective line avoiding its zeros. Complete $Q$ to a
basis $Q,P_1,P_2,P_3$ of binary cubics and map the site $a$ to
$(P_1(a),P_2(a),P_3(a))/Q(a)$. This is injective since the full
cubic embedding separates projective points. A proper affine
hyperplane contains at most three such sites by the degree bound.
This proves (1) for the fixed denominator with arbitrary prescribed
offset. When $g=0$ and $v\ne0$, each fiber has at most three points.
Keeping one row per distinct image costs at most $\sqrt3$ in the
normalized bound.

### Distinct images for general projections

The operator conclusion also holds for $d\ge3$ and $\rho\le p^{-\tau}$
with $r$ chosen so $2r>d+1$ and $2r\tau\ge2(d+2)$. To obtain a
power saving for distinct images even with arbitrary $g$, let
$m=|X|$ and $C_v$ count ordered pairs with the same image.
Then
$$
       \mathbb E C_v=m+m(m-1)/p,\qquad |f_v(X)|\ge m^2/C_v ,
$$
since equality of two distinct sites' images imposes one linear
condition. If $m\le p^{1-\epsilon/3}$, Markov on $C_v-m$ gives
$|f_v(X)|\ge m/2$ outside a fraction $O(p^{-\epsilon/3})$ and
compression costs at most $\sqrt2$. For larger $m$, apply Markov
to $C_v/m^2$ to obtain $|f_v(X)|\ge p^{1-2\epsilon/3}$ with the
same exceptional fraction. Full-field character orthogonality now
gives normalized operator norm at most $p^{-\epsilon/6}$ for all
partners of size at least $p^\epsilon$.

### Simultaneous sign patterns

For fixed $t\ge2$, $d\ge2t$ and $\rho\le p^{-\tau}$ choose
$N=2r>D$ so $\tau N/(D+1)\ge t+1/2$. By (4) and the singleton
estimate,
$$
         \mathbb E_v\sum_{j=1}^t V_{r,j}(v)\ll_{d,r,t}p^{-1/2}.
$$
Consequently, except on an $O_{d,r,t}(p^{-1/4})$ fraction of directions,
every product on between one and $t$ distinct columns has absolute
mean $\ll p^{-1/(8r)}$. In particular four additive coordinates
give simultaneous pair cancellation.

For frequencies of actual sign patterns, a zero entry also needs
attention. Since $1/m\le\rho$, the expected sum of squared fiber
proportions is at most $\rho+1/p$. Except on a fraction
$O(p^{-\min(\tau,1)/2})$ each fiber proportion is therefore at most
$p^{-\min(\tau,1)/4}$ by Markov. Outside both exceptional sets,
expand $2^{-t}\prod_j(1+\sigma_j\chi(f_v(x)-y_j))$ for any
$\sigma\in\{\pm1\}^t$. Away from zeros this is exactly the indicator
of the pattern. Its frequency on the labelled rows is thus
$$
     2^{-t}+O_{d,r,t}(p^{-1/(8r)}+p^{-\min(\tau,1)/4})
$$
uniformly over the distinct columns and patterns.

## A limitation at the identity

For $p>3$ put $A=\{a:\chi(a(a-1))=1\}$. The complete two-point sum
is $-1$, so $|A|=(p-3)/2$. On the quartic lift
$(a,a^2,a^3,a^4)$ every affine hyperplane contains at most four sites.
Yet projection onto the first coordinate gives identical columns at
zero and one. Thus one cannot demand pair cancellation for every
direction, even under the strongest general-position condition here.
This example has only two distinguished columns. It does not refute
discrepancy for polynomial-size partners.

The missing step for unrestricted Paley discrepancy is already visible
in (1) with $g=0$. Every prescribed set is the first-coordinate image
of its cubic lift. The exceptional directions in (1) may contain that
specific direction.

Run `python3 scripts/probes/probe_paley_paired_arrangement.py` to
check the finite rank identities for two and three colors and the
failure of the mixed-only test at $N=D=4$. For six specified sites
on each of two cubic curves it also sums over all parameters, giving
paired sums $495$ at $p=17$ and $1607$ at $p=23$. The full sums over
ordered distinct columns are respectively $7920$ and $35354$, exactly
$p-1$ times the paired sums by scaling.
