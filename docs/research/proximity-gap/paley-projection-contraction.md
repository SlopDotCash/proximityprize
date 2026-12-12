# Projection moments with dependent rows

Let $X\subseteq\mathbb F_p^d$ be any nonempty set, $m=|X|$.
Fix $d\ge2$, $D=d+1$, $N=2r>D$, $t\ge2$. Prescribe any offset
$g:X\to\mathbb F_p$. Set
$$
 \rho=\max_{\Pi\text{ affine hyperplane}} |X\cap\Pi|/m,\qquad
 f_v(x)=g(x)+v\cdot x,\qquad
 V_{r,t}(v)=\sum_{y_1,\ldots,y_t\ {\rm distinct}}
     \left|\mathbb E_X\prod_j\chi(f_v(x)-y_j)\right|^{2r}.
$$
The following written estimate sharpens the dependence on $\rho$ in
the [paired-arrangement estimate](paley-paired-arrangement.md):
$$
 \mathbb E_v V_{r,t}(v)
 \ll_{d,r,t} p^{t-D/2}+p^{t-1}\rho^{r-1}+p^t m^{-r}
 \ll_{d,r,t} p^{t-D/2}+p^t\rho^r.                                  \tag{1}
$$
The [two-pass refinement](paley-projection-closure.md) improves
the middle term of the first estimate to $p^{t-1}\rho^r$ for
$r\ge D-2$.

The last comparison uses $\rho\ge\max(1/p,1/m)$. For example in
dimension three, $\rho\le p^{-\tau}$ and $m\ge p^\epsilon$ suffice
for a bounded average with two columns as soon as
$r\ge\max(3,1+1/\tau,2/\epsilon)$.

The [mixed projection result](paley-mixed-projections.md) proves the
corresponding estimate for rows in affine general position. In the
general case we must account for cohomology in degrees strictly
below $D-1$. Each obstruction in these degrees forces a sequence of
affine dependencies covering all the sampled rows. The main device
is to erase one factor only where it is independent of the other
factors through its intersection flat.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyProjectionContraction.lean)
checks the abstract homotopy and covering arithmetic. The
[finite checks](../../../scripts/probes/probe_paley_projection_contraction.py)
compute small ranks and a collision identity. The cohomological
and counting arguments below are outside those checks.

## Flat summands and the differential

By [distinct sampling](paley-mixed-projections.md#keep-distinct-sites-in-the-expansion)
it suffices to average over ordered distinct tuples of $N$ sites
$x_i$, with normalization $m^{-N}$, at cost $O(p^tm^{-r})$.
Put $a_i=(x_i,1)$, $c=-y_1$, $h_j=y_j-y_1$. For fixed differences
$h_1=0,h_2,\ldots,h_t$ use the hyperplanes
$$
              H_i^j:\quad a_i\cdot(v,c)=h_j-g(x_i).
$$
Write $A^\bullet$ for the geometric mod-two étale cohomology of their
complement, and $\delta$ for multiplication by the sum of their Kummer
classes. This is a differential, since the individual classes square
to zero and coefficients have characteristic two. Write
$\mathcal H^q=H^q(A^\bullet,\delta)$.

If $\mathcal H^i=0$ for $i<q$, the [double-cover comparison](paley-paired-arrangement.md#from-the-double-cover-to-a-trace)
bounds the normalized complete character average over $(v,c)$ by
$O(p^{-q/2})$. Indeed the quadratic local system then has ordinary
cohomology only in degrees at least $q$, hence compactly supported
cohomology only through $2D-q$. The same deletion argument bounds all
Betti numbers in terms of the fixed indices. We use $q\le D$, and
$\mathcal H^0=0$ since the class of the cover is nonzero.

Here are details of the decomposition used below. A flat is a
nonempty intersection of hyperplanes, including the ambient space.
Degree $q$ is spanned by monomials on $q$ independent normals.
Dependent products vanish by pullback from an arrangement in lower
dimension. Group the monomials by their codimension-$q$ intersection
flat $F$. They give a direct sum, with the summand at $F$ equal to
degree $q$ for the arrangement of hyperplanes containing $F$, called
the localization at $F$. This is a central arrangement in the
transverse space, times an affine space.

To check directness, the map from the sum of localizations is
surjective by generation. For equality of dimensions delete one
hyperplane $E$. The [deletion and restriction sequence](paley-paired-arrangement.md#the-algebra-of-the-complement)
gives the sum of the degree-$q$ dimension after deletion and the
degree-$(q-1)$ dimension on $E$. Apply the same recursion to each
localization at a flat inside $E$. The deletion terms, together
with unchanged flats outside $E$, are just the localizations after
deletion. If a flat disappears, the corresponding deletion has
rank below $q$ and its term is zero. The restriction terms are
precisely the localizations in $E$ in codimension $q-1$. Induction
proves equality.

## Lower degrees

For $1\le q\le D-2$, the proportion of tuples which can have
$\mathcal H^q\ne0$ for **any** choice of the levels is
$$
                 O(\rho^{\lceil(N-q)/2\rceil}).                    \tag{2}
$$
For a hyperplane $E$ define a degree-minus-one operator $h_E$ on
each flat summand separately. If $E$ contains the flat and its normal
is outside the span of the other normals through that flat, delete
its factor. Indeed let $G$ be the intersection of the other
hyperplanes through the flat. Its codimension is one less, and the
hyperplanes containing $G$ are exactly those others. The localization
splits off an independent punctured line. Multiplication by the
letter of $E$ identifies the summand at $G$ with the given summand,
so its inverse is well-defined.
Otherwise set $h_E=0$ on the summand. The map
$$
                 P_E=1+\delta h_E+h_E\delta
$$
commutes with $\delta$ and induces the identity on cohomology.
In particular any finite composition preserves a nonzero class.

Consider a monomial $M$ on independent indices $I$, $|I|=q$.
Take $E=H_k^1$. If $k\notin I$ then $h_E M=0$. For $P_E M$ to
survive one needs either $a_k\in\operatorname{span}(a_I)$ or some
$\ell\notin I\cup\{k\}$ with
$$
   a_\ell\in\operatorname{span}(a_I,a_k)
                 \setminus\operatorname{span}(a_I).                \tag{3}
$$
Otherwise adjoining $E$ to $M$ gives an independent product at a
flat where $E$ can be erased. Thus $h_E\delta M=M$, which cancels
$M$. Products not containing $E$ cannot contribute to $h_E$ since
their own factors already span the localization's normal space.

If $k\in I$ but $M$ uses a different color, adding any letter cannot
bring its flat inside the parallel $E$. If $M$ uses $E$ and $E$
is dependent on other normals through its flat, this dependence
persists when the flat shrinks. Neither case introduces a new index.
In the remaining case $h_E M$ deletes $E$. Replacing $E$ by a new
letter of index $\ell$ in $\delta h_E M$ cancels with the corresponding
term of $h_E\delta M$ if $a_\ell$ is outside the old span and $E$
can still be erased after adjoining this letter. For a surviving
replacement we therefore have $a_\ell$ in the old span or a witness
as in (3) with $\ell$ taking the role of $k$ and a further index
outside $I\cup\{\ell\}$. Indeed, if every
additional normal at the extended flat belonged to the old span,
all its hyperplanes would contain the old flat too, so none could
destroy the independence of $E$.

Compose $P_{H_k^1}$ for all $N$ indices. If the cohomology is nonzero,
some spanning monomial gives a nonzero result. Expand the successive
images using the displayed cancellations and follow one surviving
sequence. Starting with the first $q$ indices, reveal each fresh
index when it enters a monomial, when it is processed, or when it is
a witness in (3). Each step introducing a fresh index forces a span
condition on one or two fresh sites. In (3) the two normals outside
the old span are proportional modulo that span. Either can therefore
be revealed last. The last site lies in a proper affine flat because
$q+1\le D-1$. Its probability cost is at most $\rho$. We are counting
with denominator $m^N$, so distinctness can only reduce the count.
All indices are processed and each step costs at most two new indices.
There are boundedly many witness patterns. This proves (2).

## The last degree below the ambient dimension

Call a minimal linear dependence of normals a circuit. Within each
circuit write the relation with coefficients $\lambda_i\ne0$.
Concurrency of a coloring requires
$$
        \sum_i\lambda_i h_{j(i)}=\sum_i\lambda_i g(x_i).
$$
Exclude the $O(p^{t-2})$ choices of differences satisfying any such
equation with nonconstant left side. All remaining choices are called
regular. Every concurrent circuit for regular differences has zero
coefficient sum in each color, since $\sum_i\lambda_i=0$. In
particular no color occurs exactly once.

Two consequences will be used. A flat cut out by independent
hyperplanes of a single color contains no hyperplane of another
color. Moreover $\mathcal H^1=0$. A mixed pair of distinct indices
has no third hyperplane through its flat, since that would give a
circuit of size three with a singleton color. Thus the cocycle
equations equate the two coefficients at each mixed pair. The graph
on letters joining distinct indices with distinct colors is connected
for $N\ge3,t\ge2$, so every such cocycle is a multiple of the cover
class.

For regular differences, the proportion of tuples which can have
$\mathcal H^{D-1}\ne0$ is
$$
    O(\rho^a),\qquad a=\left\lceil\frac{N-D}{D-1}\right\rceil .       \tag{4}
$$
Here (3) alone would be insufficient since $D-1$ normals and one
new normal can already span the whole space.

### Separating short dependencies

Form the hypergraph of circuits of size at most $D$ on the indices.
Let its components, including singletons, be $C_i$. For the arrangement
on a component write $A_i$ for its algebra. Multiplication gives a
surjection
$$
                  B=\bigotimes_i A_i\longrightarrow A
$$
commuting with the differentials, using the total differential on $B$.
It is an isomorphism through degree $D-1$. Indeed any union of
independent component words of total size at most $D-1$ remains
independent, as a dependence across components would contain a short
circuit. At the flat it defines, every additional hyperplane belongs
to the component of the normals it depends on, by the same argument
with one more letter. The localization is therefore the product
of the component localizations in independent coordinates. Its
component flats are recovered by intersecting the hyperplanes
through it in each component. The flat decomposition proves the claim.

Each component has zero cohomology in degree zero for its differential.
If there are at most $D-1$ components, start with one site in each
and grow them along short circuits. Each selected edge meets an old
site, introduces at most $D-1$ new sites, and forces the last one
into a proper affine span. This already gives (4).
Otherwise $H^{D-1}(B,\delta)=0$ by the tensor product formula. Thus
failure of exactness for $A$ yields
$$
       0\ne w=\delta u\in B^D,\qquad w\mapsto0\text{ in }A^D,
          \qquad\delta w=0.                                      \tag{5}
$$

### Why a mixed incidence must involve every outside index

Some nonzero multidegree piece $w_\alpha$ uses at least two components.
Otherwise choose a nonzero piece $w_{D e_i}$, where $e_i$ is a
component unit vector, and another component $C_L$. The multidegree
$D e_i+e_L$ part of $\delta w$ is exactly the tensor product of this
piece with the sum of the degree-one letters in $C_L$. Both factors
are nonzero, contradicting (5).

Fix such a multidegree $\alpha$ and let $J$ be its active components.
For any index $k$ in a component $C_L$ outside $J$, there must be a
mixed concurrent circuit of size $D+1$ on $k$, $D-1$ indices from
$J$, and one more index.

Suppose there is none. Fix a color $j$. Consider words contributing
to multidegree $\alpha-e_i+e_L$ for $i\in J$, with letter $H_k^j$
in $C_L$. Expand each factor in monomials independent inside its
component before applying the following test. Their combined normals are independent, since a new dependence crossing
components on at most $D$ indices is impossible. On every mixed
such word the operator $h_{H_k^j}$ recovers the word with the
letter erased. Otherwise at the vertex some other hyperplane would
have normal outside the span of the remaining $D-1$ normals. Its
circuit with the basis must contain $k$, hence cross components,
and so have size $D+1$. It would give the excluded mixed concurrence.

Apply $h_{H_k^j}$ to the zero image in (5). Words omitting this letter
give zero. Compare in degree $D-1$ using the isomorphism. In each
multidegree $\alpha-e_i$, the sum of the erased words from mixed
terms must lie in the span of monochromatic words of color $j$,
because the only other contributions come from monochromatic terms.
Consequently the full coefficient of $H_k^j$ in
$w_{\alpha-e_i+e_L}$ belongs to this same span.

Now take multidegree $\alpha+e_L$ in $\delta w=0$ and extract the
coefficient of $H_k^j$ in the new component. The contribution from
$w_\alpha$ is $w_\alpha$ itself. Each other contribution multiplies
one of the preceding coefficients by one letter. Thus $w_\alpha$
lies in the span of words with at least $D-1$ letters of color $j$.

This holds for every color. Two of these spans intersect trivially.
Indeed each active factor separates into the flat summands of each
pure color and the remaining mixed summands by regularity. If all
active factors are pure, their colors and degrees give unique counts
and $2(D-1)>D$. If there is a mixed factor, a word with all but one
letter of color $j$ has every other active factor purely of color
$j$. At least one such other factor is present. This again determines
$j$. The contradiction proves the required incidence.

### Counting the tuples

Start with one site per active component, at most $D$ sites. Reveal
the rest of these components along short circuits. For a site in
any unrevealed component use the mixed concurrence just proved.
It introduces at most two new sites. The binary indicator of any
used color is affine on that circuit by regularity. The other $D$
sites are independent and determine this nonconstant affine
functional, forcing the last site onto a hyperplane. Grow the
newly reached components along short circuits and repeat.
Each step adds at most $D-1$ sites and costs a factor $\rho$.
There are only boundedly many patterns, proving (4).

## Summing the costs

Normalize the column sum temporarily by $p^t$. By first nonvanishing
degree, regular differences contribute at most a constant times
$$
 p^{-D/2}+p^{-(D-1)/2}\rho^a+
     \sum_{q=2}^{D-2} p^{-q/2}\rho^{\lceil(N-q)/2\rceil}.
$$
The bounds on tuple proportions were uniform over the differences.
For the exceptional differences charge an additional $O(1/p)$ since
their count is bounded for each tuple by $O(p^{t-2})$. Without
regularity we still have (2), so this contribution is
$$
 O\left(p^{-(D+1)/2}+
     \sum_{q=1}^{D-2} p^{-1-q/2}\rho^{\lceil(N-q)/2\rceil}\right).
$$
Each summand in the two sums is at most $p^{-1}\rho^{r-1}$ since
$p\rho\ge1$. For the top obstruction the [covering comparison](../../../ArkLib/Research/ProximityGap/Frontier/PaleyProjectionContraction.lean)
is $a(D-2)\ge r-1$. For $D=3$ or $a=1$ this follows immediately.
Otherwise add $a(D-1)\ge2r-D$ and $a(D-3)\ge D-2$.
Splitting at $\rho=p^{-(D-2)/(2(r-1))}$ now gives
$$
         p^{-(D-1)/2}\rho^a\le p^{-D/2}+p^{-1}\rho^{r-1}.
$$
Restore $p^t$ and the repeated-site error to obtain (1).

The same proof works for $j$ independent projections with monic
squarefree polynomial labels of fixed degrees $t_i\ge2$, total degree
$b=\sum_i t_i$. In the notation of the
[mixed moment proof](paley-mixed-projections.md#one-and-two-parameter-averages)
the resulting bound is
$$
 \mathbb E_{v_1,\ldots,v_j}\sum_{P_i\in\mathcal P_{t_i}}
 \left|\mathbb E_X\prod_{i=1}^j\chi(P_i(f_{v_i}))\right|^{2r}
 \ll p^{b-jD/2}+p^{b-j}\rho^{r-1}+p^b m^{-r}.                       \tag{6}
$$
Indeed, the [centered-root argument](paley-mixed-projections.md#complete-polynomials-including-nonsplit-ones)
applies to each circuit and each experiment. All the necessary
patterns in (2) and (4) concern the sites alone. For each tuple,
the normalized complete sum in **each** experiment is bounded by
a constant times the sum of $p^{-D/2}$ and the preceding powers of
$p$ times indicators of the corresponding patterns. The independent
complete sums multiply. Bound the $j$-th power of this finite sum by
a constant times the sum of the $j$-th powers. Thus each pattern
probability is paid once and the same absorption applies with $p^j$
in place of $p$.

## A refinement for small line concentration

Write $\rho_j$ for the largest mass of an affine $j$-flat of the
source. In (2) one may use $\rho_q$ in place of $\rho$, since the
last site lies in the affine span of at most $q+1$ points.
For regular differences and $2\le q\le D-1$ the proof of (4) gives
the additional bound
$$
            O\left(\rho_{q-1}^{\lceil(N-q-1)/q\rceil}\right)        \tag{7}
$$
on the proportion admitting $\mathcal H^q\ne0$. Indeed, replace $D$
in the short-circuit argument by $q+1$ while keeping the ambient
space unchanged. Components are now built using circuits of size
at most $q+1$, and the multiplication map is an isomorphism through
degree $q$. The argument for $w$ uses only localizations of rank
at most $q+1$. Each short circuit forces its last site into an
affine flat of dimension at most $q-1$. In a mixed circuit of size
$q+2$, the other $q+1$ sites span an affine $q$-flat containing the
last site. On this flat their binary assignment determines an affine
functional. The required value restricts the last site to an affine
$(q-1)$-flat, or is impossible for a constant assignment on the
other sites. The initial $q+1$ sites and steps of at most $q$ fresh
sites then give (7).

In particular if $D\ge4$, $r\ge\max(D,6)$ then
$$
 \mathbb E_v V_{r,t}(v)
 \ll p^{t-D/2}+p^{t-1}(\rho_1^{r-1}+\rho^r)+p^t m^{-r}.             \tag{8}
$$
Use (7) for $q=2$. For $3\le q\le D-2$,
$(D-2)(r-\lfloor q/2\rfloor)\ge(D-q)r$ since
$\lfloor q/2\rfloor\le q-2$ and $r\ge D$. At $q=D-1$ we have
$a(D-2)\ge r$. For $D\ge6$ add $a(D-1)\ge2r-D$ and
$a(D-3)\ge D$, since $a\ge2$. For $D=4,5$ the same conclusion
follows directly from $a=\lceil(2r-D)/(D-1)\rceil$ for $r\ge6$.
Split at $\rho=p^{-(D-2)/(2r)}$ to absorb these terms. For exceptional
differences (2) and $p\rho\ge1$ give
$p^{-1-q/2}\rho^{r-\lfloor q/2\rfloor}\le p^{-1}\rho^r$.
This proves (8). In particular the concentration cost drops to
$O(p^{t-1}\rho^r)$ when $\rho_1\le\rho^{r/(r-1)}$.

## Why a concentration term is needed

For fixed $0<\gamma<(D-2)/(2r)$ take $L=\lfloor p^\gamma\rfloor$,
and take $Z$ to be $L$ points on the moment curve in $d-1$ variables.
Use $X=\mathbb F_p\times Z$, $g=0$. Then $m=pL$ and
$1/L\le\rho\le(d-1)/L$ since a hyperplane either fixes the first
coordinate for each point of $Z$ or cuts out a polynomial of degree
at most $d-1$ on its parameter. With probability $1/p$ the first
coefficient of $v$ vanishes. Then the projected measure $\mu$ has
support size at most $L$.

For any probability measure on the field, let $Q=\sum_u\mu(u)^2$.
Quadratic character orthogonality gives
$$
 \mathbb E_{y\ne z}
   \left|\sum_u\mu(u)\chi(u-y)\chi(u-z)\right|^2
   =\frac{p-2}p Q-\frac{p-3}{p(p-1)}(1-Q).
$$
In the unnormalized expansion equal values contribute $(p-1)(p-2)$.
Unequal values contribute $(-1)^2-(p-2)$. On the event above
$Q\ge1/L$, so Jensen gives $\mathbb E_v V_{r,2}\gg pL^{-r}$.
Both $p^{2-D/2}$ and $p^2 m^{-r}$ are smaller by a power of $p$.
Thus discarding the concentration cost in (1) is impossible.
There remains a factor of order $L$ between the example and
the concentration term, and the identity projection remains
uncontrolled.

The probe compares the dimensions obtained from independent words
modulo concurrent erasures with a separate flat recursion. It
computes the ranks of multiplication by the cover class in ten
examples, including collinear rows. For six collinear sites in
dimension three at $p=7$ with two levels and zero offset the
degree-two cohomology has dimension $29$. The probe also checks
the collision identity for nine projected measures.
