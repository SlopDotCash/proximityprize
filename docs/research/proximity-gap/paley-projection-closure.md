# A sharper concentration term for Paley projections

Let $p$ be an odd prime, $X\subseteq\mathbb F_p^d$ nonempty of size
$m$, $D=d+1\ge3$, $N=2r>D$, $t\ge2$. Keep $d,r,t$ fixed.
Write $\rho_j$ for the largest proportion of $X$ on an affine
$j$-flat and $\rho=\rho_{D-2}$ for the largest hyperplane mass.
For a prescribed $g:X\to\mathbb F_p$ and uniform $v\in\mathbb F_p^d$
put
$$
 V_{r,t}(v)=\sum_{y_1,\ldots,y_t\ {\rm distinct}}
  \left|\mathbb E_{x\in X}\prod_j\chi(g(x)+v\cdot x-y_j)\right|^{2r}.
$$

**Claim.** If $r\ge D-2$, then
$$
 \boxed{\displaystyle
 \mathbb E_v V_{r,t}(v)\ll_{d,r,t}
       p^{t-D/2}+p^{t-1}\rho^r+p^t m^{-r}.}                         \tag{1}
$$
This gains one power of $\rho$ in the middle term of the
[contraction estimate](paley-projection-contraction.md).
For example in dimension three, $m\ge p^\epsilon$ and
$\rho\le p^{-\tau}$ now suffice for bounded average with two
columns at $r\ge\max(3,2/\epsilon,1/\tau)$.
The [line times a moment curve](paley-projection-contraction.md#why-a-concentration-term-is-needed)
shows why the middle term is needed for two columns.

The proof is written. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyProjectionClosure.lean)
checks the abstract two-pass argument under the stated preservation
and vanishing hypotheses, and the exponent comparisons. It does
not formalize the arrangement or incidence inputs. The
[rank probe](../../../scripts/probes/probe_paley_projection_closure.py)
checks the necessary closure condition in small arrangements.

## Setup from the earlier estimate

Use the [flat decomposition and local erasure](paley-projection-contraction.md#flat-summands-and-the-differential)
with the conventions recalled here. Expand on ordered distinct
tuples of sites $x_i$, normalized by $m^{-N}$, at total cost
$O(p^t m^{-r})$ by the [distinct-site inequality](paley-mixed-projections.md#keep-distinct-sites-in-the-expansion).
For $a_i=(x_i,1)$ and distinct levels $h_j=y_j-y_1$, consider
$$
              H_i^j:\quad a_i\cdot(v,c)=h_j-g(x_i).
$$
Use the geometric mod-two cohomology algebra of the complement.
Its differential $\delta$ multiplies by the sum of all letters,
one per hyperplane. Denote cohomology of this complex by
$\mathcal H^q$. In degree $q$ independent words of length $q$ span,
grouped in direct summands according to their intersection flats.
Each such summand is the top degree of the localization consisting
of the hyperplanes through that flat.

If $q$ is the first nonvanishing degree, capped at $D$, the normalized
complete sum over $v,c$ is $O(p^{-q/2})$ by the
[double cover argument](paley-paired-arrangement.md#from-the-double-cover-to-a-trace).
For each tuple, apart from $O(p^{t-2})$ choices of the $t-1$ free
levels, every concurrent circuit has coefficient sum zero in each
color separately. Here a circuit is a minimal dependence of normals,
and the color is the level. Indeed otherwise concurrence imposes a
nontrivial affine equation on the levels. Call the remaining levels
regular. In particular a concurrent circuit has no singleton color.
As in the earlier estimate this separates monochromatic flat summands
from mixed ones and gives $\mathcal H^1=0$ for regular levels.

## A generating set for every regular obstruction

Fix $2\le q<D$. Form a hypergraph on the sites using two types of edges.

* Use every circuit of size at most $q+1$.
* Use a circuit of size $q+2$ if there is a nonconstant affine
  function taking just the values zero and one on its sites.

A set is closed if it contains every edge missing at most two
members from the set. Write $\operatorname{cl}(I)$ for the smallest
closed superset of $I$. A mixed concurrent circuit of size $q+2$
is an edge, since the indicator of any used color is orthogonal to
the unique relation on its normals.

**Generating set lemma.** If $\mathcal H^q\ne0$ at regular levels,
some $q$ independent sites have closure equal to all $N$ sites.

For closed $S$, write $\pi_S$ for restriction to the flat summands
generated inside $S$. This is unambiguous through degree $q$, and
also on mixed summands in degree $q+1$. Indeed any extra hyperplane
through the intersection of a basis gives a short circuit, except
possibly a circuit using the whole mixed basis and the extra
letter. In that last case it is a mixed concurrent circuit of
size $q+2$. Thus all letters through the indicated flat have sites
in $S$. In particular if $u$ is a degree-$q$ cocycle, every mixed
component of $\delta_S\pi_Su$ vanishes, using the differential
inside $S$.

For $E=H_k^j$ use the erasure $h_E$ on the summands where $E$ is
a coloop, meaning that its normal is independent of the other
normals through the flat. It deletes that letter there and is zero
elsewhere. Write $P_k^j=1+\delta h_E+h_E\delta$. This preserves
the class of any cocycle.

### Three local properties

1. If $k\in S$, a zero restriction stays zero under $P_k^j$.
   Erasing a letter inside $S$ cannot remove an outside site.
2. If $k\notin S$, $\pi_S P_k^j u$ is purely of color $j$.
   On an independent word in $S$, adjoining $E$ preserves
   independence by closure. When the result is mixed, $E$ is a
   coloop. Otherwise some further letter would supply a circuit
   through $k$ with at most two outside sites, short or using the
   entire mixed basis. Thus erasing after adjoining $E$ cancels
   the original word in characteristic two, except possibly for
   a word purely of color $j$. For a word containing $E$ and
   otherwise inside $S$, deletion followed by insertion of an
   inside letter cancels insertion followed by deletion whenever
   the output is mixed or purely of a different color. This uses
   the same coloop argument on the extended output. A dependent
   output is zero on both sides. No other words contribute.
3. If $S$ has rank greater than $q$, a purely one-color restriction
   of a cocycle vanishes. Suppose a nonzero component is supported
   at a flat $G$ of codimension $q$ in color one. Choose a site in
   $S$ independent of its normals, take its color-two hyperplane
   $E$, and put $F=G\cap E$. Every color-one hyperplane through $F$
   contains $G$. Otherwise its normal uses $E$ with nonzero
   coefficient, giving a concurrent circuit with a singleton color.
   Take the deletion–restriction residue along $E$ in the $F$
   component of $\delta_S\pi_Su$. Only the term from $G$ multiplied
   by $E$ can contribute. Its residue is nonzero. Indeed restricting
   the localization of $G$ to the transverse $E$ preserves its
   central normal configuration, and adjoining more restricted
   hyperplanes preserves injectivity by deletion–restriction.
   But the $F$ component is mixed and must vanish.

### Two passes

Suppose every independent $q$-site set has proper closure. Apply
$P_k^1$ successively at all sites to a cocycle in a nonzero class.
For each proper closed set of rank greater than $q$ the first
outside operation kills its restriction by properties 2 and 3.
Every further operation keeps it zero.

Now fix a proper closed $S$ of rank $q$, take any outside $k$ and
write $v=P_k^1u$ for a cocycle $u$ already satisfying these
higher-rank vanishings. Its restriction is purely of color one.
If $\ell\ne k$ is also outside $S$, then $\pi_S h_{H_\ell^2}v=0$.
Indeed a contributing summand would have a basis $J$ on $\ell$
in color two and $q-1$ sites in $S$. Its closure $R$ is proper.
If $R$ has rank greater than $q$ this component is zero. If it
has rank $q$, it cannot contain $k$, since then a short circuit
on $J\cup\{k\}$ would force $k$ into $S$. Thus $\pi_R v$ is purely
of color one by property 2, also impossible for the proposed coloop.
It follows that $\pi_S P_\ell^2 v=\pi_S v$, since $v$ is a cocycle.
The left side is purely of color two, so both sides vanish.
If $k$ is the sole outside site it is independent of $S$ and
the cancellation in property 2 holds even on the pure words.

A second pass of $P_k^1$ therefore kills all restrictions to proper
closed sets of rank $q$ as well. Every degree-$q$ summand is supported
in the closure of one of its bases. The resulting cocycle is zero,
contrary to preservation of its class.

### Counting

Start from the $q$ generators. Each step adds at most two sites.
A short circuit forces its last site into a $(q-1)$-flat or smaller.
In the other case the first $q+1$ sites span a $q$-flat on which
their binary assignment determines the affine function. Its last
prescribed value costs a $(q-1)$-flat, or is impossible. Counting
the boundedly many orders and assignments gives
$$
 \Pr(\mathcal H^q\ne0\text{ for some regular levels})
   \ll \rho_{q-1}^{\lceil(N-q)/2\rceil}
   =\rho_{q-1}^{r-\lfloor q/2\rfloor}.                              \tag{2}
$$
Here and below probabilities of distinct tuples use the original
$m^N$ denominator. The converse fails. For example three
collinear sites and an independent fourth site admit a generating
pair, but the two components have zero total cohomology in degree
two by the mixed-pair test on the triple and the tensor formula.

## Degree two and parallel pairs

For degree two we need more than (2). We will show that the
probability there is
$$
            O\left(\rho^r+p^{-(D-2)/2}+m^{-r(D-2)/D}\right).          \tag{3}
$$
First we describe the extra constraint, then count the configurations.

### Obtaining two parallel edges

Take the components of the hypergraph of collinear triples. If
there is one component, grow it from one site. Every collinear
triple used introduces at most two new sites and costs one
factor $\rho$, so the probability is $O(\rho^r)$.

Otherwise let $B$ be the tensor product over the components of
their arrangement algebras. As in the
[short dependency argument](paley-projection-contraction.md#separating-short-dependencies),
the multiplication map to the full algebra is an isomorphism
through degree two. Every factor has zero degree-zero cohomology,
and every nonsingleton factor has at least three sites and zero
degree-one cohomology. Thus $H^2(B,\delta)=0$ by the tensor
formula. A degree-two obstruction gives a lift $u$ with
$$
                0\ne w=\delta u\in B^3,\qquad
                 w\mapsto0,\qquad\delta w=0.
$$

Some nonzero mixed component of $w$ crosses between factors.
Here are details. At a rank-three intersection use the central
boundary $\partial$ on its localization, a derivation sending
each letter to one. This follows by scaling about a common point
and taking the coefficient of the scaling parameter's Kummer
class in the pullback. It is injective in top degree since
$0=\partial(ez)=z+e\partial z$ for a local letter $e$ and
top-degree $z$. If all crossing terms were monochromatic, internal
mixed components would vanish separately. Indeed at a mixed flat
their boundaries lie in the independent internal degree-two
summands. The internal localization embeds into the full one by
deletion–restriction.

Now if $w$ were entirely monochromatic, any multidegree omitting
a factor would vanish by inserting a different color in the unused
factor in $\delta w=0$. This isolates the original term since
any other source word must already contain both colors before
insertion.
A multidegree using a nonsingleton factor in degree one vanishes
by multiplying by the sum of letters of another color there.
The mixed pairs in that factor are independent, giving an injective
map on its original pure degree-one space. Other factors retain the
original color and insertions elsewhere cannot produce that mixed
factor. The only remaining possibility is degree two in a nonsingleton
and degree one in a singleton. At a fixed intersection the singleton
letter is unique when present. Projecting the local boundary to the
internal degree-two summand recovers the coefficient, so it vanishes
as well. This contradicts $w\ne0$.

A mixed crossing term with three different colors cannot participate
in a relation, since an extra hyperplane through its flat would give
a short mixed circuit or a four-site circuit with a singleton color.
Thus we have two letters of one color and a third of another color.
The same-color pair and the third site are in different components
unless the pair itself crosses components. The three normals are
independent in either case.

### Coverage from the mixed term

Write the two colors as $a,b$. Let $L$ index the color-$a$
hyperplanes containing the rank-two flat of the same-color pair,
and let $k$ be the third site. The sites in $L$ lie on a physical
line and $k$ lies off it. Let $v_L$ be the corresponding pure
component of $u$ and $U_{ik}$ its coefficient at $e_i^a e_k^b$,
using $e_i^a$ for the indicated letter. The coefficient before
multiplication by $e_k^b$ is
$$
 W(L,k)=v_L+\left(\sum_{i\in L}e_i^a\right)
                   \left(\sum_{i\in L}U_{ik}e_i^a\right).
$$
Choose the nonzero mixed term just found, so $W(L,k)\ne0$.
This formula is the expansion of $\delta u$ at that component
in the tensor product. If the same-color pair crosses factors,
$L$ consists of just those two letters.

If there is no other sampled site on the parallel through $k$,
then $H_k^b$ is a coloop at the mixed intersection. Indeed any
circuit involving it would have to use a second color-$b$ letter
and a second color-$a$ letter. The two coefficient sums vanish,
so the two same-color edges must be parallel. Erasure at a coloop
would recover $W(L,k)$ from the zero image of $w$. It follows
that there is a parallel pair $ij\parallel kl$, $i,j\in L$.

For every other site $h$ off the physical line of $L$, at least
one of the following holds.

* The site $h$ has a distinct sampled mate in the direction of $ij$.
* There is a third sampled site on the line $kh$.
* There is a site $z$ and some $i'\in L$ with $kh\parallel i'z$.

Indeed, if the first fails then $W(L,h)=0$ by the same erasure
in the full arrangement. Subtract the two formulas. The vector of
$U_{ik}+U_{ih}$ cannot be constant on $L$, since the square of
the sum of its letters is zero. If the line $kh$ has only two
sampled sites, the opposite-color coefficient at $kh,i'$ is the
pure coefficient at $kh$ plus $U_{i'k}+U_{i'h}$. It is nonzero
for some $i'\in L$, giving the third alternative by erasure.
In this argument the erasure test only needs a nonzero displayed
coefficient in the expansion of $\delta u$, irrespective of which
components its sites belong to.

Each coverage step restricts the conditional proportion by a
factor at most $\rho$, introducing at most two fresh sites. With a known witness, the fresh site lies on a
specified line. Otherwise choose the site freely and constrain
its witness to a line. Reveal any additional sites on the two
initial lines first so that all of $L$ is known. The initial four
cost one factor $\rho$. With even one extra site the initial five
cost $\rho^2$, and the remaining coverage costs at least $r-2$
more factors. This suffices for (3).

Hence suppose the two lines contain only the four displayed sites.
At their mixed intersection the localization is a four-letter
circuit. Indeed the two same-color lines contain all possible
additional letters by regularity and the nonzero coefficient forces
the fourth letter to occur. The only top relation is the sum of
the four triple words, by taking the central boundary and using
independence of all pairs. Thus all four coefficients are nonzero
in the expansion. Coverage is available starting at each of the four
sites. The same statement applies to any subsequent nonzero mixed
configuration with two such lines.

### Changing direction in dimension at least three

Assume $d\ge3$ and some further site $h$ has no mate parallel
to the initial pair. Denote the plane of the four sites by $P$.
If $h\in P$, or any of its four coverage tests uses an old witness,
we have a hyperplane constraint on one new site. If two different
new witnesses are required, we have two constraints on three new
sites. In either case evenness of $N$ and the remaining two-site
coverage give at least $r$ factors of $\rho$ in total.

In the remaining case $h\notin P$ and the same fresh witness $z$
works for each initial site $x$. The equations say
$$
          z-y_x=\lambda_x(h-x),
$$
where $y_x=x$ for collinearity and otherwise $y_x$ is a member
of the opposite pair. Modulo the direction space of $P$ all
$\lambda_x$ are the same nonzero $\lambda$. Hence
$x\mapsto z-\lambda h+\lambda x$ permutes the four sites and
preserves their parallel direction. On the quotient by that
direction it permutes two distinct points, so $\lambda=1$ or
$-1$. For $\lambda=1$ the translation fixes both two-point sets
and is trivial in odd characteristic, forcing $z=h$. Thus
$\lambda=-1$ and the original four form a parallelogram with
center $c_*$, with $z=2c_*-h$. This applies to each site without
a mate in the initial direction, testing it against the original four sites.
Thus, outside the cases already counted, if there is any such
site the original four form a parallelogram and every site without
a directional mate has its prescribed reflection in the sample.

### Counting pairs in one direction

For a direction $u$ let $w_u$ be the probability that two uniform
sites of $X$ are distinct with difference in $u$. Then
$\sum w_u\le1$ and $w_u\le\rho$. Cauchy–Schwarz on each family
of parallel lines gives
$$
 \sum_u w_u^2\le m^{-3}\sum_{\ell: k_\ell\ge2} k_\ell^3
 \ll \rho^2+\frac{\log(2m)}m+\frac1p,\qquad k_\ell=|\ell\cap X|.    \tag{4}
$$
Indeed $\sum_{\ell\parallel u} k_\ell=m$, and the incidence
bound is [Lewko, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2)
over an arbitrary field. Project generically to a plane over an
infinite extension of characteristic $p$, preserving the finite
set of sites and their distinct determined lines. This is possible
by avoiding the finitely many degeneracy equations for pairs and
noncollinear triples. Up to occupancy $C(1+m/p)$ use the count of
ordered pairs on lines. Above that the number of lines with at
least $l$ hits is $O(m^2/l^3+m/l)$ by absorption in the incidence
bound. Sum dyadically up to $m\rho$.

For $d=2$ the initial two parallel edges cost $\sum w_u^2$.
All subsequent coverage costs $O(\rho^{r-2})$, whether or not
directions change. Equation (4) proves (3) since
$\log(2m)/m\ll m^{-2/3}$ and $1/p\le p^{-1/r}$.

For $d\ge3$ we also need the higher direction moment.
Write $M=m\rho$ and $H=M^{1/(d-1)}$. For the directions
$\mathcal U=\{u:w_u>8H/m\}$ we have
$$
                          \sum_{u\in\mathcal U}w_u\le4\rho.         \tag{5}
$$
Indeed join pairs of sites in these directions. The graph has
average degree $L=m\sum_{\mathcal U}w_u$. If $L>4M$, prune to
minimum degree at least $L/2$ and count walks of length $d-1$
from a surviving vertex, with independent successive directions.
At any step the preceding span excludes at most $M$ neighbors.
Thus there are at least $(L/4)^{d-1}$ walks. For fixed directions
the endpoint lies in a proper affine flat with at most $M$ sites,
and determines the steps uniquely by linear independence. This
gives $(L/4)^{d-1}\le|\mathcal U|^{d-1}M$, contradicting
$L>8|\mathcal U|H$.

Set $s=\min(m,p^{D/(2r)})$ and $\theta=s^{-(D-2)/D}$.
We claim $\sum w_u^r\ll\rho^r+\theta^r$. For the high directions
this follows from (5), and for the others (4) gives the bound
$$
 O\left((H/m)^{r-2}
       \left(\rho^2+\frac{\log(2m)}m+\frac1p\right)\right).
$$
Here $H/m\le\rho$ and $1/p\le\theta^2$ since $r\ge D-2$.
For the logarithmic term split at $\rho=\theta$. It suffices to
check that value by monotonicity below it and by dividing by
$\rho^r$ above it. Use
$H/m\le s^{-1+2/(D(D-2))}$ there. The required strict inequality
$$
           1+(r-2)\left(1-\frac2{D(D-2)}\right)>
                           \frac{r(D-2)}D
$$
has numerator $(2r-D-1)(D-3)+1$ after clearing denominators.
This absorbs the logarithm.

If every site has a directional mate and there are $2\le b\le r$
occupied lines, choose one pair per line, then
expose all remaining sites on their lines. The proportion is at most
a constant times $\rho^{2r-2b}\sum_u w_u^b$. Interpolation between
the first and $r$-th moments bounds this by
$O(\max(\rho,\theta)^{2r-2b+r(b-1)/(r-1)})$, which suffices since
the exponent is at least $r$. The one-line case costs
$O(\rho^{2r-2})$ by choosing the first two sites and is harmless.

Finally suppose some sites lack directional mates. Count the
$b\ge2$ lines containing at least two sites first, beginning with
the two initial pairs. Here the parallelogram determines the fourth
site after the first three, so the second pair costs $1/m$ in
place of $w_u$. The first pair fixes the direction. Once the
initial four are known, the center is fixed. Among the sites on
singleton lines let $s'$ be the number of pairs reflected to one
another. Every other singleton is prescribed by a reflection of a
site on a previously revealed line. Set $a=2r-2b-2s'$. The $a$
sites beyond the chosen pairs are either on known lines or already
prescribed by reflection. Thus the proportion is at most
$$
 O\left(\rho^a m^{-s'-1}\sum_u w_u^{b-1}\right).
$$
Put $A_*=\max(\rho,\theta)$. We have $m^{-1}\le A_*^{r/(r-1)}$
since $2r>D$. Interpolation as above bounds the display by
$O(A_*^{a+r(s'+b-1)/(r-1)})=O(A_*^{r+a(r-2)/(2(r-1))})$.
This proves (3).

## Summing by degree

Divide the desired estimate by $p^t$. Regular degree two contributes
(3) times $O(p^{-1})$. The extra term is absorbed because
$$
           p^{-1}m^{-r(D-2)/D}
        =(p^{-D/2})^{2/D}(m^{-r})^{1-2/D}.
$$
For $3\le q<D$ use (2). Each cost
$p^{-q/2}\rho^{r-\lfloor q/2\rfloor}$ is
$O(p^{-D/2}+p^{-1}\rho^r)$. Split at
$\rho=p^{-(D-2)/(2r)}$ and use
$(D-2)\lfloor q/2\rfloor\le(q-2)r$.
Exceptional differences cost an additional factor $p^{-1}$,
so the earlier [unconditional lower-degree estimate](paley-projection-contraction.md#lower-degrees)
gives $O(p^{-1-q/2}\rho^{r-\lfloor q/2\rfloor})$ for $1\le q\le D-2$,
at most $O(p^{-1}\rho^r)$ since $p\rho\ge1$. All higher degrees
there cost $O(p^{-D/2})$. This proves (1).

The result averages over projection coefficients independent of
the source. In particular it does not bound the character matrix
at the designated identity coefficient of a sparse rectangle.
