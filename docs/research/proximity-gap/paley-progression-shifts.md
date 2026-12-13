# Signed cancellation after a nonzero rank-one shift

Consider the first progression in the [square cover](paley-square-cover.md).
The quadratic character is constant along each of its translates
by **multiplication**. What happens if one also adds a field
element? Below the additive displacement can be chosen separately
for each row and column in the form $a_u b_v$. We get a power
saving even when the two lists of factors are chosen after seeing
the labels and generator.

The [averaging step](#removing-the-restriction-for-the-shifted-sum)
also gives a power saving on the full arbitrary parent sets.
The proof counts paths whose vertices are ordered pairs of rows
or ordered pairs of columns. A short path has two projections
onto the original grid. Keeping all labels on the two projections
distinct lets the endpoints determine the intervening edges up
to bounded ambiguity.

## Estimate

Fix $0<\epsilon\le1$, $0<\eta<1$. For sufficiently small fixed
$\beta>0$, from any two parent sets in $\mathbb F_p$ of size
at least $p^\epsilon$ we can select disjoint $m$-sets $U,V$,
$m=\lceil p^\beta\rceil$, preserving the absolute normalized
Paley sum up to a power error. Write $L=(p-1)/2$, let $g$
generate the squares and take $\sqrt p/2\le H\le2\sqrt p$
integral. For all but a power-small fraction of the generators
we have, simultaneously for every nonprincipal multiplicative
character $\psi$ extended by zero, real $\theta$ and nonzero
$a_u,b_v\in\mathbb F_p$,
$$
 \frac1{m^2}\sum_{u,v}
 \left|\frac1H\sum_{i=0}^{H-1} \mathrm e(i\theta)
                 \psi\big(g^i(u-v)+a_u b_v\big)\right|
                              \ll_{\epsilon,\eta,\beta} m^{-1+\eta}.  \tag{1}
$$
Here $\mathrm e(t)=\exp(2\pi\mathrm i t)$. All lengths in
the indicated interval work on the same event. The same holds
for progressions starting at any exponent, by dividing out
the common nonzero factor. For any fixed unit step modulo $L$
we can use $g$ raised to that step, which is again a uniform
generator. Thus the estimate can also hold for two prescribed
progressions simultaneously when both steps are units.

## Excluding a short interval of ratios

Choose an integer $k>4/\eta$. We require that for any integer
array $n_{uv}$ with $0<\sum |n_{uv}|\le 4k$,
$$
          \prod_{u,v}(u-v)^{n_{uv}}\notin
                  \{g^j:|j|\le 20k\sqrt p\}.                         \tag{2}
$$
First exclude equalities to one. In the unspecialized variables
the linear forms for distinct directed edges are nonassociate
irreducibles. Clearing denominators gives a nonzero polynomial
of degree at most $4k$. There are $O_k(m^{8k})$ choices. The
[sampling root bound](paley-product-fibers.md#cost-of-the-stronger-selection)
bounds total failure by $O_k(m^{8k}/(p^\epsilon-m))$.
As usual the sides intersect with probability at most
$m^2 p^{-\epsilon}$. Taking $\beta<\epsilon/(32k)$ and
conditioning on success gives the required choice of labels.

For any fixed square of order $q>1$, its exponent relative
to a uniform generator is uniform on $(L/q)(\mathbb Z/q)^\times$.
Indeed reduction of units modulo $L$ to units modulo $q$ is
surjective by the Chinese remainder theorem. The chance that
its exponent has a representative of size at most $A<L/2$
is at most
$$
       2\lfloor Aq/L\rfloor/\varphi(q)\le (A/L)p^{o(1)} .
$$
For the last bound use the product formula for $q/\varphi(q)$.
For any fixed $\delta>0$, the factor $(1-1/\ell)^{-1}$ is
at most $\ell^\delta$ for all sufficiently large primes $\ell$.
The finitely many smaller primes cost a constant. Nonsquares
never occur. The union bound over the same arrays proves (2)
outside probability $O_k(m^{8k}p^{-1/2+o(1)})$.

## Counting close pairs with arbitrary scalings

Put $x_{uv}=-a_u b_v/(u-v)$. Call two values close if their
ratio is $g^j$ for $|j|\le H$. Let $E$ count ordered pairs of
edges with close values, including the diagonal. We claim
$$
                         E\ll_k m^{2+2/k}.                            \tag{3}
$$

We use the elementary fact that a loopless graph on $n$ vertices
of girth greater than $2k$ has $O_k(n^{1+1/k})$ edges. Parallel
edges count as a two-cycle. If the average degree is large,
prune vertices of degree below half that average. A nonempty
subgraph remains. From a fixed vertex nonbacktracking walks of
length $k$ have different endpoints, since a repeat or two
such walks ending together give a short cycle. This bounds the
minimum degree by $1+n^{1/k}$.

**Local concentration.** For any nonzero center $x$, the edges
with values close to $x$ form a bipartite graph of girth greater
than $2k$. A shorter cycle would give an alternating product
in which the scalars and center cancel, leaving a forbidden
nontrivial product in (2). Thus every such neighborhood has
$O_k(m^{1+1/k})$ edges.

**Repeated coordinates.** In each row take a maximal matching
of close pairs of distinct columns. Superpose these matchings
on the $m$ columns, remembering the row of each matched pair.
This graph too has girth greater than $2k$. Indeed orient a
short cycle and multiply the ratios of the matched values
along it. Row factors cancel in each ratio, and column factors
telescope around the cycle. No original edge occurs twice,
because within each row the selected column pairs are disjoint.
This again contradicts (2).

It follows that only $O_k(m^{1+1/k})$ original edges have a
distinct close partner in their row. The matched endpoints
satisfy this estimate. Every unmatched nonisolated vertex of
the row's comparison graph meets a matched endpoint. Each
matched endpoint has at most two unmatched neighbors, since
their exponents relative to it are in $[-H,H]$ and pairwise
more than $H$ apart. The same proof applies to columns.

Remove all these edges. By local concentration the pairs
touching them contribute $O_k(m^{2+2/k})$ to $E$. Also set
aside the $m^2$ diagonal pairs.

**Two projections.** Form a bipartite graph with ordered pairs
of distinct rows on one side and ordered pairs of distinct
columns on the other. Join $(u,u')$ to $(v,v')$ when both
original edges $(u,v),(u',v')$ remain and their values are
close. This counts all the ordered pairs still to be bounded.

At each vertex, fixing either coordinate of a neighboring
vertex leaves at most two choices for the other coordinate.
Indeed the corresponding values lie within $H$ powers of a
fixed value, and the remaining entries in any given row or
column are pairwise nonclose. The same two-interval argument
as above applies.

If there are more than $C_k m^{2+2/k}$ edges, pruning gives
minimum degree at least $(C_k/2)m^{2/k}$ in a nonempty subgraph.
Start at a fixed row pair. At each step avoid every individual
label previously used in either projection. This discards
$O(k)$ choices by the preceding bound. Thus for large enough
$C_k$ there are more than $(2k)! m^2$ walks of length $k$,
with at most $m^2$ endpoints.

For each walk take the product of the ratios of its two
projected values, with alternating exponents $+1,-1,\ldots$.
The internal vertex factors cancel. For two walks with the
same start and end, dividing their products also cancels the
two endpoint factors. The result is a product of the original
differences with total absolute exponent at most $4k$, and
is a power of $g$ with exponent of magnitude at most $2kH$.
By (2) all its net exponents vanish. Thus the endpoints
determine the signed array of original edges of a walk.

Within one walk the $2k$ original edges are distinct. Indeed
each of the two projections has no repeated vertex and the
two projections are disjoint. Therefore that array determines
the set of all $2k$ edges. Ordering them into the two paths
takes at most $(2k)!$ choices, each determining the walk.
This contradicts the count, proving (3).

## Completing the interval

Write
$$
              W(x)=\sum_{i=0}^{H-1}\mathrm e(i\theta)\psi(g^i-x).
$$
It suffices to bound $\sum_{u,v}|W(x_{uv})|$ since the omitted
factor $\psi(u-v)$ has modulus one. For each $0\le j<H$,
shifting both the interval and the argument gives
$$
 |W(x)|=\left|\sum_{i=j}^{j+H-1}\mathrm e(i\theta)
                                      \psi(g^i-g^j x)\right|.
$$
Complete the indicator of $[j,j+H)$ by Fourier expansion on
the cyclic group of order $2H$. Its normalized coefficients
have absolute values $w_\ell$ independent of $j$ and
$\sum_\ell w_\ell=O(\log(2H))$. This follows by summing
the geometric series and bounding the nonconstant coefficients
by $O(1/\min(\ell,2H-\ell))$.

Let $r(z)$ count triples $(u,v,j)$ with $z=g^j x_{uv}$.
Then $\sum_z r(z)^2\le HE$, since the two values must be
close and each choice of the first exponent leaves at most
one second exponent. For each real $\alpha$, let
$$
           V_\alpha(z)=\sum_{i=0}^{2H-1}\mathrm e(i\alpha)\psi(g^i-z).
$$
The $2H$ powers are distinct for large $p$. For distinct
$A,B$ the sum over $z$ of
$\psi(A-z)\overline{\psi(B-z)}$ is $-1$ by the fractional
linear substitution, and on the diagonal it is $p-1$.
Consequently
$$
 \sum_z|V_\alpha(z)|^2
 =2Hp-\left|\sum_{i=0}^{2H-1}\mathrm e(i\alpha)\right|^2
 \le 2Hp.
$$
Average the shifted identity over $j$, use the triangle
inequality on the completed frequencies and apply
Cauchy–Schwarz at each frequency. This gives
$$
 \sum_{u,v}|W(x_{uv})|
 \le H^{-1}\sum_\ell w_\ell\sum_z r(z)|V_{\theta+\ell/(2H)}(z)|
 \ll \log(2H)\sqrt{pE}.
$$
Divide by $Hm^2$ and use (3) to obtain
$O_k(m^{-1+1/k}\log p)$, which implies (1).


## Removing the restriction for the shifted sum

The absolute values in (1) are inside the edge average. This
lets us transfer a power saving to the **full arbitrary parent
sets**, even with adaptive factors. For a given $g$, let $J_g(A,B)$
be the supremum of the left side of (1) over all the indicated
parameters, with $m^2$ replaced by $|A||B|$ and the factors
defined on the parents.

For independent uniform $m$-subsets $U\subseteq A,V\subseteq B$,
$
             J_g(A,B)\le\mathbb E_{U,V} J_g(U,V).
$
Indeed, fix the parameters on the parents, sample and restrict
the same parameters to the sample. Each ordered edge has the
same inclusion probability. Take the supremum after the inequality.
On intersecting or otherwise exceptional samples use the bound
one, which also handles any diagonal on the parents.
By the two failure estimates above and (1),
$
 \mathbb E_g J_g(A,B)
 \ll m^{-1+\eta}+m^2p^{-\epsilon}
      +m^{8k}\left(p^{-\epsilon}+p^{-1/2+o(1)}\right).
$
For example, take $\eta=1/2$, $k=9$ and $\beta=\epsilon/300$.
For large $p$ this is $O_\epsilon(p^{-\epsilon/600})$.
By Markov, for each pair of arbitrary parent sets of sizes at
least $p^\epsilon$, outside a fraction $O_\epsilon(p^{-\epsilon/1200})$
of generators **all** the shifted tests have normalized average
absolute value at most $p^{-\epsilon/1200}$. The exceptional set
of generators can depend on the parents.

## A stronger exponent on the full sets

We can bypass the small restriction for this application.
Take arbitrary parents $A,B$ of sizes $m,n\ge p^\epsilon$,
which can overlap. Fix an order $t\mid(p-1)$ with
$t\ge p^{1/2+\sigma}$, for fixed $\sigma>0$. Sample $g$
uniformly among elements of order $t$. For any fixed
$$
              0<\delta<\min(\epsilon/2,\sigma/5),
$$
outside a fraction $O(p^{-\delta})$ of choices we have
$J_g(A,B)\le p^{-\delta}$ simultaneously for all tests.
For generators of the squares one can take **any**
$\delta<\min(\epsilon/2,1/10)$ by choosing $\sigma$ just
below $1/2$.

Ignore the diagonal, of normalized mass at most $p^{-\epsilon}$.
Let $C_g$ be the fraction of ordered choices of two rows
and two columns, out of $m^2n^2$, with all labels distinct and
$$
   \frac{(u-v)(u'-v')}{(u-v')(u'-v)}
                  \in \{g^j:|j|\le4\sqrt p\}.
$$
The cross-ratio is never one on distinct labels.
The generator argument for (2), with $t$ in place of $L$,
gives $\mathbb E_g C_g\le p^{-\sigma+o(1)}$.

For any fixed parameters let $\ell_{uu'}$ count columns where
the two values $x_{uv},x_{u'v}$ are defined and close. For
distinct rows, any two such distinct columns give a quadruple
counted by $C_g$. The vertex scalars cancel and the two exponents
differ by at most $2H$. Therefore
$$
 \sum_{u\ne u'}\ell_{uu'}(\ell_{uu'}-1)\le m^2n^2 C_g .
$$
Using $\ell\le1+\sqrt{\ell(\ell-1)}$ and Cauchy–Schwarz, the
mean over columns of the close-pair count within that column,
divided by $m^2$, is at most
$$
       \frac{\sum_{u,u'}\ell_{uu'}}{m^2 n}
              \le \frac1m+\frac1n+\sqrt{C_g}.
$$
Apply the interval completion estimate separately in each
column, then use Cauchy–Schwarz over columns. This is valid
since $2H<t$ for large $p$. Uniformly over the parameters,
$$
 J_g(A,B)\ll\log p\, (p^{-\epsilon/2}+ C_g^{1/4}).
$$
Markov gives $C_g\le p^{-\sigma+\delta+o(1)}$ outside a
fraction $O(p^{-\delta})$. This proves the stated exponents.
The argument also allows a different common frequency in each
column. The example with zero shift still applies for a generator
of the squares.

## A signed count and its exceptional parameter

Fix the quadratic character and take $\theta=0$. The estimate
holds even after applying arbitrary bounded edge weights outside
the progression sum. In particular, for every fixed nonzero
$a_u,b_v$ chosen after selection, the average absolute sign
imbalance over the shifted progressions is $O(m^{-1+\eta})$.
Allowing a zero factor everywhere makes the left side of (1)
exactly one.

Here is the corresponding intersection calculation. Write
$D=U-V$, $M=m^2$ and $b=M^{-1}\sum_{d\in D}\chi(d)$.
The differences are distinct by (2). Let $H=\lceil\sqrt L\rceil$,
$c=\lceil L/H\rceil$ and let $N_R(h)$ count labeled solutions
to
$$
                 g^i(u-v)+R_{uv}=g^{h+Hj}d',
 \qquad 0\le i<H,\quad 0\le j<c,\quad d'\in D .
$$
For $h$ uniform modulo $L$, a nonzero left side $z$ contributes
$cM(1+b\chi(z))/(p-1)$ in expectation, by averaging over its
quadratic coset. At most one exponent per edge gives zero.
Consequently
$$
 \begin{aligned}
 \mathbb E_h N_R(h) &=\tfrac12 M^2
          \big(1+O(|b|m^{-1+\eta}+p^{-1/2})\big)
                  &&(R_{uv}=a_u b_v,\ a_u b_v\ne0),\\
 \mathbb E_h N_0(h) &=\frac{Hc}{p-1}M^2(1+b^2).
 \end{aligned}
$$
The unperturbed excess survives exactly at the parameter
excluded in (1). A one-sided comparison controlling that
excess by a power error would be sufficient. At present the
proof of (1) uses only short multiplicative relations and
there is a precise obstruction to such a comparison by this
method alone.

Choose a fixed nonsquare $\nu$ and replace $u-v$ by either
$u-v$ or $\nu(u-v)$ to make each entry a square. We can impose
(2) for these entries as well during selection. In the initial
polynomial test allow the finitely many factors $\nu^j$ for
$|j|\le4k$ on the right, which does not affect nonvanishing.
The generator count is unchanged up to a constant. The entire
proof of (1) goes through for this array, with $b=1$ in the
unperturbed formula. This construction changes individual edges
and does not give a biased uncorrected rectangle.


## Short blocks of shifts and a lower bound at zero

The average over all $h$ can be localized. Let $J$ be any
$H$ consecutive exponents modulo $L$, with $H=\lceil\sqrt L\rceil$
and $c=\lceil L/H\rceil$ as above. Under (2), simultaneously
for all such blocks and nonzero rank-one shifts, we have
$$
 \frac{1}{M^2}\mathbb E_{h\in J}
       [N_0(h)-N_R(h)]
   =\frac{b^2}{2}
       +O\left(|b|m^{-1+\eta}+M^{-1}+p^{-1/2}\right).                 \tag{4}
$$
Indeed $h+Hj$ runs once through all exponents with a repeated
interval of length less than $H$. For a fixed nonzero left
side $z$, at most one $d'$ can give $z/d'$ in that repeated
interval. Otherwise the ratio of two distinct differences
is within $H$ powers of one, contradicting (2). The ordinary
part counts $M(1+b\chi(z))/2$ matching differences. The
extra terms cost at most $HM$ before division by $H$.
Zero left sides cost $O(M^2/H)$ after averaging. Use (1) to
obtain (4).

**A genuine limitation on the scale of a comparison.** For any
fixed $k$ as above, take $\beta<1/(32k)$ and $m=\lceil p^\beta\rceil$.
There are disjoint $m$-sets satisfying (2) for almost every
generator, for which
$$
                    b\sim\frac12\sqrt{\frac{\log p}{m}}.
$$
Here the entries really are differences. In particular for
$\eta<1/2$ the normalized gap in (4) is asymptotic to
$(\log p)/(8m)$ on **every** block and for **every** nonzero
rank-one shift. The shifted bound cannot simply be carried to
zero with the same exponent.

To construct them let $t$ be the integer of the same parity
as $m$ nearest $\frac12\sqrt{m\log p}$. For uniform $U$ of
size $m$ and any fixed column $v$, condition on $v\notin U$.
The population contains equally many positive and negative
signs. The probability of column sum $t$ is
$$
 \frac{\binom{L}{(m+t)/2}\binom{L}{(m-t)/2}}{\binom{2L}m}
 =(1+O(m^2/p))2^{-m}\binom m{(m+t)/2}
 =m^{-1/2}p^{-1/8+o(1)} .
$$
The first estimate follows by expanding the falling factorials.
For the second, Stirling's formula gives a logarithm
$-\frac12\log m-t^2/(2m)+O(1+t^4/m^3)$.
Averaging over $U$ therefore supplies a fixed $U$ with at
least $p^{3/4}$ outside columns having exactly that sum.

Choose $V$ uniformly among the $m$-subsets of those columns.
The original polynomial exclusion works with $U$ held fixed.
The polynomials $u-Y_j$ for distinct pairs $(u,j)$ are still
nonassociate linear factors, so the failure probability is
$O_k(m^{8k}/(p^{3/4}-m))=o(1)$. Choose a successful $V$ and
apply the generator argument unchanged. The mean is exactly
$t/m$, proving the example.

This leaves open a weaker comparison with an arbitrary fixed
power saving. In fact a normalized upper bound $O(m^{-\delta})$
for the left side of (4) for just **one** block and one allowed
shift per selected rectangle would imply a power saving on $b$.
The example shows why the scale of that bound matters.

All estimates here are written mathematics. The Lean checks
in the square-cover note concern the finite intersection test.
