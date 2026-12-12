# What pairwise independence permits in a Paley comparison

An independent resampling can [lose all the original bias](paley-reciprocal-swap.md).
What happens if we keep the law of every pair of indices but let
the third depend on the other two? There is a sharp distinction here
even for comparisons realized by actual Paley matrices.

Let $A,B,H$ be arbitrary pairwise disjoint subsets of $\mathbb F_p$
of size $n$ with $n\to\infty$, $n^{20}\le p$ and $p$ prime.
Here $H$ is just a set of auxiliary labels. Fix any sign table
$D:A\times B\to\{-1,1\}$, for example $D(x,y)=\chi(x-y)$.
There is a common change of coordinates with the following properties
outside an $O(1/n)$ fraction of centers $t$.

* Each $w\in H$ gives a signed Paley matrix $K_t(x,w,y)$ on the
  transformed rows and an affine image of the transformed columns.
  Its operator norm divided by $n$ is $O(n^{-1/8})$.
* One can sample $(x,w,y)$ with **all three pairs independent and
  uniform**, with density at most $2+O(n^{-1/4})$ relative to the
  uniform product, so that $K_t(x,w,y)=D(x,y)$ always. The leading
  constant two is optimal.
* For any functions of pairs $a,b,c'$ of modulus at most one,
  even chosen after seeing $t$, one has
  $$
   \left|\mathbb E_{x,w,y}
      K_t(x,w,y)a(x,w)b(w,y)c'(x,y)\right|\ll n^{-1/16}.             \tag{1}
  $$
  This expectation uses the independent product.

Thus sampling with every pair correct can reproduce the original
rectangle, or a prescribed table unrelated to it. The choice of
auxiliary label in the second assertion genuinely uses three indices.
In particular it does not supply a way to bound the original mean
using (1). The target table is fixed **before** the exceptional
centers are removed. No simultaneous assertion over all tables is needed.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyAffineHelper.lean)
checks five identities and implications used in the construction.
The concentration, balancing and operator estimates are written.
An [exact test](../../../scripts/probes/probe_paley_affine_helper.py)
checks two sampling laws for the same 64 field comparisons.

## A family with linear dependence on the center

Choose distinct $c,d$ outside the three sets. Put
$$
 \begin{aligned}
 g(x)&=(x-c)/(x-d),& X&=g(x),\quad W=g(w),\quad Y=g(y),\\
 L_x(t)&=x-c-t(x-d),&
 Q_{xwy}(t)&=(w-c)(x-y)-t(x-d)(w-y),\\
 K_t(x,w,y)&=\chi(L_x(t)Q_{xwy}(t)).
 \end{aligned}
$$
With the auxiliary label set equal to the tested row, the argument
is $L_x(t)^2(x-y)$. This gives the original sign for $t\ne X$.
For fixed $w$ the comparison is
$$
 K_t(x,w,y)=
 \chi\big(L_x(t)(x-d)\big)
 \chi\left(\frac{(w-c)(y-d)}{c-d}\right)
 \chi\big(X-[t+(1-t/W)Y]\big).
$$
Indeed $W(X-t)-Y(W-t)=(c-d)Q_{xwy}(t)/((x-d)(w-d)(y-d))$.
All affine maps are nonconstant after excluding the values $t=W$.

Choose $c,d$ so that the $n^3$ roots
$$
            r_{xwy}=\frac{w-c}{x-d}\frac{x-y}{w-y}
$$
are distinct and avoid $g(A\cup B\cup H)$. Equality of two roots
after clearing denominators is a polynomial of degree at most two
in $c,d$. If it were an identity, substituting $c=w$ forces the
other auxiliary label to be $w$. Substituting $d=x$ then forces
the other row to be $x$. The fractional-linear map
$y\mapsto(x-y)/(w-y)$ is injective, so the columns also agree.
The same two substitutions in an identity $r_{xwy}=g(u)$ would
force $w=u=x$, impossible by disjointness.
Each nonzero polynomial excludes at most $2p$ choices by the
elementary polynomial zero bound. Together the restrictions cost
$O(n^6 p)<p^2$ for large $n$. Fix such a chart. Exclude these
roots and chart values from the centers as well.

## Uniform bounds on lines of the array

Set $F(x,w,y)=K_t(x,w,y)D(x,y)$. We use the following three
types of averages, estimating their absolute values by $e=n^{-1/4}$.

1. Average one entry of $F$ over $x$ at fixed $w,y$.
2. Average the product of entries for any one or two distinct rows
   over $w$ at fixed $y$.
3. Average over $y$ the product for any nonempty subset of cells
   in a grid of at most two rows and two auxiliary labels.

The last estimates will also be used with $D$ replaced by the
constant one. There are $O(n^4)$ tests in total. For each, average
its twentieth power over the centers, initially including excluded
centers. In the expansion the tuples in which every running index
occurs evenly contribute at most $19!!/n^{10}$ by pairing. Otherwise
a factor $Q_{xwy}$ for an odd index has a root of odd multiplicity,
since all the roots are distinct and avoid those of $L_x$.
The [Weil bound](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)
gives a normalized complete sum of size $O(p^{-1/2})$ for the
resulting nonsquare polynomial of degree at most 160. The table
signs are constant during this average. Markov and the union bound
cost $O(n^4 n^5(n^{-10}+p^{-1/2}))=O(1/n)$, which absorbs the
previously excluded centers too.

For fixed $w$ the third estimate with $D=1$ bounds every off-diagonal
entry of $K_t K_t^*/n$ by $e$ in absolute value. The diagonal is one.
The row sum bound gives normalized operator norm at most
$\sqrt{1/n+e}$. For (1), remove $c'$ by Cauchy–Schwarz and expand
the square with two independent auxiliary labels $w,w'$. The diagonal
costs at most $1/n$. For $w\ne w'$ the matrix of products
$K_t(x,w,y)K_t(x,w',y)$ has the same Gram bound by the four-cell
test. Its two remaining weights separate into a function of $x$ and
one of $y$, each bounded by one. Thus the square of the left side
of (1) is at most $1/n+\sqrt{1/n+e}$, as claimed.

## Correcting every pair marginal exactly

Call a triple accepted when $F=1$. Its proportion on every line
is $1/2+O(e)$ by the single-cell tests. The initial density $1+F$
is supported on accepted triples. It makes only small errors in
the pair marginals. To isolate those errors let $P_x,P_w,P_y$
average out the indicated coordinate under the product law. Set
$$
           R=F-(I-P_x)(I-P_w)(I-P_y)F.
$$
Averaging $R$ over any coordinate gives the corresponding average
of $F$, since the projections commute. Expanding shows
$\|R\|_\infty\le7e$ because every term includes at least one averaging.

For each original triple choose independent replacements $x',w',y'$.
With probability bounded below by an absolute constant the other
seven vertices of this cube are all accepted. In fact require
$x'\ne x$ accepted at $w,y$, then $w'\ne w$ accepted at both rows
and $y$, then $y'\ne y$ accepted at all four row and auxiliary pairs.
The three conditional proportions are $1/2+O(e)$, $1/4+O(e)$ and
$1/16+O(e)$ respectively. This follows by expanding the products
of the acceptance indicators $(1+F)/2$ and applying the line tests.
The distinctness exclusions cost at most $1/n$ at each step.

Condition the independent choices on that success event. Replace
a mass at the original triple by the average signed sum on the other
seven vertices, with coefficient $+1$ at one or three changes and
$-1$ at two changes. This operation $T$ preserves all pair marginals,
since the full alternating sum on a cube vanishes for every function
of a pair. It maps signed densities to signed densities supported on
accepted triples and has bounded supremum norm. Indeed before conditioning,
each of the seven output vertices is uniform for uniform input, and
conditioning increases absolute masses by at most the reciprocal of
the uniform success lower bound.

The density $1+F-TR$ now has exactly uniform pair marginals. It is zero
on rejected triples and $2+O(e)$ on accepted triples, hence nonnegative
for large $n$. It integrates to one by the marginals. Conversely,
support on a set of mass $1/2+O(e)$ requires maximum density at least
$2-O(e)$. This proves the second assertion.

A quantitative limitation follows as well. If any recovering density
equals a sum of products of the three types of bounded pair functions
plus an error of $L^1$ norm $o(1)$, the sum of absolute scalar
coefficients must be $\gg n^{1/16}$. Test against $F$, whose expectation
under that density is one, and absorb $D$ into $c'$ in (1).

## A small example with two different targets

In $\mathbb F_{100003}$ take $A=\{1,2,3,4\}$,
$B=\{5,6,7,8\}$, $H=\{9,10,11,12\}$ and $(c,d,t)=(19,35,18)$.
For uniform independent $x,y$, read the auxiliary label from row $x$
and column $y$ in the following two arrays, using increasing order.
$$
 \begin{pmatrix}
 10&12&9&11\\12&10&11&9\\11&9&12&10\\9&11&10&12
 \end{pmatrix}
 \qquad
 \begin{pmatrix}
 11&12&10&9\\9&11&12&10\\10&9&11&12\\12&10&9&11
 \end{pmatrix}.
$$
Every row and column is a permutation of $H$. Thus each choice has
the prescribed three pair marginals. The first returns $\chi(x-y)$
exactly, of mean $1/8$, and the second always returns $+1$.
Independent sampling of all three labels gives mean $1/4$.
This finite illustration does not rely on the asymptotic size
hypothesis or assert the optimal density there.
