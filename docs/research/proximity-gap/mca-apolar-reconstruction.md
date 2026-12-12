# Recovering a half-rate predecessor line from its error sets

## Three ways to remove unknowns

At length $2^{30}$ the half-rate code has at most 268,435,458 bad
challenges at 268,435,455 errors. Is even 268,435,457 possible on a
smooth domain? The following tests reduce that question to smaller
searches. They also apply to the 268,435,458 case.

* **No guessed field elements.** Any 89,478,488 of the unlabeled error
  sets of such a line determine the entire projective syndrome line.
  The calculation uses two linear systems and ratios of coefficients.
* **With a single anchor vector.** At most 19 other error sets suffice.
  This follows from a rigidity argument for simultaneous projections.
  One can also restrict the anchor vector to a space of dimension
  at most 201,326,590, or 178,956,969 in the larger case, by guessing
  two additional supports.

* **With all supports given.** Intersect the syndrome spans of their
  pairwise unions. The resulting two-dimensional space is the line
  in vector coordinates, with no choice of anchor or labels.

The first two bounds are still impractical for an unrestricted search. The
argument is written, with [finite checks](../../../scripts/probes/probe_mca_apolar_reconstruction.py).
The [general projection criterion](mca-projected-supports.md) applies
more broadly. The point here is that unique decoding forces compatibility
between the different lifts, while the minimal apolar locator recovers
the projective parameter itself. These restrictions are lost in a test
that assigns the labels independently.

## Setting and inputs

Write $n=4h$, $k=2h$, $e=h-1=3l$, and take $l\ge2$. Work over a finite
field with a supplied domain of $n$ distinct points. Quotient the row
space by the Reed–Solomon code via its syndrome map $\pi$, in the
Vandermonde coordinates of the [predecessor proof](rate-half-apolar-predecessor.md).
There are $d+1=2e+2$ moments indexed from zero, with $d=2e+1$.
For a set $D$ write $W_D$ for the syndrome span of its coordinate
vectors. Any $2e+2$ columns are independent. In particular a syndrome
with an error lift on at most $e$ coordinates has a unique such lift.

Suppose a line gives $M\ge e+2$ bad finite parameters. Use the following
consequences of the [apolar upper bound](cubic-apolar-sharpness.md)
and [coefficient span theorem](apolar-divisible-endpoint.md#why-the-locator-spans-its-full-parameter-degree).

1. $M\le e+3$. The syndrome pair is independent. Each bad point has
   an error lift with **exactly** $e$ nonzero entries. Indeed, the
   invertible syndrome section on the reduced locator fiber is nonzero
   at every one of its $e$ sites.
2. There is a primitive homogeneous locator $f(T,X)$ of bidegree
   $(l,e)$ for the pencil. Each bad error set $D_i$ gives the roots
   of $f(T_i,X)$. Thus the monic vanisher $f_i(X)$ of $D_i$ is a
   nonzero scalar multiple of this specialization. The $l+1$
   coefficient polynomials in the parameter expansion are independent.
   In particular any $l+1$ of the $f_i$ are independent by the
   Vandermonde determinant. The sets $D_i$ are distinct.
3. No coordinate belongs to more than $l$ of the sets. A fixed
   coordinate component would have nonzero degree for the trivialized
   bundle $\mathcal O(l+1,-3(l+1))$, which is impossible. Hence
   $f(T,x)$ is nonzero and has at most $l$ roots. At $M=e+3$ exactly
   $3M$ coordinates occur, each $l$ times.

These claims concern the true supports, with no gratuitous padding.

## Unlabeled reconstruction

Take $l+3$ sets, using the first $l+1$ vanishers as a basis. Expand
the last two in it, with coefficients $A_i,B_i$, respectively. None
vanish. In an affine chart with original parameters $t_i$, call the two
last parameters $s,t$. Up to nonzero factors from the normalizations of
the polynomials, the coordinates are the Lagrange coefficients at $s$
and $t$. Taking ratios cancels the normalization of each basis member.
Thus for one nonzero $c$ independent of $i$,
$$
                   A_i/B_i=c\,(t-t_i)/(s-t_i).
$$
These ratios give the original parameters up to a single projectivity,
and the last two parameters are now infinity and zero, respectively.
All operations take place in the original field. Equivalently the
locator points lie on a rational normal curve and the extra two
members fix the parameter on that curve up to projectivity.

Write these normalized parameters as $[x_i:y_i]$. For unknown moment
rows $a,b$ of length $d+1$, impose the homogeneous linear equations
$$
   \sum_{j=0}^{e} (f_i)_j (x_i a_{r+j}+y_i b_{r+j})=0,
                \qquad 0\le r\le d-e.
$$
These equations mean $x_i a+y_i b\in W_{D_i}$. Indeed the annihilator
is exactly the polynomials of degree at most $d$ divisible by $f_i$.
For any solution, each equation with the homogeneous locator in place
of $f_i$ has parameter degree $l+1$. It holds at $l+3$ points, so holds
identically. In particular every solution satisfies the equations on
**all** $M$ original supports with their corresponding normalized labels.

The solution space is one-dimensional. To see this, take a nonzero
solution. If its rows are proportional, one nonzero syndrome belongs
to at least $M-1$ of the supports. Its unique sparse lift would give
a coordinate in all these supports, contrary to item 3. If the whole
line is in some $W_{D_i}$, lift the two rows linearly on $D_i$. Any
nonzero coordinate of this lift is nonzero for at least $M-1$ labels.
Uniqueness gives the same contradiction. Hence all marked points
are genuine bad hits. One may choose a chart avoiding the labels
at infinity since $M<|F|$. By item 1 each marked lift has full support.
At any one marked site of any one chosen support, taking that entry
of its lift is a linear functional on the solution space, since the
syndrome map on this support is injective. The functional has zero
kernel. The original solution exists, proving dimension one.

This is an exact test by enumeration. Reject dependent samples, zero
coefficients, repeated labels, wrong nullity and proportional solutions.
For each surviving line check its actual hits. For example, intersect
it with each $W_D$ for $|D|=e$, discard full containment and count
distinct projective points. Any hit on a smaller support can be
extended to size $e$ while retaining failure of a joint explanation
by retaining $k$ interpolating sites and one discrepancy in the
agreement set. A set of $M$ projective hits can be placed in an
affine chart. Thus spurious samples cannot certify a false positive.
No enumeration of challenge values is required.

## Rigidity after fixing an anchor

Use one marked syndrome $v$ as the point at infinity and normalize the
other hits to $x+a_i v\in W_{D_i}$, where $a_i$ are distinct. Write
$u_i$ for their unique lifts. For any subfamily $J$ of the remaining
indices put
$$
 X_J=\bigcap_{i\in J}(W_{D_i}+Fv),\qquad C_J=\bigcap_{i\in J}D_i.
$$
If the $u_i$ in this subfamily are not affinely collinear, then
$$
                      X_J=Fx+Fv+W_{C_J}.
$$

For $y\in X_J$, choose lifts $w_i$ on $D_i$ of $y+b_i v$. Uniqueness
on the union of each pair of sets gives
$$
          w_i-w_j=\frac{b_i-b_j}{a_i-a_j}(u_i-u_j).
$$
Indeed both sides have the same syndrome and are supported on at most
$2e$ sites. On any noncollinear triangle all three multipliers coincide
by adding the three differences. Every other vertex forms a noncollinear
triangle with two of these three vertices, so $w_i-\lambda u_i$ and
$b_i-\lambda a_i$ are constant across $J$ for one $\lambda$.
The first constant vector is supported on $C_J$. Taking syndromes
gives the inclusion in the displayed sum. The reverse inclusion is immediate.

Now specialize to $n=2^{30}$ and $l=89,478,485$. Set $B=M-1\ge 3l+1$.
Choose one of the other supports. While the common set is nonempty,
some next support retains at most $\lfloor l|C_J|/B\rfloor$ sites of it
by item 3 and averaging. This support is new. After 18 choices there is
at most one common site, by iterating the integer bound starting at $e$.
If the intersection empties early, one may complete to 18 arbitrarily.
A line of lifts contains at most $l+1$ of these $B$ points, since
a coordinate nonzero somewhere on that line vanishes at most once.
Thus at most $l+1$ choices are forbidden by collinearity when the
chosen points are collinear, and at most $l$ by the last common site.
Since $B>2l+1$, one further support suffices. This proves the
19-support assertion. The search checks the resulting two-dimensional
space by actual support intersections as before.

[McaSupportRigidity.common_lift](../../../ArkLib/Research/ProximityGap/Frontier/McaSupportRigidity.lean)
proves the linear-algebra step in Lean for a linear map injective on each
pair of support spaces taken together. The incidence estimate, conversion
to 19 supports and unlabeled reconstruction are written arguments.

## Restricting the anchor vector

If $s$ is the largest overlap of two supports, then double counting
pairs at each site and applying Cauchy–Schwarz gives
$$
     s\ge\left\lceil\frac{e(Me-N)}{N(M-1)}\right\rceil
$$
when $N$ sites are available. Use $N=n$ or, at $M=e+3$, $N=3M$.
Take such a pair $D_i,D_j$. Choose the anchor $D_0$ so its lift is
outside the linear span of the two lifts. This is possible since a
two-dimensional space of lifts would make some coordinate nonzero at
$M-1$ or more of the pairwise projectively distinct points.

The union of the three supports has size at least $2e+3$. Otherwise
the syndrome dependence lifts to a genuine linear dependence by
independence of the columns. Consequently the triple of spaces spans
the entire syndrome space and the possible $v$ lie in
$$
     W_{D_0}\cap(W_{D_i}+W_{D_j}),\qquad
     \dim=e+(2e-s)-(2e+2)=e-2-s.
$$
The stated production dimensions follow for overlaps at least
67,108,863 and 89,478,484. This restriction can be used before
forming any projected spaces.

## Finite check

Run `python3 scripts/probes/probe_mca_apolar_reconstruction.py`.
On the [64-site example](cubic-apolar-sharpness.md) over the field
of order 73 the program sorts the supports without using their labels.
Each of 18 cyclic samples of eight sets recovers the original syndrome
line and all 18 incidences. With the recovered anchor each sample needs
only two projected spaces to recover the line. The same program checks
the production integer estimates. The example uses a nonsmooth domain
and does not settle either smooth production count.

## Recovering the line from pairwise unions alone

There is a third test if all $M$ sets are supplied. It recovers the
line as a subspace, without computing the projective ratios or using
a distinguished anchor. For $M=e+2$ **or** $M=e+3$, the projective
syndrome line, written here as a vector plane $L$, satisfies
$$
                     L=\bigcap_{i\ne j} W_{D_i\cup D_j}.                 \tag{1}
$$
In particular two different syndrome lines cannot share this many
error sets. The easy inclusion follows since any two distinct marked
points span $L$. The difficulty is that each pairwise span can have
dimension almost $2e$, and different pairs need not have compatible
lifts on their unions. The key is to contract by a locator first.
This turns all but at most one of the local tests into lines.

Write $S_r$ for polynomials of degree at most $r$, viewed also as binary
forms of degree $r$. Work over the algebraic closure. Ranks and linear
space equalities descend to the original field. Write $U\subset S_e$
for the span of the $f_i$, of dimension $l+1$. For each $i$ put
$$
 A_i=\bigcap_{j\ne i}\operatorname{span}
          \{\mathrm{ev}_x|_{S_{e+1}}:x\in D_j\setminus D_i\}.
$$
These are tests on strictly smaller spaces. For $y$ in the right side
of (1), its contraction $g\mapsto y(f_i g)$ belongs to $A_i$,
since the $D_i$ terms disappear in every pair representation.

### Two facts about the locator

First, multiplication $U\otimes S_2\to S_{e+2}$ is an isomorphism.
For completeness let $D$ be the apolar divisor, $q$ the projection to
the coordinate and $W$ its nowhere vanishing section of
$\mathcal O_D(l+1,-e-3)$. The
[complementary projection calculation](cubic-apolar-sharpness.md#universal-upper-bound-and-equality)
applies whenever $W$ is a unit. The divisor sequence gives
$$
 0\longrightarrow\mathcal O(-e)\longrightarrow
 \mathcal O^{l+1}\longrightarrow q_*\mathcal O_D(l,0)
 \longrightarrow0.
$$
By finite flat duality the dual of the last term is
$q_*\mathcal O_D(-2,e)\simeq q_*\mathcal O_D(l-1,-3)
=\mathcal O(-3)^l$. The middle identification uses $W$, and the last
one follows by the divisor sequence in parameter degree $l-1$.
Dualize and twist by two. The kernel and cokernel on global sections
vanish since both cohomology groups of $\mathcal O(-1)$ vanish.
The resulting map is exactly the asserted multiplication map in the
coefficient basis of $U$. In particular $U S_1$ has dimension $2l+2$.

Second, at each active site $x$ the binary form $f(T,x)$ has degree $l$
and either all $l$ roots are distinct marked points, or $l-1$ distinct
marked points account for all but one root, counted with multiplicity.
Indeed let $K$ vanish on the grid and $S$ vanish simply at the $M$
parameters. The [third-power section](rate-half-apolar-predecessor.md)
gives on $D$
$$
                    W^3 K=S R
$$
where $R$ is a global polynomial of bidegree $(e+3-M,e-5)$.
The ideal sequence extends this section because both entries of
$(e+3-M-l,-5)$ are negative. Here and below we use $l\ge2$.
At an active $x$, $R(T,x)$ cannot be identically zero. Otherwise
cancel the simple factor at $x$ from $K$ and $R$, permissible because
the coordinate fiber is not a component of $D$. At a marked point
over $x$ this would equate a unit to zero. Reducing the identity
on the entire coordinate fiber now gives $f(T,x)\mid S(T)R(T,x)$.
Since $R(T,x)$ has degree at most one, the assertion follows.
When there is a spare root, call it $\rho_x$. It may be a repeat of
a marked root.

### The local contractions

Choose an affine parameter containing all the marked $t_i$, with
infinity of generic catalecticant rank $e$ and avoiding all the finitely many spare roots. Write the syndrome pencil
as $\lambda_0+T\lambda_1$. The map
$$
     g\in S_{e+1}\longmapsto
     P_g(T)=\lambda_1(f(T,X)g(X))\in S_{l-1}
$$
is surjective and has kernel $U S_1$. Indeed the leading coefficient
in $T$ vanishes by the apolar identity at infinity. The contractions
of $U$ by $\lambda_1$ have rank $l$, since the degree-$e$
catalecticant kernel there is exactly the line generated by the
leading coefficient of $f$. These contractions are the coefficient
functionals of the displayed map. It kills $U S_1$ since
$\lambda_1\in L$ annihilates $f_i f_j S_1$ for distinct $i,j$ and
the $f_j$ excluding any one index still span $U$. Dimension gives
the stated kernel.

Any $z\in A_i$ annihilates $f_j S_1$ for every $j\ne i$, so
annihilates $U S_1$. It therefore acts on the space of $P_g$.
For $x\in D_i\cap D_j$, $j\ne i$, it must also annihilate
$g=f_j/(X-x)$ because $g$ vanishes on $D_j\setminus D_i$. On the
parameter side this gives the polynomial
$$
 P_g(T)=-c_{j,x} f'_j(x)\frac{f(T,x)}{T-t_j},
$$
where $c_{j,x}\ne0$ is the evaluation coefficient at $x$ of the
marked syndrome $\lambda_0+t_j\lambda_1$. To verify the formula,
subtract this marked functional from the pencil evaluated on $f(T,X)g$.
The pencil gives zero and the marked functional retains only site $x$.

If $x\in D_i$ has $l$ marked roots, these polynomials as $j$ varies
span the entire subspace of forms of degree $l-1$ vanishing at $t_i$.
Divide out the common factor at $t_i$ and use the Lagrange basis on the
other $l-1$ points. If $x$ has only $l-1$ marked roots the same argument
gives the subspace divisible by the factors at $t_i$ and $\rho_x$,
including multiplicity. Two different spare roots give two distinct
hyperplanes inside the subspace vanishing at $t_i$, and their sum
is that subspace. For $l=2$ both smaller subspaces are zero, but the
case of only one marked root per site in $D_i$ needs separate care.

Consequently for $l\ge3$ we have $\dim A_i=1$ unless every site
of $D_i$ has the same spare root. There is always the nonzero
contraction of $\lambda_1$, which acts by evaluation at $t_i$ up
to scale. In the exceptional case $f(\rho,X)$ vanishes on all of
$D_i$, hence $\rho=t_i$ by independence of the locator coefficients.
Then $R(t_i,X)$ vanishes on $D_i$, so is identically zero by degree.
As $R$ has parameter degree at most one this can occur for at most
one $i$. When $l=2$, in the absence of a full site in $D_i$ all
six sites of $D_i$ occur only there. At most one such index exists
since two disjoint single-use sets would leave at most $28-12=16$
sites with capacity two each, whereas at least six other sets of size
six remain. Thus the same conclusion holds. When $M=e+3$ there is
no exceptional index at all.

### Back to the line

Take any $y$ in the intersection in (1). Pick two good indices $i,j$,
meaning $\dim A_i=\dim A_j=1$. On $L$ the two contractions have
different one-dimensional kernels, the two marked points. Therefore
subtracting an element of $L$ from $y$ makes both contractions zero.
Call the result $z$. Then $z\in W_{D_i}\cap W_{D_j}$, and by
uniqueness its lift is supported on $D_i\cap D_j$.

Choose $x\in D_i\setminus D_j$. For every good $k$ with $x\notin D_k$,
subtract a multiple of the marked syndrome at $i$ from $z$ to make
the contraction at $k$ vanish. This works because the marked syndrome
at $i$ is outside $W_{D_k}$. The result belongs to both $W_{D_i}$
and $W_{D_k}$, so its lift has zero entry at $x$. But the lift of $z$
already vanishes there, and the marked lift at $i$ does not. Hence
the multiple was zero. Thus $z$ is in $W_{D_k}$ for at least $M-l-1>l$
indices. Uniqueness of the sparse lift and item 3 force $z=0$.

This proves (1). The [program](../../../scripts/probes/probe_mca_apolar_reconstruction.py)
recovers the same plane from pairwise unions on the 64-site example,
both with all 18 sets and after each of the 18 single deletions. It
also computes every $A_i$ independently in the shorter Vandermonde
space. This is a written theorem with finite controls. It is not a
proof that an exceptional family exists on a smooth domain.
