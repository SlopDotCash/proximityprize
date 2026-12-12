# Why an agreement set and its complement belong in the same proof

There are more than $10^{38}$ labels to account for. An argument
that recovers a family of masks from a particular denominator risks
building the conclusion into the starting point. What do we have
before choosing a denominator?

Every agreement set gives a factorization. On its own this says
little. The useful operation is to take the left factor from *one*
label and the right factor from *another*. The diagonal products
are identical. The off-diagonal products record where the two
labels chose different sides of a root. The resulting space detects
a sharp transition at the size of the quotient that occurs in the
[eighth-root construction](mca-phase-collisions.md).

## A gap in the possible ranks

Take the BLS scalar prime $p$, $K=\overline{\mathbb F}_p$, and
$$
 m=2^{22},\quad H=128m,\quad n=2H,\quad A=132m+2452,\qquad
 B=\lfloor p/2^{128}\rfloor
   =154095187621958656428822154526901524485.
$$
Take **any** $M>B$ distinct subsets $S_i\subseteq\mu_n$ of size $A$.
Write
$$
 L_i=\prod_{x\in S_i}(X-x),\qquad E_i=(X^n-1)/L_i,\qquad
 F=K(X^H),\quad Q=K(X^m),\quad D=K(X).
$$
In $D$ take the $F$-spans
$$
 U=\langle L_i\rangle,\quad V=\langle E_i\rangle,\qquad
 W=UV=\langle L_i/L_j:i,j\rangle,
 \qquad (u,v,w)=(\dim U,\dim V,\dim W).
$$
Here and below a product of spaces denotes the span of their
products. The last equality uses $X^n-1\in F^\times$.

**Theorem.** Exactly one of the following holds.

1. $W=Q$ and $w=128$. Every partially occupied $m$-fiber is the same
   for the entire population, including the actual subset selected
   in it. Only complete fibers can change.
2. $w\ge130$ and some partially occupied $m$-fiber changes.

The rank 128 is attainable for sets. Fix 2,452 sites in one fiber
and choose 132 full fibers from the other 255. There are more than
$B$ choices. All ratios belong to $Q$ and the theorem gives equality.

For **arbitrary received pairs** at half rate, take any population
of more than $B$ genuine bad labels with at least $A$ agreements.
For each label one can retain $A$ sites preserving badness. Indeed
a failed interpolation of a row is witnessed on at most $H+1$
sites by interpolating on $H$ of them first. Two distinct labels
cannot use the same retained set, since their messages would then
give a joint explanation by subtraction. The theorem applies to
every such choice, with no prescribed poles, denominator, or
repetition bound. The example with 255 available fibers proves
sharpness for sets. Realizing the sets by one received pair is a
separate problem. Neither alternative is excluded for genuine
witnesses at this score.

This is a written result. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaReciprocal.lean)
checks the Pascal recursion, rank inequalities and budget comparisons.
The [integer checks](../../../scripts/probes/probe_mca_reciprocal.py)
also cover all the dyadic periods and stabilizer sizes. The geometric
and field arguments are external.

## 1. What small products imply

Use the [linear Kneser theorem of Hou, Leung and Xiang](https://arxiv.org/pdf/1501.00602#page=1).
For nonzero finite-dimensional spaces $C,C'$ in a finite separable
field extension of a base $F'$, let $J$ be the field of multipliers
preserving $CC'$. Then
$$
 \dim_{F'} C+\dim_{F'} C'\le\dim_{F'} CC'+[J:F'].
$$
All extensions here are cyclic of degree a power of two. The
stabilizer degree divides the product dimension. Thus if a product
has dimension strictly below a power of two $k$, the two dimensions
sum to at most $k$. In particular, for $w\le129$, with $d$ the
stabilizer degree of $W$ over $F$,
$$
 u+v\le
 \begin{cases}
 128 & w<128,\\
 128+d & w=128,\\
 130 & w=129.
 \end{cases}                                                     \tag{1}
$$

Here is a useful second application. Write $Q'\supset F$ for an
intermediate field, and $t=\dim_F(W/(W\cap Q'))$. Suppose at least
one ratio lies outside $Q'$. Scale the two systems reciprocally so
both contain 1, using any selected label and $X^n-1\in F^\times$.
Write $a,b$ for the two intersection dimensions with $Q'$.
Both quotient images in $D/Q'$ are nonzero. The image of $W$ contains
$$
 (U\cap Q')\,\overline V,\qquad (V\cap Q')\,\overline U .
$$
If $t\le[Q':F]$, a $Q'$-linear functional $D/Q'\to Q'$ can be
chosen injective on the $F$-space $\overline W$. Indeed choose one
of maximal rank there. If its kernel on that space contains $z\ne0$,
perturb by a functional sending $z$ outside the current image. A
minor using $z$ and vectors mapping to an image basis has nonzero
linear term in the perturbation parameter, contradicting maximality
over the infinite field $F$. This projection also preserves both
quotient dimensions since the systems contain 1. Consequently
$$
 t<64,\quad [Q':F]\ge64
 \quad\Longrightarrow\quad
 a+v-b\le64,\qquad b+u-a\le64,\qquad u+v\le128.                    \tag{2}
$$

## 2. Seeing whole fibers in a variety of reciprocals

First take the base field $F'=F$. Later we also use
$F'=K(X^h)$ for $h=H/d$. Write $h=H$ in the first case. Use
the $F'$-spans $U',V',W'$ of the same elements, of product
dimension $w'$. Take the projective locus
$$
          ([a],[b])\in\mathbf P(U')\times\mathbf P(V'),
                   \qquad ab\in F'.
$$
After extending scalars to an algebraic closure of $F'$, this last
condition means membership in the scalar **line**. The variety is
cut out by $w'-1$ bilinear equations. Consider a geometric irreducible
component containing selected points. Its generic product is nonzero.

Split the cyclic extension using the $h$ embeddings indexed by
$j\bmod h$. In local coordinates on the component,
$a_j b_j=P$ for a common scalar. On its projective normalization
take the valuation at any prime divisor. Trivialize the projective
coordinates locally and let $e_j$ be the orders of $a_j$.
Then for **every** level $e$,
$$
                  (1_{e_j=e})_j\in W'\otimes_{F'}\overline{F'}.
                                                                    \tag{3}
$$
To see this, at a smooth general point of the divisor take a transverse
parameter $z$ on an arc on which $a_j(z)=c_jz^{e_j}(1+O(z))$ with
$c_j\ne0$. Such a point avoids the other divisors of all the sections.
Multiply the first factor at $\lambda z$ by the second at $z$ and
divide by $P(z)$. The limit in the linear space is
$(\lambda^{e_j})_j$. Varying the nonzero scalar $\lambda$ gives (3)
by independence of distinct powers. In dimension zero the subsequent
constancy assertion holds directly.

All cyclic shifts of each indicator lie in the same space. In fact
the Galois action on the split coordinates is semilinear, and the
entries of the indicator are zero and one. Suppose its least period
is $L=2l>1$. To test its primitive Fourier coefficients use
$$
 C(T)=\sum_{j<l}(c_j-c_{j+l})T^j
$$
where $c_j$ now denotes the zero-one indicator. This is nonzero
by minimality. For a complex primitive $L$-th root $\zeta$, the
integer norm of $C(\zeta)$ is nonzero since the minimal polynomial
is $T^l+1$. If $z$ primitive frequencies vanish after reduction,
$p^z$ divides this norm. For example, multiplication by $C$ on
$\mathbb Z[T]/(T^l+1)$ loses $z$ ranks modulo $p$ as the polynomial
splits with distinct roots. Parseval on the odd powers of $\zeta$
and the arithmetic-geometric mean inequality give
$$
       p^z\le l^{l/2},\qquad 508z\le l\log_2 l .                  \tag{4}
$$
Every surviving frequency gives its own monomial direction
$X^{jh/L}$, $j$ odd, by Fourier projection on the cyclic shifts,
then scalar descent. The constant direction is already present.
All primitive frequencies survive for $L\le128$. At $L=256$
at least 127 survive. At $L\ge512$ the dimension exceeds 129
by (4), using $\log_2 l\le29$.

If every indicator on the component has period dividing $L_0\mid h$,
the ratios $a_{j+L_0}/a_j$ have trivial divisor. They are constant
on the normal projective variety. Evaluating them at any two selected
points, all of whose coordinates are nonzero, gives
$$
                        L_i/L_j\in K(X^{h/L_0}).                  \tag{5}
$$
For $q\mid n$, membership in $K(X^q)$ means that the difference
of the two set indicators is constant on every $q$-fiber. One
direction follows from the orders of zeros and poles. In the other
direction cancel the common sites and factor the remaining full
fibers. Thus (5) is exactly a common pattern of partially occupied
fibers.

## 3. Two rank tests on these periods

Suppose $w\le129$, using base $F$. Period 256 is impossible.
Indeed put $R=K(X^{m/2})$. The 127 odd directions in $R$ and
the constant leave at most one dimension of $W$ outside $R$.
If there were distinct $R$-classes, scale $U,V$ as in (2).
The quotient image of each has dimension at most one. Its
intersection with $R$ also has dimension at most one, by multiplying
that intersection by an element of the other space outside $R$ and
projecting. Thus $uv\le4$, contradicting $w\ge128$.

Otherwise both scaled spaces are in $R$. The even part of $R$ is
$Q$, and the even projection of $W$ has dimension at most two.
If both systems lie in $Q$, there are no odd directions. Otherwise
each contains an element outside $Q$ since the generators occur
in reciprocal pairs. For any $s\in V\setminus Q$ the two maps
$$
              x\longmapsto (\operatorname{even}(x),
                                  \operatorname{even}(sx))
$$
together determine $x\in R$ by writing $R=Q+X^{m/2}Q$.
Thus $u\le4$ and likewise $v\le4$, again impossible.

Now suppose $W$ contains all 64 odd powers of $Y=X^m$ below
exponent 128, as happens for a level of period 128. Suppose also
that some ratio is outside $Q$. Then $t\le64$ for $Q'=Q$ in (2).
If $t<64$ we have $u+v\le128$. If $t=64$, then
$$
                W\cap Q= F+Y K(Y^2).
$$
In this case **each $Q$-class contains only one mask**. Indeed
take any ratio $z$ within such a class. Both $z$ and $z^{-1}$
have even part in $F$. Write $z=a+b$ with $a\in F$ and $b$ odd
in $Y$. Then $a\ne0$ since $z$ is regular and nonzero at zero.
The even part of the inverse is $a/(a^2-b^2)$, so $b^2\in F$.
If $b\ne0$, it lies in the unique at most quadratic extension
of $F$ inside $Q$, namely $K(Y^{64})$, contradicting oddness.
Thus $z\in F$. But $E_i,E_j$ have degree strictly below $H$,
so proportionality over $F$ is proportionality over $K$ and
monicity gives the same mask.

## 4. Count all the components at once

Here is the reason it is useful to keep *both* sides of the
factorization. On one hand the reciprocal locus can have
positive-dimensional components. On the other hand its selected
points have representatives in spaces of ordinary polynomials
whose product is a specified polynomial. That latter condition
gives only finitely many projective points.

For $q=m$ or $2m$ group the masks by ratios in $K(X^q)$.
Within a class $\mathcal C$ put $Y_q=X^q$. Strip the common
monic factors on the two sides to write
$$
        L_i=P_{\mathcal C}(X) C_i(Y_q),\qquad
        E_i=T_{\mathcal C}(X) D_i(Y_q),\qquad C_i D_i=P(Y_q).
$$
Here $P$ is the product over all varying quotient sites, since
only complete fibers can change. Use $u_\mathcal C,v_\mathcal C$
for the dimensions of the class over $F$ and $R_\mathcal C,
S_\mathcal C$ for the dimensions over $K$. Factoring out the
common multipliers does not change either dimension.

| $q$ | $l=H/q$ | $\deg C_i$ at most | $\deg D_i$ at most | $c$ |
|---|---:|---:|---:|---:|
| $m$ | 128 | 132 | 123 | 5 |
| $2m$ | 64 | 66 | 61 | 3 |

Writing $\delta_\mathcal C=R_\mathcal C-u_\mathcal C$ gives
$$
              0\le\delta_\mathcal C\le c,\qquad
              S_\mathcal C=v_\mathcal C.
$$
Indeed on extending coefficients from $K$ to $F$ and evaluating
at $Y_q$, the kernel in the first polynomial space lies in the
span of $(T^l-X^H)T^j$, $0\le j<c$. There is no kernel on the
second side.

**Lifting lemma.** Suppose the selected points on each geometric
component in Section 2 for $F'=F$ all belong to a single $q$-class.
For every $0\le b\le c$,
$$
 \sum_{\delta_\mathcal C\le b}|\mathcal C|
                       \le\binom{u+v+b-2}{u+b-1}.                \tag{6}
$$

Start with the Segre embedding of
$\mathbf P(U\oplus F^b)\times\mathbf P(V)$. Its degree is the
displayed binomial coefficient, for instance by the leading term of
$\binom{t+u+b-1}{u+b-1}\binom{t+v-1}{v-1}$. Cut by the reciprocal
equations, ignoring the extra coordinates. These are linear in
Segre coordinates. On the open set with nonzero projected product,
the projection of any one irreducible component has irreducible
closure contained in a component of the original locus. Thus all
selected points that lift there must come from one class.

For each retained class the map from its scalar-extended constant
left span to $U$ can be made injective by appending $b$ linear
coordinates, since its kernel has dimension at most $b$. The right
map is already injective. Choose these lifts once for the class.
On each component containing lifted points cut down to the two
lifted linear spans, invert the injective maps there, and impose
ordinary polynomial multiplication into the line of $X^n-1$.
This multiplication uses an indeterminate independent of the
scalar field. These final equations are still linear in Segre
coordinates and leave only finitely many points by unique
factorization. All selected points have survived on at least one
component, distinctly since the right factors are monic and distinct.

At each hyperplane cut retain any component wholly inside it and
otherwise count the resulting components with their degrees.
The sum of degrees cannot increase, by the hyperplane section
degree formula. This remains true when the final cuts are chosen
separately on the different components. This proves (6). Taking
just the ordinary polynomial systems gives the familiar bound
$$
         |\mathcal C|\le
           \binom{R_\mathcal C+S_\mathcal C-2}{R_\mathcal C-1}.   \tag{7}
$$
The saving in (6) is that a coordinate paid for in the lift can
be used on every component.

## 5. When the full loss occurs in several classes

Assume that $u+v+c\le133$, the hypothesis of (6) holds, and
there is more than one $q$-class. We show $M\le B$.

If $M>B$, (6) with $b=c$ implies
$$
 u+v+c=133,\qquad 62\le u+c-1\le69,\qquad u\le67,\quad v\le70.
$$
Indeed $\binom{130}{65}$ and $\binom{131}{61}$ are below $B$.
All classes with loss below $c$ together cost at most
$\binom{130}{65}$ by (6) with $b=c-1$.

For a full loss, the entire kernel described above belongs to the
extended constant span. Since $X^H$ is transcendental over $K$,
taking coordinates modulo the constant span shows that both
$T^j$ and $T^{l+j}$ lie in it already over $K$, for $0\le j<c$.
In particular the full left degree in the table is attained, so
the stripped common factor $P_\mathcal C$ has degree **exactly
2,452** for either value of $q$.

Consider all these common factors. Distinct classes give distinct
factors. Their constant span has dimension at most 22. Indeed any
independent list remains independent over $K(X^q)$ by the degree
bound. Each member gives $c$ independent directions in $U$ by
multiplication by the first $c$ powers of $Y_q$. Thus the dimension
is at most $\lfloor u/c\rfloor$. The constant span of their
reciprocals has dimension at most 35. Otherwise choose 36 independent
ones and clear denominators by their product. The resulting degrees
are below $36\cdot2452<q$, so they remain independent over $K(X^q)$.
But $E_i\in P_\mathcal C^{-1} K(X^q)$, and each such class contributes
at least two independent $F$-directions to $V$ since it contains
distinct masks. This would give $v\ge72$. Multiplying the reciprocals
by $X^n-1$ and using (7) for these new factorizations bounds the
number of full-loss classes by $\binom{55}{21}\le2^{55}$.

For any two different classes their left spans are disjoint except
for zero, as are their right spans, by containment in distinct
$K(X^q)$-lines. Thus each $u_\mathcal C+v_\mathcal C\le u+v-2$,
and except for at most one class the sum is at most
$\lfloor(u+v)/2\rfloor$. By (7) the total therefore satisfies
$$
       M\le\binom{130}{65}+\binom{129}{64}
                     +2^{55}\binom{67}{33}<B.                    \tag{8}
$$
In deriving the last term use
$\lfloor(133-c)/2\rfloor+c-2\le67$. This contradiction proves
the claim.

## 6. The last dimension in one class

The following refinement of the binomial count explains what makes
the equality case special. Call two polynomial spaces of dimensions
$r+1,s+1$ compatible if over the constant field they are of the form
$$
         f\langle1,g,\ldots,g^r\rangle,\qquad
         h\langle1,g,\ldots,g^s\rangle
$$
for rational functions $f,h\ne0$ and a common nonconstant rational
function $g$. This definition permits removing common factors.

**Lemma.** For distinct monic factorizations of a fixed squarefree
polynomial into two polynomials of fixed degrees with these span
dimensions, $r,s\ge1$, incompatibility implies
$$
                 M\le \binom{r+s}r-\binom{r+s-2}{r-1}.           \tag{9}
$$

When $r=1$ remove the common factors on both sides. The left factors
are now pairwise coprime since any two span the pencil. The right
factors are proportional to the products of all but the corresponding
left factor and are independent by evaluation at left roots. Hence
$M=s+1$. In this case the right factors span the degree-$s$ products
of the pencil, so the two systems are compatible. The same holds for
$s=1$.

For the induction step let the two spaces be $C,D_0$ and take
$r,s\ge2$. Write $C(-x)$ for the evaluation hyperplane at a varying
root $x$. We can choose $x$ so neither pair
$$
                (C(-x),D_0),\qquad (C,D_0(-x))
$$
is compatible. Here are the details of that choice.

* If neither space is a scaled sequence of powers, every $x$ works.
  If both are, they are automatically compatible. In fact the fields
  generated by the ratios are identical since the two lists are
  reciprocal up to a common factor. A scaled sequence of positive
  length generates the field of its generator. Two generators of
  that field differ by a fractional linear transformation, since
  the degrees of the two rational changes of variable multiply to
  one. Such a transformation preserves the description by powers
  up to scaling.
* Suppose only $D_0$ is a scaled sequence, with generator $g$. At
  most one distinct hyperplane of $C$ can be a scaled sequence of
  powers of $g$ through $r-1$. Otherwise two such spaces meet in
  dimension $r-1$. A nonzero common element expresses the ratio of
  their scales as $p(g)/q(g)$ in lowest terms. Their intersection
  has dimension $r-\max(\deg p,\deg q)$ by coprimality, so the
  maximum degree is one. Their sum is then a scaled sequence through
  $r$, a contradiction. There are at least two distinct evaluation
  hyperplanes to choose from, since the roots of one stripped left
  mask already cut the space to its line. The other case is symmetric.

Split according to the side containing $x$. If the first child has
the two full allowed dimensions $r,s+1$, the chosen incompatibility
permits induction. If a dimension is smaller, the ordinary binomial
bound suffices, since
$$
 \max\left\{\binom{r+s-2}{r-2},\binom{r+s-2}{r-1}\right\}
 \le \binom{r+s-1}{r-1}-\binom{r+s-3}{r-2}.
$$
The second child satisfies the symmetric bound. Adding by Pascal's
identity proves (9).

Now suppose all masks are in one $m$-class and $w<128$. Equation
(1) and the ordinary bound require $u+v=128$, loss 5 and
$62\le r=u+4\le69$, $s=v-1=131-r$. As in Section 5 the stripped
left span contains both $1,Y$ and has an element of degree 132.
It cannot be a scaled sequence of powers through $r$. Indeed its
ratio field is $K(Y)$, so the generator would be fractional linear
in $Y$. After absorbing the denominator the scale would be a
polynomial dividing every member, hence constant. This would leave
degree at most $r$. Now (9) gives
$$
          M\le\binom{131}{65}-\binom{129}{61}<B.
$$
Thus one $m$-class of more than $B$ masks necessarily has $W=Q$.

## 7. Completing the dichotomy

Assume $M>B$, $w\le129$ and some ratio outside $Q$. We derive
a contradiction. First suppose $u+v\le130$. The period-256
exclusion and (5) put each component's selected masks in one
$m$-class.

* If $u+v\le128$, Section 5 applies with $c=5$.
* Otherwise there can be no valuation indicator of period 128.
  Such a period would give all 64 odd directions in $Q$. By
  Section 3 either $u+v\le128$ or every $m$-class is a singleton.
  In the singleton case (6) applies with $b=0$, impossible since
  $u+v-2\le128$. Therefore every component has just one pattern
  on $2m$-fibers by (5), and Section 5 applies with $c=3$.

Finally let $u+v>130$. By (1), $w=128$ and the stabilizer field
$J$ has dyadic degree $d>1$ over $F$. If $d=128$, $1\in W$ forces
$W=J=Q$. Otherwise use Section 2 **over $J=K(X^{H/d})$**.
The new product dimension is exactly $w'=128/d$ by stability.
No indicator can have period larger than $128/d$, since even the
next dyadic period already needs $128/d$ primitive directions and
the constant. Period $128/d$ itself would give all odd powers of
$Y$ below exponent 128 by taking the $J$-span. This would give
$t\le63$ and contradict (2). Hence (5) again gives variation
only through $2m$-fibers on each component.

Normalize each factor in an affine chart containing all the finitely
many selected points, using independent generic linear forms.
The $w'-1$ equations there have degree at most two. The sum of the
component degrees is at most $2^{w'-1}$ by successive hypersurface
cuts, so there are at most this many $2m$-classes. This time the
number is small enough to pay once per class.

One such class contains at most $\binom{127}{66}$ masks. Indeed at
least one fiber is partial, since $2m$ does not divide $A$. With
$p_0$ partial fibers and $q_0$ complete selected fibers we have
$q_0\le66$ and $q_0+p_0\ge67$. Hence
$\binom{128-p_0}{q_0}\le\binom{61+q_0}{q_0}\le\binom{127}{66}$.
All but at most one class have $u_\mathcal C+v_\mathcal C\le64+d/2$
by the disjoint spans and (1), so (7) gives
$$
 M\le\binom{127}{66}+
  2^{128/d-1}\binom{65+d/2}{\lfloor(65+d/2)/2\rfloor}<B
 \qquad(d=2,4,8,16,32,64).
$$
This finishes the proof.

## What the rank sees

The calculation gives a way to tell apart two explanations for
many masks. A rational quotient can make the products fill an
entire intermediate field. A family with no such common pattern
needs more independent products, even if it consists of very many
small families that are individually easy to describe.

The steps that appear useful beyond these parameters are the
two-point specialization in (3), the reuse of the same lift across
components in (6), and the test for a common rational generator in
(9). The geometry of reciprocal spaces, the Segre degree and
linear Kneser have prior uses. I have not found this combination
in the earlier MCA arguments in this tree. The proof deliberately
uses only distinctness from MCA. To turn the rank test into the
unrestricted threshold, one still has to exploit the simultaneous
interpolation equations of a **single** received pair in the two
surviving cases.
