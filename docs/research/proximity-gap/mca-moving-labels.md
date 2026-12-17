# Moving the labels reveals a common curve

The [eighth-root example](mca-phase-collisions.md) has a striking
feature. For thousands of groups of sites, the same ordinary list
can be used over and over. Each group gives the messages a different
assignment of challenges. Which part of this architecture could come
from the equations themselves?

A way to see the groups is to **forget the names of the challenges**
temporarily. On each agreement set, the received pair becomes one
nonzero direction modulo codewords. Keep every received row that
restricts to that direction, allowing a different scalar on every
mask. The challenges then become points of a projective space. Taking
two rows back out amounts to projecting those points to a line.
In particular there is a geometric reason for a missing incidence
to persist under all projections. Its two-dimensional obstruction
has to contain another selected direction.

There is a second use of these coordinates. On the physical line take
a basis of polynomial relations for the enlarged received word.
Relations short enough for cross multiplication all describe the same
moving space. A rank drop of their matrix away from the grid looks
like a potentially serious complication, since the right sides could
introduce poles. But then **every** label would need a pole there.
The label points span, so this would annihilate the whole matrix.
As soon as two independent short relations are present, the extra
column of right sides cannot repair that rank loss.

This yields a conditional inverse theorem. With one remaining
direction, the labels lie on a rational image of the physical line
and its attached exceptional lines. If the image is constant we
recover disjoint groups, with an exact constraint on all the
amplitudes seen across different groups. No poles or power map are
prescribed. I do not know a general argument forcing one remaining
direction or constancy. In particular the construction of the enlarged
space allows it to be just the original two-dimensional pencil.

## 1. What is being maximized?

Take the BLS scalar field $F$, any injective grid $G$ of size
$n=2^{30}$, $k=2^{29}$, $d=k-1$, $N=n-k$,
$A=132\cdot 2^{22}+g$ with $g=2451$ or $2452$,
$J=A-k$, $s=\lfloor J/2\rfloor$ and $M=\lfloor |F|/2^{128}\rfloor+1$.
Assume $M$ genuinely bad labels can have at least $A$ agreements.
Among all such examples choose one maximizing the total size of
their **full** masks $S_i$. The received pair, messages and distinct
labels can all vary. This extremum exists by finiteness. It does not
assume safety at $A+1$. Each site is used, since at a completely
unused site we could freely add one hit.

Let $V=F^G/\mathrm{RS}_k(G)$, write $W_i$ for the kernel of
restriction modulo codewords on $S_i$, and let $L\subset V$ be
the span of the two received rows. This is two-dimensional. A single
syndrome direction would allow at most one distinct bad label.
Define
$$
                  \mathcal X=\bigcap_i(W_i+L),\qquad
                  r=\dim\mathcal X .
$$
On each mask the restriction has rank one, giving a point
$[c_i]\in\mathbf P(\mathcal X^*)$. These points are pairwise distinct
by restriction to $L$.

They also span. Indeed a nonzero common kernel vector would give
a row $b$ interpolable separately on every mask but not globally.
Write $b_i$ for its local polynomial. For some $i$ and $x\notin S_i$
one has $b_i(x)\ne b(x)$. Add a multiple of $b$ to the intercept row
and the same multiple of $b_j$ to message $j$, choosing the multiple
to gain that hit. The direction row still fails interpolation on
every old mask. This contradicts maximality.

## 2. Every missing incidence gives an occupied secant

For $x\notin S_i$ let $D_{ix}\subset\mathcal X^*$ be the image
of the dual restriction map on $S_i\cup\{x\}$. It contains $c_i$
and has dimension two. Indeed one site increases the rank by at most
one and the original pencil witnesses the increase by its failure
to hit $x$.

**Secant theorem.** For each such $i,x$ there is a $j\ne i$ with
$$
                         D_{ix}=\langle c_i,c_j\rangle .
$$

Suppose no such $j$ exists. No span of two selected vectors, including
diagonal pairs, then contains $D_{ix}$. For a basis $a,b$ of this
plane each forbidden span contains at most one $a+\lambda b$.
Since $M^2<|F|$, project from a point avoiding all these spans.
All selected points survive and remain distinct, and the plane has
become a line. We may project further to dimension two. Explicitly
choose one functional nonzero on the $M$ surviving vectors, rescale
each to give value one, and choose a second functional taking
distinct values on them. At each step fewer than $|F|$ proper
hyperplanes are excluded.

Dually this gives a new received pair in $\mathcal X$, using the
first functional as direction row. Each old mask still gives a
nonzero restriction with a distinct finite challenge as its kernel
direction. The enlarged mask has the same kernel direction as $S_i$,
giving another hit. This contradicts maximality. The argument is
exact over the original finite field.

## 3. A degree budget for the common space

Choose word representatives of a basis of $\mathcal X$. Use columns
$w(x)\in F^r$ for their values, and the same coordinates for $c_i$.
On each mask there are a polynomial column $B_i$ of degree at most
$d$ and a scalar function $b_i$ such that
$$
             w(x)=B_i(x)+c_i b_i(x)\quad (x\in S_i).
$$
This follows immediately from rank one modulo codewords. In particular
the original message is the combination of $B_i$ given by its
challenge, by uniqueness on $S_i$.

Take all polynomial rows $(P,-U)$ satisfying $P(x)w(x)=U(x)$ on $G$.
Give them degree $\max(\deg P,\deg U-d)$. There is a basis of $r+1$
rows with independent shifted leading vectors, determinant a nonzero
multiple of $Z_G=\prod_{x\in G}(X-x)$ and degrees $\lambda_j$ with
$$
                     \lambda_j\ge0,\qquad \sum_j\lambda_j=N+1 .
$$
Start with the coordinate basis of degrees $0,\ldots,0,-d$. At a
new site, among the rows failing its equation take one of smallest
degree. Some row fails since the determinant does not yet vanish
there. Subtract constant multiples of the chosen row to satisfy
the equation on the other rows and multiply the chosen row by
$X-x$. This generates precisely the required module, since the
coefficient of that row after elimination has to vanish at $x$.
Independence of the leading vectors is preserved by elementary
operations within equal degrees. The determinant gains one factor.
Finally a negative-degree row would have $P=0$ and $\deg U<d$
while $U$ vanishes on $G$. This proves the assertions and also
the rule that the degree of a combination is the maximum of the
shifted degrees of its summands.

Let $[P,-U]$ now denote the matrix of the $a$ rows with
$\lambda_j\le s$. For each such row put
$R_{ji}=U_j-P_j B_i$ and $p_{ji}=P_jc_i$. For fixed $i$ the cross
differences $R_{ji}p_{li}-R_{li}p_{ji}$ vanish on $S_i$, hence
identically since
$$
                        d+2s<A .
$$
If a $p_{ji}$ vanishes identically so does its $R_{ji}$. We obtain
one rational function $\beta_i$ with
$$
            A_i=B_i+c_i\beta_i,\qquad P A_i=U .               \tag{1}
$$
Use zero when all $p_{ji}$ vanish. The extra column consequently adds
no rational rank. Thus $P$ has rank $a$ and its nullity $q=r-a$
satisfies
$$
      1\le q\le 62,\qquad
      \delta=\sum_{j\le a}\lambda_j\le N+1-(q+1)(s+1),           \tag{2}
$$
ordering short rows first. Indeed there are $q+1$ long rows.
If $q=0$, all $A_i$ coincide. Applying the original two row
functionals to their common vector gives messages affine in the
challenge, since the folded functional annihilates $c_i$. Two
labels force the two coefficients to be polynomials of degree at
most $d$. Every genuine label then needs a discrepancy site unique
to it on that line, impossible for $M>n$.


## 4. Removing the right sides without increasing the degree

Assume from now on that $a\ge2$. We claim that the columns $w(x)$
can be changed by a single global vector of codewords so that
$U=0$ for the short rows. The exceptional sites are exactly the
simple drops of $P$. Write $Z$ for this set and $z=|Z|$.

First work on the projective physical line over the algebraic
closure. At infinity evaluate each row of $P$ at degree $\lambda_j$
and its right side at degree $d+\lambda_j$. Evaluate $A_i$ there
after dividing by $X^d$, so regularity means growth at most $d$.
At every point $y$ off the grid the augmented matrix has full row
rank, by its determinant or the shifted leading vectors.

If $P$ loses rank at such a $y$, no $A_i$ can be regular there
by (1). Taking the leading polar coefficient of (1) then gives
$P(y)c_i=0$ for all $i$. The points span, which forces $P(y)=0$,
impossible for the augmented matrix of rank $a\ge2$.

At a grid point $x$, the augmented and ordinary ranks agree since
$P(x)w(x)=U(x)$. They are at least $a-1$ by the simple determinant
zero. In particular $P(x)\ne0$. Some $P(x)c_i$ is nonzero, so
the corresponding $\beta_i$ is regular there by the formula for
$R_{ji}$. Thus $U$ is a combination of the columns of $P$ over
the local ring at $x$. The common vanishing order of the maximal
minors of $P$ equals that for $[P,-U]$, which is at most one by
expanding the full determinant on the short rows. This proves the
simple-drop assertion.

Here are the details of the global degree count. Take a basis of
the polynomial kernel of $P$ over $F[X]$, as columns of an
$r\times q$ matrix $D$. The kernel is free since $F[X]$ is a PID.
Make the leading columns independent by repeatedly eliminating a
dependence in a column of maximal degree in its support, using
monomial multiples of the others. The degree sum decreases.
Write $e_j$ for the resulting degrees and $e=\sum e_j$.
The maximal minors of $D$ have no common finite zero. Indeed the
quotient by the kernel is the free image of $P$, so the kernel is
a direct summand. Leading independence gives full rank also at
infinity.

Over the rational function field the signed complementary maximal
minors of $P$ and $D$ are proportional. This follows by reducing a
nonsingular block of $P$ to the identity and writing down the
kernel in the remaining coordinates. Since the minors of $D$ have
unit gcd, the proportionality factor is polynomial, and its zeros
are precisely the simple drops just found. The maximum degrees of
the minors are $\delta$ and $e$ by full rank at infinity. Thus
$$
                         e+z=\delta .                          \tag{3}
$$
By (2), $\delta\le N-2s-1<d$. On polynomial columns of degree at
most $d$ the kernel has dimension $\sum_j(d+1-e_j)$ by leading
independence. Hence the map into the row targets of degrees
$d+\lambda_j$ has cokernel dimension exactly $z$. At each drop,
membership of the target value in the image of $P(x)$ imposes one
condition. The $z$ conditions are independent by ordinary interpolation
since $z\le d$. They are sufficient by dimension, and $U$ satisfies
them all. This constructs the required vector over $F$.

Subtract it everywhere, including from $B_i,A_i$. In the full row
matrix this is an elementary column operation and the determinant
is unchanged. Now $P A_i=0$ and $P(x)w(x)=0$. Put
$\Lambda(y)=\operatorname{im}D(y)$, evaluating each column in its
own degree. We have
$$
\begin{array}{ll}
 x\notin Z & w(x)\in\Lambda(x),\\
 x\in Z & \ker P(x)=\Lambda(x)\oplus Fw(x).
\end{array}                                                     \tag{4}
$$
For the second line take a nonzero constant combination of short
rows vanishing at $x$ and replace a row in its support by that
combination. Divide the resulting row by $X-x$. It annihilates
$D$ identically. If $w(x)$ were in $\Lambda(x)$, the divided row
and all remaining rows would annihilate $(w(x),1)$ at $x$. This
would give a second determinant zero, impossible.

## 5. Where labels can live

The moving spaces $\mathbf P\Lambda(y)$ have dimension $q-1$.
A pole of $A_i$ at any $y$ forces $c_i\in\Lambda(y)$ by taking
the leading coefficient in the rational kernel, since $D$ has
full rank in a local trivialization. If $[c_i]$ is outside this
entire image, $A_i$ is polynomial of degree at most $d$ and lies
in the polynomial kernel. On $S_i$ the discrepancy $w(x)-A_i(x)$
is a multiple of $c_i$. At ordinary sites it must be zero. At each
exceptional hit it must be nonzero by (4). There is at least one
exceptional hit, as otherwise all rows would be explained on $S_i$.
Every exceptional hit forces $P(x)c_i=0$, so there are at most $s$
by taking any nonzero component of this polynomial column. Such a
component exists since a constant vector in the rational kernel
belongs to $\Lambda(y)$ at every $y$.

Thus all selected points lie in the union
$$
 \bigcup_{y\in\mathbf P^1(\overline F)}\mathbf P\Lambda(y)
      \ \cup\ \bigcup_{x\in Z}\mathbf P\ker P(x).               \tag{5}
$$
The second union contains $z$ projective $q$-planes, each attached
along the corresponding $(q-1)$-plane in the first union. The
identity (3) charges for exceptional sites even if many of the
planes coincide.

### A single moving direction

For $q=1$, the first image in (5) is parametrized by the primitive
polynomial column $D$ of degree $e$. On the ordinary sites write
$w(x)=D(x)u(x)$. Each label off the image has
$A_i=D g_i$ with $\deg g_i\le d-e$. Hence $g_i$ agrees with the
**same scalar word** $u$ on at least $A-s$ ordinary sites.
For a fixed $g_i$ there are at most $z$ such labels, because any
exceptional hit determines the point by the nonzero discrepancy.
For a point on the image the same representation uses a rational
$g_i$, whose poles as a section of degree $d-e$ are confined to the
fiber over that point. This last case does not reduce immediately
to a polynomial list.

### A constant direction forces disjoint groups

If $e=0$ write $D=e_0$. Group the exceptional sites by their projective
lines in (5). All these lines go through $[e_0]$. Choose one
representative $e_C$ for each group direction modulo $Fe_0$.
Then
$$
               w(x)=e_0 u(x)+e_C v_C(x)\quad (x\in C),
$$
where $v_C$ is nonzero throughout $C$ and zero outside it.
The ordinary sites use just $e_0u$. Each group has at most $s$
sites because $P(x)e_C=0$ there and $P e_C$ is not identically
zero. A label other than $[e_0]$ is on exactly one such line and
can hit exceptional sites only in its own group. A label at
$[e_0]$ hits no exceptional site. Indeed $P B_i=0$ for that label
so $B_i$ takes values along $e_0$.

In fact the group directions are independent modulo $Fe_0$. Each
$v_C$ belongs to $\mathcal X$ modulo codewords. On a mask meeting
$C$, apply a functional killing $e_0$ and taking value one on
$e_C$ to the original vector word after the subtraction. On the
other masks the group word is zero. This proves membership by the
definition of $\mathcal X$. The group words are independent modulo
codewords by disjoint support and $z<N+1$, the minimum distance.
Every basis row lies in the span of $u$ and the group words.
Also the directions together with $e_0$ span the full coordinate
space by independence of the basis rows. In coordinates with
$e_0$ first, the last $r-1$ rows are combinations of group words
and are independent. To see there are at most $r-1$ group words,
$u$ cannot be in their span modulo codewords. Otherwise on every
mask meeting a given group the projective point would be fixed
by that group alone, allowing at most $z+1<M$ labels. This proves
the independence assertion and gives exactly $r-1$ groups.

Normalize the labels on group $C$ to $e_C+\alpha e_0$. For any
such label $i$ and site $x$ in a different group $C'$, one necessarily
has
$$
          \left[e_{C'}+\frac{u(x)-g_i(x)}{v_{C'}(x)}e_0\right]
                         \ \text{among the selected points}.   \tag{6}
$$
Indeed $\langle c_i,w(x)-e_0g_i(x)\rangle$ is the enlarged
restriction plane. Both generators suffice by subtracting the
polynomial explanation, and its rank is two. By the secant theorem
it contains another selected point. Independence of the group
directions makes (6) the only possibility. This is a simultaneous
restriction across **every** pair of groups, even with no
coincidences of their physical locations.

## Verification boundary

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaMovingLabels.lean)
checks the finite avoidance step, the common correction identity,
and the field and degree comparisons. The module construction,
specialization at rank drops, geometric application of the projection
and classification of groups are written proofs. Neither the secant
condition by itself nor (5) settles the original threshold. With
$r=2$ the secant condition is automatic and there can be fewer than
two short rows. A method that only studies the constant-direction
case must still explain why a general extremizer would have that form.
