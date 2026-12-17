# How many labels can be indispensable?

The [duality theorem](mca-locator-duality.md) gives many
disjoint ways to certify that a family cannot be split into
two families of lower degree. It is natural to look for a
small configuration responsible for each obstruction. The
[omitted-point construction](mca-locator-duality.md#6-a-certificate-need-not-come-from-any-small-triangle)
shows that a triangle will not suffice. The actual worst
case is considerably larger.

Here is a sharp answer for the **inclusion-minimal support**
of a certificate. It comes with a recognition result. At
equality the masks belong to just two or three classes.
Within a class one site moves and all the other hits are
fixed. The linear factor needed to reveal those fixed hits
is forced by the fact that every label is indispensable.

## 1. The sharp result

Use $n=2^{30}=2k$, $N=n-k$, distinct finite challenges,
and any injective grid over the BLS scalar field. Suppose
that the full masks $S_i$ are genuine at scores
$s_i\ge A=k+J$. A certificate is a solution of
$$
 \sum_i a_iQ_i(1,t_i)=0,\qquad
 \sum_i a_iQ_if_i=Z_G,\qquad \deg a_i\le s_i-k+1,               \tag{1}
$$
where $Q_i=Z_{G\setminus S_i}$ and $f_i$ is the folded
message of degree below $k$.

Among all families admitting (1), the largest possible
size of a minimal support is
$$
                        b_*=2N+1-4J .
$$

| Minimum score $A$ | $J$ | $b_*$ |
|---:|---:|---:|
| 553650579 | 16779667 | 1006623157 |
| 553650580 | 16779668 | 1006623153 |

The upper bound applies to every inclusion-minimal support.
The examples attain it even as the **minimum** cardinality
of a support for the given family. They use only about a
billion labels, far below the prize population. No large
population or maximality of total excess is assumed here.

At equality, within the minimal family all $s_i=A$.
There are two or three different fixed sets $B_j$ of size
$A-1$. Each actual mask is $B_j\cup\{x_i\}$ with
$x_i\notin B_j$. Within a class the $x_i$ are distinct.
Both received rows are explained by polynomials of degree
below $k$ on each $B_j$. The complementary locators
$Z_{G\setminus B_j}$ span a pencil. If there are two
classes the complements are disjoint. If there are three,
their pairwise intersections coincide and every site in
that common intersection is added back exactly once by
each class.

## 2. The price of an indispensable coordinate

Restrict to a minimal family of size $b$. We may assume
$b\ge b_*$ in proving the bound and classifying equality.
Use $e_i=s_i-k$ and the spaces $K_j,W_j$ and dimensions
$w_j$ of [locator duality](mca-locator-duality.md#1-an-exact-duality-on-arbitrary-masks).
Work over the algebraic closure. Linear systems do not gain
consistency on extension, so minimality persists.
Homogenize coefficients in degree $e_i+j$. Denote binary
forms of degree $v$ by $R_v$ and put $c_j=w_j-w_{j-1}$.

The linear functional $\Phi$ defined by the second equation
of (1), with right side $\Phi(a)Z_G$, is nonzero on $K_1$.
For each $i$ it factors through the $i$-th coordinate alone,
$$
               \Phi(a)=\ell_i(a_i),\qquad
               0\ne\ell_i\in R_{e_i+1}^* .                    \tag{2}
$$
Indeed it is zero on the kernel of that projection by
minimality. Extend the induced functional arbitrarily.
Every $u\in K_0$ thus satisfies
$$
                 \ell_i(Xu_i)=\ell_i(Zu_i)=0
$$
where $Z$ is the homogenizing variable. Let $r_i$ be the
rank of these two tests on $R_{e_i}$. It is one or two.
It is one exactly when $\ell_i$ is proportional to
evaluation at a point $y_i$ of the projective line. A
dependence means that $\ell_i$ annihilates the multiples
of a linear form, a codimension-one space. Call such
indices marked.

The evaluated image $K_j(y)$ has codimension $c_j$ in
the label coordinate space for $j=0,1$. Its kernel of
evaluation is the linear form vanishing at $y$ times
$K_{j-1}$, and the assertion follows by rank-nullity.
The same dimension holds over the rational function field
at a generic point. In particular $c_1\ge2$ from the
locator equations and two distinct labels. Also
$c_0-c_1\ge1$ by the perfect pairing.

Choose pivot coordinates $P$ of $K_0$ at the generic
point, $|P|=b-c_0$. Projection on them is injective on
the polynomial relation space. By (2) the dimension of
each projected coordinate is at most $e_i+1-r_i$. Hence
$$
 \begin{split}
     w_0&\ge \sum_{i\notin P}(e_i+1)+\sum_{i\in P}r_i\\
         &\ge b+Jc_0+\#\{i\in P:r_i=2\}.                       \tag{3}
 \end{split}
$$
If $c_1\ge3$, then $c_0\ge4$ and
$w_0=w_1-c_1\le2N+1$. This gives $b\le b_*$.

## 3. Why two remaining constraints cannot give equality

Suppose $c_1=2$. We show that at most $k+2$ labels can
be marked. Here the distinction between a grid point and
a point elsewhere in the projective line matters.

For a marked label $i$ the coordinate $a_i(y_i)$
determines $\Phi(a)$. At $y=y_i$, evaluation of $K_1$
has the largest possible image, of dimension $b-2$.
The following describe the two equations for that image.

* Off the grid, use the two locator rows evaluated at
  $y$. All $Q_i(y)$ are nonzero, including at infinity
  in homogeneous coordinates.
* At a grid point with at least two hits use the two
  rows as they stand. They are supported on the hits,
  with independent columns on every pair of hits.
* With no hit divide both rows by $X-y$ before evaluating.
  With a single hit $j$, use the first row as it stands
  and divide the second minus $t_j$ times the first by
  $X-y$. The first equation then kills coordinate $j$.
  The second has a nonzero coefficient at every miss.

These equations hold for all evaluated relations and are
independent, which proves sufficiency by the dimension.
At a finite grid point the functional $\Phi$ on evaluated
relations is represented by the row
$$
         \left(\frac{Q_j(f_j-U-t_j V)}{Z_G}(y)\right)_j,
$$
with $U,V$ polynomial representatives of the received rows.
The quotient is taken before evaluation. At every miss this
row has a nonzero coefficient. Off the grid the representing
row is instead $(Q_j(y)f_j(y)/Z_G(y))_j$ with homogeneous
evaluation where needed.

Two different marked labels cannot have the same parameter.
Otherwise a vector supported on just those two coordinates,
both coefficients nonzero, would lie in the span of the
two equations. Where all columns are present, a nonzero
combination has at least $b-1$ nonzeros. With one hit it
has either support one or at least $b-1$. With at least
two hits and a miss, a two-coordinate combination could
use only hits, but $\Phi$ is nonzero on the unit vector
of each miss. Neither hit coordinate can represent it.

Finally fix a triple of labels for which the determinant
of the columns $(1,t_j,f_j)^\top$ is not identically zero.
Such a triple exists by (1). For a marked index outside
this triple its parameter is a root of the determinant.
Here is a way to see this uniformly. Take scalars $d_j$
on the triple annihilating $1,t$ by summation, chosen so
$\sum d_j f_j$ is that determinant. The polynomial relation
with coordinates $d_j Z_{S_j}$ on the triple and zero
elsewhere has zero locator sum. Although its degree may
exceed the caps, its value at $y$ satisfies the two local
equations just described. Its value under the representing
row is exactly $\sum d_j f_j(y)$ by polynomial cancellation.
At infinity this uses the top homogeneous coefficients.
Since the marked coordinate is zero, this value is zero.
The degree-$k-1$ root bound now gives at most $k+2$
marked labels in all.

Using $c_0\ge3$ in (3) and $w_0\le2N+2$ gives
$$
                    2b\le2N+k+7-3J<2b_* .
$$
This finishes the upper bound.

## 4. Equality makes the relations constant after division

Now let $b=b_*$. Every inequality in Section 2 is an
equality, for **every** generic choice of pivot coordinates,
and
$$
         c_0=4,\qquad c_1=3,\qquad w_0=2N+1,\qquad w_1=2N+4 .
$$
Each coordinate can be left out of some pivot set. Otherwise
its unit vector would belong to the generic image of $K_0$,
which is impossible in the kernel of the two locator rows.
Thus every $e_i=J$ by equality in (3).
Full rank $w_1$ also gives double coverage on this very
support. Evaluating $W_1$ at a grid point gives all pairs
of scalars, so at least two labels must hit.

Each coordinate that can be a pivot is marked. Choose its
linear form $\theta_i$ vanishing at $y_i$. The coordinates
that cannot be pivots are identically zero on $K_0$. For
these choose $\theta_i$ with its root outside the grid.
Put
$$
               P_i=\theta_i Q_i,\qquad
               F_0=\deg P_i=N-J+1 .
$$
The common degree is understood homogeneously. Dividing
$u_i$ by $\theta_i$ for $u\in K_0$ gives tuples of forms
of degree $J-1$. Their projection onto fixed pivot coordinates
is injective and has dimension $(b-4)J$, so it is surjective.

We claim
$$
                   \dim\langle P_i(1,t_i):i\in I\rangle\le4.    \tag{4}
$$
This is a **constant** span. Indeed the divided tuple space
is a graph over its pivots even over the rational function
field. Its generic rank remains $b-4$ because division is
an invertible diagonal change there. For each pivot in turn,
dehomogenize and prescribe 1 there and 0 at the other
pivots. Also prescribe $X^{J-1}$ there and 0 at the others.
By uniqueness in the rational graph the second lift is
$X^{J-1}$ times the first. Every entry of either lift has
degree at most $J-1$, so the first lift is constant.
These $b-4$ independent constant tuples give relations on
the columns in (4).

### Why the polynomials themselves span a pencil

Write $r=\dim\langle P_i\rangle$ and take coefficient vectors
$p_i$ in a basis. If $D$ is the row space of these columns,
(4) says $\dim(D+tD)\le4$, where multiplication by $t$ is
coordinatewise. Thus $r=4$ would make $D$ invariant under a
diagonal matrix with distinct entries. Since there is no
zero column, polynomial interpolation in that matrix puts
every coordinate vector in $D$, impossible.

If $r=3$, two independent constant linear equations on the
columns $(p_i,t_i p_i)$ give a two-by-three pencil of rows
linear in $t$ annihilating $p_i$ at each $t_i$. Its generic
rank is two. Otherwise the rows are rationally proportional.
A primitive common polynomial row of degree one would leave
only constant multipliers, contradicting independence.
A constant common row would have two independent scalar
linear multipliers, which have no common zero. That row
would annihilate every $p_i$, contradicting spanning.

The cross product is therefore a nonzero polynomial vector
of degree at most two. Except for at most two labels it
represents $p_i$ at $t_i$. Call this set of at least $b-2$
labels the bulk. At any grid point where some bulk $P_i$
is nonzero, at most two bulk polynomials vanish, by testing
the cross product against evaluation there. Let $h$ count
the grid points where they all vanish. Every $Q_i$ has
$N-J$ different grid roots, so
$$
                 (b-2)(N-J-h)\le2n,\qquad h\ge N-J-2 .
$$
Each bulk $Q_i$ can omit at most one of these $h$ roots.
Each also has at most $F_0-h$ roots outside them. Hence
three bulk masks share at least
$n-h-3(F_0-h)\ge A-7>k$ hits.

Any set of labels whose every triple shares $k$ sites has
messages on one affine line. Fix any two and interpolate
affinely in the challenge, using the shared sites to force
each third polynomial. The two polynomials defining the line
explain the received rows wherever two labels of this set
hit. In particular they agree jointly on at least $k$ sites.
Every genuine label needs its own discrepancy site, so
there are at most $n-k$ labels, contradicting $b-2>n-k$.
The same argument excludes $r=1$ because then all $P_i$
are proportional. This proves $r=2$.

### Why only two or three classes survive

Group by the projective polynomial $[P_i]$ and let $h$ now
count the grid roots common to the pencil. The root sets of
distinct classes intersect exactly in these $h$ sites.
Two distinct labels cannot have identical full masks because
their folds would give a joint explanation there.

Each common root has at least **three** beneficiaries.
Indeed double coverage was proved above. If precisely two
labels hit there, both their coefficients in every element
of $K_1$ must vanish there by the two independent locator
equations. But for any beneficiary at a common root $x$
one has $Q_i(x)\ne0$ and $\theta_i(x)=0$. That coordinate
is marked at $x$, so (2) forbids its vanishing for a
certificate. Each label hits at most one common root because
$\theta_i$ is linear. Hence $3h\le b$.

Each class polynomial has at least $N-J$ grid roots. Four
classes would give $4(N-J)\le n+3h$. Even the slightly
weaker calculation here is instructive:
$$
             4(N-J)=2n-4J,\qquad n+b=2n+1-4J .
$$
One must use the extra root from at least two nonsingleton
classes to contradict this inequality.

To account for this, first exclude five classes:
$5(N-J)\le n+4h$ would contradict $3h\le b_*$.
If there are four, at least two are nonsingletons. Indeed
each class has at most $n-k$ labels by the same affine-line
argument, as its members hit the complement of the roots
of its polynomial. A nonsingleton polynomial has **exactly**
$F_0=N-J+1$ distinct grid roots. If it had just $N-J$,
all its $Q_i$ would have the very same roots and hence the
masks would be identical. The two extra roots now give
$4(N-J)+2\le n+3h\le n+b_*$, impossible.

There are two or three classes. At most one label of a given
class can hit a given common root. Indeed two such labels
divide the same polynomial by the same linear factor,
giving identical masks. Thus in the two-class case there
are no common roots, and in the three-class case every
common root receives one hit per class. With two classes
each must be a nonsingleton by the affine bound. With three
classes $3(N-J)\le n+2h$ forces $h>1$, so again each is
a nonsingleton. Taking $B_j$ to be the complement of the
$F_0$ roots of each class polynomial now proves all the
claims in Section 1. Two labels in the class give the
joint polynomial explanations on $B_j$.

## 5. Attaining the bound on the actual grid

Write
$$
        H=k-2J+2,\qquad G=C\sqcup U\sqcup V,\qquad
        |C|=k-H,\qquad |U|=|V|=(k+H)/2.
$$
Use $Z_C$ for the common vanisher, set $T=X-z$ and
$P=T^{H-1}$. Receive the zero pair on $C\cup U$ and
$Z_C(P,1)$ on $V$. At each of $H+2$ chosen sites in
each of $U,V$, take label $t_x=-P(x)$. We will choose $z$
with $P$ injective on $G$.

* For $x\in V$ the zero message hits $C\cup U\cup\{x\}$.
* For $x\in U$ the message $Z_C(P+t_x)$ hits
  $C\cup V\cup\{x\}$.

These are the full masks. The listed messages have degree
below $k$. Each score is $A$ and the disagreement at $x$
with the joint explanation on the large region makes each
label genuine.

Recall from [duality](mca-locator-duality.md#1-an-exact-duality-on-arbitrary-masks)
that (1) is impossible exactly when the received pair
can be written $a+Tb$ with both pairs compatible in dimension
$k-1$. The replacement of $X$ by $T$ does not change the
space of splits.

On any selection containing two labels from each region, $b$
must agree with a polynomial pair on each large region.
Subtract its first global explanation from $b$ and add $T$
times this explanation to $a$. Here this adjustment to $a$
needs a degree check. On the first region the given received
pair is zero, so $a$ there is the negative of $T$ times that
same pair. Interpolation on at least $k$ sites shows that
the product already has degree below $k-1$. This makes the
adjustment legitimate.

Thus $a,b$ vanish on $C\cup U$, and on $V$ we must have
$$
      b=Z_C(p,q),\qquad a=Z_C(P-Tp,1-Tq).
$$
Indeed all explaining polynomials on the second region
vanish on $C$ and the identity between them holds
polynomially by interpolation. The degree bounds give
$p$ monic of degree $H-2$ and $\deg q\le H-3$.
The extra sites say exactly that
$$
                            p(x)-P(x)q(x)=0.                     \tag{5}
$$
Conversely these formulas give a split whenever (5) holds,
even if one region supplies fewer than two selected labels.

The possible $p-Pq$ are exactly the polynomials in $T$
of degree at most $2H-4$ with coefficient of $T^{H-2}$
equal to one. Split the polynomial before the term of
degree $H-1$ to see this. Consequently any $2H-3=b_*$
selected sites preclude a split. They necessarily include
two from each region.

Choose $z$ so that for every $(2H-4)$-subset $B$ of
the $2H+4$ selected sites,
$$
                       [T^{H-2}]Z_B(T+z)\ne0 .
$$
Each test is polynomial of degree $H-2$ in $z$ with leading
coefficient $\binom{2H-4}{H-2}$ nonzero in the BLS field.
Injectivity of $P$ also excludes at most $H-2$ shifts per
pair of sites, by cancellation of the top term and the
nonzero next coefficient. The total exclusions are bounded by
$$
      (H-2)\left(\binom{2H+4}{8}+\binom n2\right)<2^{254}<p .
$$
Every smaller selection extends to such a $B$. Rescale
its vanisher to give the required middle coefficient and
obtain a split. This proves sharpness.

In fact the entire $2H+4$-label family has a unique compatible
pair modulo global codewords and scaling. Subtract the first
global explanation as before, now at dimension $k$. The
second pair is $Z_C(p,q)$ with both degrees below $H$,
and $p-Pq$ vanishes at all selected sites. Its degree is
at most $2H-2$, so $p=Pq$ and $q$ is constant. This also
shows that uniqueness by itself does not force a small
certificate.

## 6. The three-class alternative is real

Take $d=n/4=2^{28}$, $h=d-J+1$. Write $Y=X^d$ and split
the BLS grid into its four fibers at $y_1,y_2,y_3,y_4$.
Let $U_j$ denote the first three fibers. In the fourth put
$J-1$ points in $C$ and the other $h$ points in $E$.
The class cores are
$$
                  B_j=C\cup\bigcup_{i\ne j,\ i\le3}U_i .
$$
The common roots of their complementary locators are $E$.
These locators are $Z_E(X)(Y-y_j)$.

For each $j\le3$, let $L_j$ interpolate $Y^2$ by a polynomial
of degree at most one on the other two of the first three
values. Thus
$$
          Y^2-L_j(Y)=\prod_{i\ne j,\ i\le3}(Y-y_i).
$$
Put $l_j=L_j-L_1$ and $\nu_j=l_j(y_4)$.
Then $l_1=0$ and the three $\nu_j$ are distinct since the
difference of two different secants vanishes at their shared
point only.

Use $T=X-z$ and $P=T^{h-1}$. On $C$ put the zero record.
On the first three fibers receive
$$
                 Z_C(X)(Y^2-L_1(Y))(P,1).
$$
The joint polynomial pair on $B_j$ is
$$
                 W_j=Z_C(X)l_j(Y)(P,1),                         \tag{6}
$$
of degree at most $J-1+d+h-1=k-1$.
Each label in class $j$ uses the corresponding fold of (6).

Choose $h-3$ sites altogether in $U_1\cup U_2\cup U_3$.
Each such $x\in U_j$ supplies one class-$j$ challenge
$-P(x)$. At each $x\in E$, choose a record
$Z_C(x)(\alpha_x,\beta)$ with $\beta$ distinct from all
three $\nu_j$ and $\alpha_x\ne\beta P(x)$. Each class gets
one challenge
$$
                  t_{j,x}=\frac{\nu_j P(x)-\alpha_x}{\beta-\nu_j}.
$$
At the same site these challenges are distinct by the condition
on $\alpha_x$. Choose the free intercepts successively to avoid
every earlier challenge **and every value $-P(y)$ with $y\in G$**,
including unselected sites. The latter exclusion prevents
accidental extra hits on the first three fibers. At most
$3(b_*+n)+1<p$ values are forbidden per site.

Choose the shift $z$ so $P$ is injective on the grid.
Now every selected challenge hits exactly its core and one
extra site. Each extra site disagrees with the corresponding
joint pair. This gives
$$
              b=3h+(h-3)=4h-3=b_*
$$
genuine labels of score $A$.

### One scalar condition per site

Suppose a split $w=a+Tb$ exists for these labels, using $b$
here for its second received pair. Each core has at least two
labels, so both shorter pairs have joint explanations there.
Subtract the first explanation for $b$ as in Section 5.
The explanations of $b$ must be
$$
                       Z_C l_j(Y)(p,q)                          \tag{7}
$$
for one polynomial pair of degree at most $h-2$.
Indeed the second and third explanations vanish on $C$
and the respective intersections with the first core,
including $U_3$ and $U_2$ respectively. Dividing by
$Z_C l_2$ and $Z_C l_3$ therefore gives two pairs of the
stated degree. They agree on $U_1$ since the two secants
coincide there and $l_2(y_1)=l_3(y_1)\ne0$. As $d>h-2$,
the quotients coincide everywhere.

The degree condition for $a$ gives $p$ monic of degree
$h-2$ and $\deg q\le h-3$. At each chosen site of the
first three fibers the extra hit forces $p(x)=P(x)q(x)$.
At $x\in E$, all three labels require a single pair
$(a',b')=b(x)/Z_C(x)$ satisfying
$$
       a'+t_{j,x} b'=\nu_j(p(x)+t_{j,x}q(x))\qquad(j=1,2,3).
$$
This too is equivalent to $p(x)=P(x)q(x)$.
In fact the quadratic
$$
     (a'+t b')(P(x)+t)-(\alpha_x+t\beta)(p(x)+t q(x))
$$
vanishes at three distinct challenges. At $t=-P(x)$ it
gives the required condition. Conversely use
$(a',b')=q(x)(\alpha_x,\beta)$ when the condition holds.

There are exactly $h+(h-3)=2h-3$ required roots of $p-Pq$.
Its coefficient of $T^{h-2}$ is one and its degree is at
most $2h-4$. Thus the full family has a certificate.

Deleting a label in the first three fibers drops its one
condition. Deleting a label at a point of $E$ leaves only
two distinct challenges there, which the two free record
entries of $b$ can always meet. In either case choose $p-Pq$
to be the rescaled vanisher of the other $2h-4$ required
roots, then recover $p,q$ as in Section 5. On the cores
use (7). At points in $E$ use the just-constructed records
and set $a=w-Tb$ globally. This gives both shorter folded
explanations on every surviving mask.

The required nonzero middle coefficients for these
$2h-3$ vanishers are ensured in the original choice of $z$.
Each excludes at most $h-2$ shifts, so even with the
injectivity conditions this costs less than the field
budget in Section 5. Thus deletion of **any** label destroys
the certificate. This realizes the other equality pattern
on the same smooth grid.

### Exactly which grids allow three classes?

For either target, the criterion is that the grid contain three
disjoint $d$-sets $U_1,U_2,U_3$ whose monic vanishers span a
pencil, with
$$
                       184550194\le d\le276825289 .
$$
Indeed, in the classification divide the three class polynomials
by the vanisher of their common roots $E$. The three remaining
root sets are disjoint and the pencil relation persists. Write
$r=J-1$. Let $C$ be the sites in all three cores. There are
$$
 |E|=k-r-d,\qquad |C|=k+r-2d,\qquad
 s=b_*-3|E|=3d-k-r-3
$$
where $s$ counts labels with an extra hit outside $E$.
Nonnegativity of $s,|C|$ gives precisely the stated interval.

Conversely, partition the remaining sites into $C,E$ with
these sizes and write $F_i=Z_{U_i}$. Put
$F_3=\lambda F_1+\gamma F_2$, where both scalars are nonzero.
Use $h=d-r$ and replace the three polynomials $l_j(Y)$ in
(6) by
$$
                          0,\quad F_3,\quad\gamma F_2 .
$$
On $U_i$ the other two polynomials have equal values, distinct
from the $i$-th. Use their common value times $Z_C(P,1)$ as
the record there. On $E$ the three values are pairwise distinct.
Use them for the $\nu_j$ at that site, choosing $\beta$ to
avoid all $3|E|$ values. Take $s$ distinct markers anywhere in
the three disjoint sets, with the same exclusions as above.
Every class has at least $|E|\ge2$ labels.

The split argument uses only the three indicated differences
and $d>h-2$. For example the second and third short explanations
are divisible by $Z_CF_3$ and $Z_C\gamma F_2$ respectively,
and the quotients agree on $U_1$. The degree calculation is now
$|C|+d+h-1=k-1$, and the number of scalar conditions is
$|E|+s=2h-3$. Thus the same root and deletion tests apply.
This proves sufficiency without a fourth split member.

## 7. What the result decides

The support size of an obstruction and the population in a
received pair are different quantities. Even a unique compatible
pair at exactly the BLS score can require more than a billion
labels to witness its failure to split. The equality theorem
restricts what the received rows can look like if such a
maximal support occurs. It does not imply that a maximum of
total excess has a support of that size, nor does it bound
the number of other labels those same received rows can have.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaMinimalCertificates.lean)
checks the rank inequalities given the pivot and marked-label
bounds, the constant-lift step, the numerical exclusions for
the quadratic image and four or more classes, the region sizes,
the pencil degree interval, the field budget, the middle coefficient and the quadratic
identity for three simultaneous hits. The derivation of the
rank bounds, pencil classification and passage from the
constructions to minimal certificates are written proofs.

The [direct replay](../../../scripts/probes/probe_mca_minimal_certificates.py)
uses a 32-point smooth grid in the prime field of order 65537
with $k=16,J=3$. For both constructions it checks the actual
folded values, leading coefficients, full masks and failures
of joint interpolation. It computes $w_{-1},w_0,w_1$ as
$29,33,36$ and verifies that adjoining the leading coefficient
test increases the last rank by one on all 21 labels but not
after any of the 21 single deletions. At production size it
checks the two cardinalities and field-size inequalities.
