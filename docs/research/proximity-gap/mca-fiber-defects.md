# When the positions of the missing hits can move

A putative extremal family may resemble a family on a much
smaller grid. There are two ways the resemblance can fail.
At a site of a selected fiber the fold might **miss**, or at a
site of an unselected fiber it might **hit**. Call the first
discrepancy a hole and the second an extra hit. Count sites
regardless of how many labels are involved.

These failures play dual roles. A hole specifies a vector in a
space of dimension equal to the fiber size. An extra hit specifies
a linear functional on that space. Consequently the only data
needed to transport all these conditions by a change of basis are
their pairings up to row and column scalings. One extra site
permits every rearrangement within fibers. A rectangle of four
incidences can already remember a cross ratio.

At a maximum of total excess the same pairing gives a count.
On the BLS grid of size $2^{30}$ use the 256 fibers of
$X^{2^{22}}$. Suppose each nominal mask has at least 133 fibers
and loses at most 16,912 sites. Losses may be completely different
from mask to mask. Write $b$ for the number of sites with any
extra hit, $h$ for the number with any hole. For $b\le2^{22}-2$
we obtain
$$
                         1\le h\le 1+49b.
$$
With no extras, **one site accounts for all the losses**.
With one extra, there are at most 50 such sites, or at most
49 if the extra site is not a common hit and has no hole.
In this latter case its entire fiber has no holes.

The 133-fiber approximation is a serious assumption at either
target agreement. The [known large construction](mca-concurrent-lines.md)
starts from smaller cores and can distribute its extra sites
across many fibers.

## 1. A common coordinate space for all the fibers

Take a grid of $s$ complete unramified fibers of a rational map
$\phi=P/Q$ of degree $d$ over the field $K$, with $Q$ nonzero on
the grid. All sites are distinct finite points. Use dimension
$k=d\ell$, $1\le\ell<s$, and distinct challenges $t_i$.
A nominal mask $T_i$ is the inverse image of a subset $I_i$
of the $s$ quotient values. The actual full mask is $S_i$.
Set
$$
 H=\bigcup_i(T_i\setminus S_i),\qquad
 B=\bigcup_i(S_i\setminus T_i),\qquad h=|H|,\quad b=|B|.
$$
The two unions can overlap. Within each fiber retain the list
of labels responsible for each kind of exceptional incidence.

Put $E=K[X]_{<d}$ and let $e_x$ be evaluation at $x$ on $E$.
Represent a scalar word by an element $v_y\in E$ at each
quotient value $y$, interpolating the physical word divided by
$Q^{\ell-1}$ on that fiber. By the
[coordinate lemma](mca-simultaneous-correction.md#the-coordinate-system-on-a-complete-fiber)
a word belongs to $C_k$ precisely when $y\mapsto v_y$ is an
$E$-valued polynomial of degree below $\ell$. In particular
**every** fixed invertible linear map of $E$ induces an
automorphism of the ambient word space preserving the code.
It need not be a Hamming isometry.

For a site $a$ write
$$
              u_a(X)=\frac{P(X)Q(a)-P(a)Q(X)}{X-a}.
$$
This is nonzero at $a$ and zero on every other site of its
fiber. Any at most $d$ such vectors are independent by the
Bézout matrix argument in the coordinate lemma. Any at most
$d$ evaluations are independent by interpolation.

For a scalar word the condition of vanishing on $S_i$ has
exactly the following description in these coordinates.

* At $y\in I_i$ the vector belongs to the span of $u_a$
  over the holes of that label in that fiber.
* At $y\notin I_i$ it is killed by $e_x$ at each extra
  hit of that label in that fiber.

This description works equally for discrepancies from
polynomials and for each row of a proposed joint explanation.

## 2. Transport of the defects

Assume $h,b\le d$. Prescribe an arbitrary permutation of each
fiber, giving new sites $a',x'$ for the exceptional positions.
Define the rectangular matrix
$$
               D_{xa}=e_x(u_a),\qquad x\in B,\ a\in H ,
$$
and its relocated version $D'_{xa}=e_{x'}(u_{a'})$. There
is an automorphism $M$ of $E$ with
$$
 Mu_a=\lambda_a u_{a'},\qquad e_{x'}M=\mu_x e_x
$$
for nonzero scalars if and only if
$$
                   D'_{xa}\lambda_a=\mu_x D_{xa}              \tag{1}
$$
for all $x,a$.

Necessity follows by evaluation. For sufficiency let $U$ be
the span of the specified vectors and $L:E\to K^B$ the map
of the specified functionals scaled by $\mu_x$. Use $U',L'$
for the new vectors and unscaled new functionals.
The prescribed isomorphism $M_0:U\to U'$ obeys $L'M_0=L$.
Extend its restriction on $U\cap\ker L$ to an isomorphism
$\ker L\to\ker L'$ by extending bases. The kernels have the
same dimension by surjectivity. The two maps agree on the
overlap and give an isomorphism on $U+\ker L$. Complete it
using lifts on both sides of the same basis of a complement
of $L(U)$ in $K^B$. This proves (1).

Apply $M$ to both received words and to all folded messages.
The new masks include every prescribed hit. Failure of a joint
explanation on the relocated masks is preserved in both
directions by applying the inverse map to the two discrepancies.
Thus genuineness survives even if a full mask grows. At an
unrestricted [maximum of total excess](mca-excess-rigidity.md#1-total-agreement-above-the-dimension)
there can be no new hits, since each would increase the
objective with the same labels. In particular the full
incidence pattern is transported exactly there.

The zero pattern of $D$ is fixed. A zero means distinct
points in the same fiber. On the bipartite graph of nonzero
entries, (1) is solvable precisely when the alternating
product of $D'_{xa}/D_{xa}$ around every cycle is one.
Assign the scalars recursively on a spanning forest. Each
remaining edge tests the equality along its fundamental
cycle. In particular **if this graph is a forest, every
within-fiber permutation works**. This covers $b=1$ or
$h=1$ even with an overlapping position.

If the hole fibers and extra fibers are disjoint and
$h,b\ge2$, the graph is complete bipartite. In a rectangle
the numerator $P(x)Q(a)-P(a)Q(x)$ equals
$Q(x)Q(a)(\phi(x)-\phi(a))$. The factors involving $\phi$
are unchanged by relocation and the other factors cancel
in the alternating product. Thus the test is exactly that
all the mixed cross ratios
$$
       \frac{(x-a)(z-c)}{(x-c)(z-a)},\qquad x,z\in B,\ a,c\in H
$$
are preserved. Equivalently, a single fractional linear
map carries all the marked points to their new positions.
Indeed fix two holes and one extra. The unique projectivity
on that triple determines each other extra by its cross
ratio, and then two extras and one hole determine all the
remaining holes. Conversely a projectivity preserves every
cross ratio. Rectangles suffice since each unassigned edge
can be tested against one reference row and column.
This characterizes the stated change of coordinates. It
does not classify every code automorphism preserving a
particular list of masks.

## 3. Uniqueness limits the total number of holes

Assume from now on that $|I_i|\ge t\ge\ell+1$ for all $i$,
$h\le d$, $b\le d-2$. Assume at least two actual hits at
each site, and that the given pair spans a **one-dimensional**
space of compatible pairs modulo $C_k^2$ for the actual masks.
These last two properties follow at the
[excess maximum](mca-excess-rigidity.md#3-consequences-of-uniqueness).
Every quotient value has at least two nominal beneficiaries,
since its fiber contains a site outside $B$.

For $j=\ell,\ell+1$ let $V_j$ be the vector space of quotient
received pairs compatible with every $I_i$ in dimension $j$,
modulo pairs of global codewords of that dimension. There are
unique interpolants on each $I_i$.

**First, $V_\ell=0$.** Otherwise take a nonzero class, pull it
back with the factor $Q^{\ell-1}$, and multiply the received pair
and its interpolants by $Z_B$ or by $XZ_B$. These are two
independent multipliers in $E$. Both results meet every actual
mask because the extra sites are zero. They are independent
modulo global pairs by the coordinate description in Section 1.
This contradicts uniqueness.

Extend the $u_a$ for $a\in H$ to a basis of $E$ and take
coordinates of the two received rows and all messages.
Each coordinate outside the specified vectors has no nominal
discrepancies, hence gives a global codeword pair by $V_\ell=0$.
Subtract those channels. The corresponding messages subtract
as well by interpolation. Each remaining channel $a$ gives
quotient rows $w_a$ and quotient messages $g_{ia}$ of degree
below $\ell$ with possible nominal errors only at $y_a=\phi(a)$.
Write $\lambda_i=(1,t_i)$. Put
$$
                   \Delta_{ia}(y)=g_{ia}(y)-\lambda_i w_a(y).
$$
The channel $w_a$ is nonzero modulo global pairs. Otherwise
on each mask at least $t-1\ge\ell$ good values would force
$g_{ia}$ to equal the global fold identically. But some
$\Delta_{ia}(y_a)$ is nonzero by the definition of a hole
and the fact that $u_a(a)\ne0$. In particular $h\ge1$.

Now **vary all the channels independently**, multiplying the
$a$-channel by a scalar $v_a$. On nominal fibers these changes
can only affect the original holes. For each $x\in B$ the
extra hits impose the linear map
$$
        L_x(v)=\left(\sum_{a\in H} v_a D_{xa}
                      \Delta_{ia}(\phi(x))\right)_{i:x\in S_i\setminus T_i}.
$$
The constant vector of ones is in every kernel. The joint
kernel is exactly the constants, since the channels are
independent modulo global pairs and the actual compatible
space has dimension one there. Thus
$$
                h-1=\operatorname{rank}(L_x)_{x\in B}
                    \le\sum_{x\in B}\operatorname{rank}L_x.       \tag{2}
$$
In particular if $b=0$ then $H=\{a\}$. Modulo global pairs
the entire example is a single channel $u_a$. Every other
point of its fiber is a common hit. After removing the
two affine components of the messages in the challenge,
all remaining messages have the form
$u_a Q^{\ell-1}g_i(\phi)$, so their ratios descend to $K(\phi)$.

### The extra sites see a small quotient space

Let $W_a$ be the class of $(Y-y_a)w_a$ in $V_{\ell+1}$.
It has interpolants $(Y-y_a)g_{ia}$ on the nominal masks.
Put $W=\langle W_a:a\in H\rangle$, $r=\dim W$. For a
quotient value $y$ define $E_y$ on $W$ to be the vector
of discrepancies of **all** interpolants from their folds
at $y$. Global changes do not affect this vector. Write
$r_y=\operatorname{rank} E_y$. Then
$$
 \operatorname{rank}L_x\le r_{\phi(x)}
           -{\bf1}_{x\notin H,\ x\text{ not a common hit}}.       \tag{3}
$$

Indeed for $a\ne x$, put $y=\phi(x)$. The $a$-column
before restricting to extra labels is
$$
       \left(D_{xa}\Delta_{ia}(y)\right)_i
             = \frac{Q(x)Q(a)}{x-a}\,E_y(W_a).
$$
This includes $y=y_a$. If $x\in H$ then the omitted column
of $L_x$ is the negative sum of the others, so it does not
increase the rank. If $x\notin H$ then the sum of the
unrestricted columns is, up to a nonzero factor, the
actual discrepancy vector there. It vanishes on the extra
labels. Unless every label hits it is nonzero, accounting
for the subtraction in (3).

There is a useful determinant bound
$$
                          r(t-\ell)\le2(s-t).                     \tag{4}
$$
To see it, take $r$ quotient pairs representing a basis of
$W$ and form their $r$ rows of interpolants. Together with
the two constant rows $1,t_i$ these have rank $r+2$ over
$K(Y)$. Here are details of that independence. Evaluate
at an unmarked quotient point over an infinite extension.
A dependence modulo the two constant rows, with scalar
coefficients at that point, would give a nonzero combination
of the pairs whose interpolants there are affine in $t_i$.
Subtract the corresponding constant pair and divide the
messages by the linear factor of that point. Divide the
adjusted rows at the quotient grid by the same factor.
The result belongs to $V_\ell=0$, so the original combination
was global, a contradiction. Extension of scalars preserves
these linear ranks.

Take a nonzero square minor of size $r+2$. At a quotient
value with $u$ nominal beneficiaries among its chosen
columns, subtract the appropriate combinations of the first
two rows from the others. All $u$ columns now vanish below
the first two entries at that value. The determinant has
order at least $(u-2)_+$. Its degree is at most $r\ell$.
Summing gives $(r+2)t-2s\le r\ell$, as claimed.

Combining (2)–(4) proves
$$
          h+\#\{x\in B\setminus H:x\text{ not common}\}
                 \le 1+\sum_{x\in B}r_{\phi(x)}
                 \le 1+br .                                     \tag{5}
$$

### When there is just one extra site

Suppose $B=\{x\}$ and $x\notin H$. For $h\ge2$ no column
of $L_x$ can vanish. Otherwise a single coordinate vector
belongs to the kernel, contradicting uniqueness. Thus no
hole is in the fiber of $x$. In fact any $h-1$ columns are
independent, because every nonzero relation is constant.
Their restrictions already have rank $h-1$, and if $x$ is
not common their unrestricted vectors have rank $h$ by (3)
applied to their own span.

If $h=1$ with sole hole $a$ in the same fiber as $x$, the
single-channel argument makes $x$ a common hit. This proves
the assertion about the whole fiber in the noncommon case.

## 4. Getting a common set from small individual losses

Suppose $|I_i|\ge t$ and each $T_i\setminus S_i$ has
size at most $e$. The masks can have different sizes.
Use the quotient forms
$$
        A_i(X)=Q(X)^{|I_i|-t}
                  \prod_{y\notin I_i}\big(P(X)-yQ(X)\big)
$$
where the product is over unselected grid values downstairs.
They vanish precisely off $T_i$ on the grid, have degree at
most $d(s-t)$, and the pairs $A_i\lambda_i$ have constant
rank $R\le 2(s-t+1)$ since they are homogeneous in $P,Q$ of
degree $s-t$. The
[simultaneous correction proof](mca-simultaneous-correction.md#local-discrepancies-supported-on-a-common-set)
applies with these forms. In detail, expand each pair in a
basis. The same relation among the $A_i f_i$ has degree
below $ds-d(t-\ell)$ and holds away from the holes of the
basis and of the current label. If
$$
                     (R+1)e\le d(t-\ell)
$$
it therefore holds identically. At a site outside the basis
holes, the identity forces the current label to have no
nominal discrepancy either. Hence $h\le Re$.

For $d=2^{22},s=256,\ell=128,t=133,e=16912$ this gives
$h\le248e=4194176<d$. Now (4) gives $5r\le246$ and $r\le49$.
This establishes the opening bounds. For instance, even with
2,450 extra sites the aggregate number of hole sites can be
at most **120,051**. These deductions do not assume the
individual masks lose the same number of sites.

## 5. The field left after introducing extras

Assume $b\ge1$ and the hypotheses of Section 3. There is an
additional restriction on how the messages can break symmetry.
For each message tuple subtract the affine function of $t_i$
through its first two entries, leaving its **residual**. Denote
the physical residual by $F$ and the field generated by ratios
of its nonzero entries by $\mathcal L$, over $K$. Then
$$
 \mathcal L\subseteq K(\phi)
         \quad\text{or}\quad [K(X):K(\phi,\mathcal L)]\le b.       \tag{6}
$$
This is a bound on the degree **after adjoining** $\phi$.

Take a basis of $W$ from Section 3 with residual message
vectors $U_j(Y)$, homogenized to degree $\ell$. They are
independent over $K(Y)$ by the proof of (4). Write the
coordinates of $W_a$ in this basis as $c_{aj}$. The channel
expansion gives
$$
 Z_H F=\sum_j p_j(X)U_j(P,Q),\qquad
 p_j=\sum_{a\in H}Q(a)c_{aj}Z_{H\setminus\{a\}},\qquad
 \deg p_j<h .
$$
In particular some $p_j$ is nonzero. A zero residual would
mean the messages are affine in the labels, and double
coverage would give global received rows. The $p_j$ are
independent by evaluating at $H$ and using the column rank
of $(c_{aj})$.

Set $D=Z_H Z_B$, $g=\gcd(D,p_1,\ldots,p_r)$, $c=\deg g$.
The crucial identity is
$$
                 \sum_j p_j K[X]_{<b}
                     =g K[X]_{\le h+b-2-c}.                     \tag{7}
$$
In $R=K[X]/(D)$ consider a multiplier $\eta$ for which
every remainder $p'_j=\eta p_j\bmod D$ has degree below $h$.
The tuple
$$
                   F'=\frac{\sum_j p'_j U_j(P,Q)}{Z_H}
$$
is polynomial, of degree below $k$, since the numerator
agrees with $\eta Z_HF$ modulo $D$. In particular
$F'=\eta F$ at all extra sites, even those in $H$ where
the modulus supplies a double zero. At all sites outside
$H\cup B$ it satisfies the nominal affine condition.
At $a\in H\setminus B$ the difference $F'-\eta F$ is a
polynomial combination of the $U_j(P,Q)$, hence satisfies
the nominal condition there as well. This last statement
uses divisibility of each $p'_j-\eta p_j$ by $Z_H$.

Thus $F'$ defines compatible messages. At each site take
the affine function interpolating their values on the
beneficiaries. By double coverage these functions are
unique. Uniqueness modulo global pairs implies $F'$ is a
constant multiple of $F$. By rational independence the
vector $p'$ is the same multiple of $p$. Conversely the
constant multiples are possible. The multipliers killing
every $p_j$ are exactly the multiples of $D/g$ modulo $D$.
The admissible multiplier space has dimension $1+c$.

Pair elements of $R$ by taking the coefficient of
$X^{h+b-1}$ in the remainder of the product. This is
nondegenerate by testing a nonzero polynomial against the
complementary monomial to its leading term. Orthogonality to
$1,\ldots,X^{b-1}$ says exactly that the remainder has degree
below $h$, by the same test. So the left side of (7) has
dimension $h+b-1-c$. No reduction is needed on that side
and the indicated containing space has this dimension.

Also $g\mid Z_B$. At a hole outside $B$ a common coefficient
zero would make $F$ a nominally compatible tuple there after
cancelling the factor. Two actual beneficiaries would fix the
affine function, so all nominal beneficiaries would hit,
contradicting fullness. At a mixed site a double coefficient
zero would make $F$ vanish, giving a common hit by double
coverage, again impossible.

Put $m=h-1-c$ and $q_j=p_j/g$. Equation (7) says their
first $b$ shifts span all polynomials of degree below $m+b$.
The ratios $q_j/q_1$ together with $\phi$ generate
$K(\phi,\mathcal L)$ by using a nonsingular minor of the
matrix of residual vectors to solve for the projective
coefficients. If $m=0$, all coefficients are constant and
there is descent. If $m>0$, divide the span identity by
$q_1$. The $m+b$ consecutive powers of $X$ divided by $q_1$
now lie in a space of dimension at most $b$ over the indicated
field, spanned by $1,\ldots,X^{b-1}$. This gives (6).
Moreover the $q_j$ cannot then be all proportional. A
nonconstant ratio among them has degree at most $m<d$ and
cannot belong to $K(\phi)$. For $b=1$ the reduced coefficients
span the complete space $K[X]_{\le m}$.

## 6. A single extra site can destroy symmetry

Work on $\mu_{16}$ in the BLS scalar field with $k=d=4$,
$\phi=X^4$, and choose $a,b_0,c,z$ from the four different
fibers in that order. Put $H_s=u_s/u_s(z)$ for the first
three chosen points. With labels $0,1,2,3,4$ use messages
$$
       0,\quad 0,\quad H_c,\quad
             \tfrac32(H_c-H_a),\quad 3(H_c-H_{b_0}).
$$
Set the received rows at each point by interpolating the
folds at the indicated labels.

| Fiber | Ordinary beneficiaries | At its chosen site |
|---|---|---|
| $a^4$ | $0,2,3$ | $2,3$ |
| $b_0^4$ | $1,2,4$ | $2,4$ |
| $c^4$ | $0,1,2$ | $0,1$ |
| $z^4$ | $3,4$ | $0,1,3,4$ |

The three ordinary triple conditions on their three retained
points force respectively $f_3-\tfrac32f_2$, $f_4-3f_2$,
$f_2$ to be scalar multiples of $H_a,H_{b_0},H_c$ after
normalizing the first two messages to zero. The two extra
constraints at $z$ force the displayed ratios of the scalars.
Thus the compatible class is unique.

The residual span has dimension three and contains the
three normalized cubics. The ratio of two of them has degree
three by disjointness of their root sets. Two independent
members of the span vanishing at a prescribed point give
a nonconstant ratio of degree at most two. Since the degree
of a rational function is the index of the field it
generates in $K(X)$, the field of all ratios has index
dividing both degrees. It is **the entire field $K(X)$**.
Thus the second alternative in (6) occurs even with no
need to adjoin $\phi$. No maximum of total excess is asserted
for this example.

The [exact replay](../../../scripts/probes/probe_mca_fiber_defects.py)
tests all $4^4=256$ choices of the four positions, the full
masks, the five failures of joint interpolation and the
rank 43 of the compatibility system with 52 unknowns. It
also gives a rectangle that blocks a move with two extras.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaFiberDefects.lean)
checks transport of genuineness given an isomorphism of the
code and mask kernels, rescaling with one extra row and on
complete rectangles, the dimension bound from independent
changes, the rank loss, the diagonal-column and single-site
arguments and the BLS arithmetic. The construction of the
isomorphism, the channel decomposition, the determinant and
the field argument are written proofs.
