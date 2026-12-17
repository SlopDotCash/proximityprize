# The one relation that cannot be shifted away

A long coefficient in a quotient presentation can prevent a
large family of challenges from being lifted to higher scores.
Its [quartic test](mca-core-directions.md#5-the-obstruction-to-projection-is-a-quartic-relation)
suggests a question that makes sense without a quotient.
What detects a family of interpolants that cannot be written
as two families of lower degree, one shifted by $X$?

There is an exact answer. Weight the complementary locators by
the challenge directions. Every polynomial relation between
them is also a relation between their products with the
messages, **until one more power of $X$ is allowed**. At that
point the weighted message sum can equal the entire grid
vanisher. The coefficient of this one new possibility measures
the obstruction to lowering the degree.

The underlying polynomial sum already occurs in the
[equal-size kernel splitting](mca-compensation.md#5-detecting-spare-degree-without-knowing-the-received-pair).
Here the two sides can be paired directly without choosing a
polynomial basis, including when every mask has its own degree
bound. This form makes it possible to study deletion of labels
and the smallest number needed to support the identity.

At the [maximum of total excess](mca-excess-rigidity.md), the
relevant space of relations modulo shifts has dimension exactly
one. Yet the nonzero class has representatives supported on
many disjoint sets of labels. A class found in just one delicate
configuration could disappear on deleting a few labels.
This one survives large arbitrary deletions.

## 1. An exact duality on arbitrary masks

Let $G$ have $n$ distinct elements in a field $F$. Write $C_d$
for evaluations of polynomials of degree below $d$, and
$Z_T=\prod_{x\in T}(X-x)$. Take $3\le k<n$, a finite index
set, masks $S_i\subseteq G$ of sizes $s_i\ge k$ and linear
forms $\lambda_i$ on $F^r$. The scalar case uses $r=1$,
$\lambda_i=1$. The MCA case uses $r=2$, $\lambda_i=(1,t_i)$.
Define
$$
 \begin{split}
    e_i&=s_i-k,\quad Q_i=Z_{G\setminus S_i},\quad N=n-k,\\
    V_d&=\{w\in(F^r)^G:\lambda_i(w)|_{S_i}\in C_d|_{S_i}
                                             \text{ for every }i\},\\
    A_j&=\bigoplus_i F[X]_{\le e_i+j},\qquad
    L(a)=\sum_i a_i Q_i\lambda_i,\qquad
    K_j=\ker(L|_{A_j}),\quad W_j=L(A_j).
 \end{split}
$$
Negative degree bounds mean zero. Products by $X$ on words
mean pointwise multiplication by the physical coordinate.
For $w\in V_k$, let $f_i$ be the unique degree-below-$k$
interpolant of $\lambda_i(w)$ on $S_i$.

**Theorem.** There is a perfect bilinear pairing
$$
 \frac{K_1}{K_0+XK_0}\ \times\ \frac{V_k}{V_{k-1}+XV_{k-1}}
 \ \longrightarrow\ F,\qquad
 (a,w)\longmapsto \frac{\sum_i a_i Q_i f_i}{Z_G}.               \tag{1}
$$
In particular $w$ fails to split if and only if the following
two identities can be solved simultaneously:
$$
       \sum_i a_i Q_i\lambda_i=0,\qquad
       \sum_i a_i Q_i f_i=Z_G,\qquad \deg a_i\le e_i+1.          \tag{2}
$$
Call (2) a certificate. There is no hypothesis of full masks,
equal score, jointness, field size, common divisor or optimality.

### Why a scalar remains

At each grid point, a term either vanishes because of $Q_i$
or uses the true value of $\lambda_i(w)$. Thus the numerator
in (1) vanishes throughout $G$. Its degree is at most $n$.
For $a\in K_0$ or $w\in V_{k-1}$ the degree is below $n$, so
the numerator is zero. For their shifts the same holds by
linearity and uniqueness of interpolation. The scalar in (1)
is explicitly
$$
                        \sum_i ([X^{e_i+1}]a_i)([X^{k-1}]f_i).
$$

### Constructing the split when the pairing vanishes

Fix $w$ pairing to zero with every $a\in K_1$.
The last displayed linear functional on $A_1$ then factors
through $W_1$. Extend the resulting functional to all
$r$-tuples of polynomials of degree at most $N+1$. Evaluation
on the grid is injective in those degrees. Thus some word
$b\in (F^r)^G$ represents this functional by
$$
                 H\longmapsto
                 \sum_{x\in G} H(x)b(x)/Z_G'(x)
$$
with the natural row-column pairing.
Evaluate on $X^j Q_i\lambda_i$ for $0\le j\le e_i+1$.
The answer vanishes for $j\le e_i$, so on $S_i$
the word $\lambda_i(b)$ has an interpolant $g_i$ of degree
below $k-1$. Indeed the weights there become $1/Z_{S_i}'(x)$,
and the first $e_i+1$ moments are the independent parity
checks for that degree bound. At $j=e_i+1$ the moment is the
coefficient of $X^{k-2}$ in $g_i$ by Lagrange interpolation.
By construction it is also the coefficient of $X^{k-1}$ in
$f_i$. Hence $b,w-Xb\in V_{k-1}$, as desired.

### Why both sides have the same dimension

Write $w_j=\dim W_j$. The same parity checks give
$\dim V_{k-j-1}=rn-w_j$ for $j=-1,0,1$. Moreover
$$
       V_{k-1}\cap XV_{k-1}=XV_{k-2}
$$
by interpolation on each mask. If $0\in G$, multiplication
by $X$ need not be injective. Its kernel on $V_{k-1}$
is the same as on $V_{k-2}$ since any folded polynomial
supported at the origin alone on a mask is zero. Thus the
two kernel terms cancel, and the right dimension in (1) is
$2w_0-w_{-1}-w_1$.

On the left $K_0\cap XK_0=XK_{-1}$ by polynomial cancellation.
Rank-nullity gives the identical dimension since the dimensions
of $A_j$ are affine in $j$ throughout these three degrees.
This proves (1).

## 2. A single class at the maximum

Now specialize to the two-row MCA problem over the BLS scalar
field, $n=2^{30}=2k$, $A=553650579$ or $553650580$, and
$M=\lfloor |F|/2^{128}\rfloor+1$. Assume $M$ genuine labels
are attainable and maximize $W=\sum_i e_i$ over up to $M$
genuine labels with full scores at least $A$. Use
$\lambda_i=(1,t_i)$ for the distinct surviving labels.

By [excess rigidity](mca-excess-rigidity.md#1-total-agreement-above-the-dimension),
$V_k=C_k^2\oplus Fw$ for the maximizing pair $w$.
In fact
$$
                    V_{k-1}=C_{k-1}^2.                          \tag{3}
$$
Take $b\in V_{k-1}$. Both $b$ and $Xb$ belong to $V_k$.
Hence for some nonzero polynomial $D$ of degree at most one,
$Db$ agrees globally with a polynomial pair $P$ of degree
below $k$. For the local folded messages $g_i$ of $b$ this
gives $Dg_i=\lambda_i(P)$ by interpolation on $S_i$. Taking
two different labels shows $P=DQ$ with both entries of $Q$
of degree below $k-1$. Thus $g_i=\lambda_i(Q)$ identically.
Every site has at least two beneficiaries by excess rigidity,
so $b=Q$ everywhere, even at a possible root of $D$.

Since $C_{k-1}^2+XC_{k-1}^2=C_k^2$, both quotients in (1)
are now one-dimensional. In the notation of Section 1,
$$
     w_{-1}=2N-1,\qquad w_0=2(N+1),\qquad w_1=2(N+2).
$$
The last equality also follows by multiplying $W_0$ by $1,X$.
Every certificate for the full family gives the same class in
$K_1/(K_0+XK_0)$, uniquely normalized by pairing to one with $w$.

## 3. Why a single class must occur many times

Let $D$ now denote the total excess discarded by deleting
arbitrary labels, and keep the full masks of the others. If
$$
                        8nD\le3W,                               \tag{4}
$$
there is still a certificate (2) supported entirely on the
retained labels.

Indeed, if no certificate exists then (1) writes the original
word as $w=a+Xb$ with $a,b$ compatible in dimension $k-1$
on the retained masks. On any retained mask at least one of
$a,b$ has no joint explanation in that dimension, since
otherwise $w$ would have one in dimension $k$. Thus $a+tb$
is nonjoint there for all but at most one $t\in F$. There are
fewer than $|F|$ labels, so a single $t$ works everywhere.
This yields distinct genuine labels with every retained mask
preserved in dimension $k-1$. It contradicts
[the degree-loss theorem](mca-projection-loss.md#1-the-price-of-saving-degrees)
at $h=1$.

A certificate, when it exists, can be supported on at most
$2N+5$ labels. Map each single monomial in $A_1$ to the pair
consisting of its image under $L$ and the scalar leading
coefficient test from Section 1. The codomain has dimension
$2(N+2)+1$. The target $(0,1)$ in the image can be expressed
using a basis chosen among these columns, and every column
uses only one label.

Consequently the family contains **at least**
$$
                     1566513223886326871
$$
pairwise label-disjoint certificates. At each step choose a
sparse one and delete all of its labels. After $j$ steps the
total excess discarded is at most $j(2N+5)N$.
For $j\le1566513223886326870$ this satisfies (4) even using
just $W\ge M\cdot16779667$.

The disjoint representatives are linearly independent as
polynomial tuples. Their **differences** are all sums of
lower-degree relations and their $X$-multiples. This is the
distinction between counting independent relations and
counting independent obstructions to splitting.

## 4. A consequence for an equal-size family

The following statement is independent of the maximum.
Suppose all $s_i=s$, and the ratios $Q_i/Q_j$ generate a
nonconstant field of index $d$ in $\overline F(X)$.
If (2) holds, then
$$
                             d\mid s-k+1.                        \tag{5}
$$
This tests the degree of the *relation* itself.

Here are details using binary forms. Homogenize all $Q_i$
in degree $n-s$ and divide out their common homogeneous gcd.
By Lüroth write the resulting projective map as a composition
through $[P:Q]$ of degree $d$ with coprime binary forms.
Choose homogeneous representatives $q_i$ of the second map
of a common degree, with no common factor. Then the stripped
system coincides up to a common scalar with $q_i(P,Q)$.
Indeed both systems are base-point-free, so their common
rational scale has order zero at every point in local
trivializations. Equivalently, comparison of ratios and
coprimality in the homogeneous polynomial ring give equality
up to a unit.

For clarity, the binary polynomial ring $R=\overline F[X,Z]$
is a graded free module over $\overline F[P,Q]$. Choose
homogeneous lifts of a basis modulo $(P,Q)$. They generate
by induction on degree. Coprimality gives the only relations
between the two generators of the ideal, namely multiples
of $(Q,-P)$. Thus the Hilbert series of the quotient is
$(1-t^d)^2/(1-t)^2$. Since $P,Q$ are algebraically independent
by nonconstancy of $P/Q$ and homogeneity, the free module on
these lifts has series $1/(1-t)^2$. This proves independence.

A homogeneous relation of coefficient degree $s-k+1$
between the stripped columns $q_i(P,Q)\lambda_i$ therefore
splits into relations over $\overline F[P,Q]$, each times
one of the basis lifts. If $d$ does not divide $s-k+1$ every
occurring lift has positive degree. Each such term is a sum
of $X$ and $Z$ times relations of degree one less, by splitting
the lift alone. Dehomogenizing shows $K_1=K_0+XK_0$ over
the algebraic closure, contradicting (2). This proves (5).

For $s=132m-1$, $k=128m$ and $m=2^{22}$ the quantity
$s-k+1=4m$ explains how a degree-$m$ presentation can leave
a new relation of degree exactly **four** downstairs.
For the two target full scores the corresponding numbers are
$16779668$ and $16779669$. At the higher score no nontrivial
dyadic degree divides the latter. These comparisons concern
the indicated equal scores, with (2) required for those very
masks. Trimming the masks of a maximum arbitrarily need not
preserve its certificate.

## 5. The quartic obstruction applies before testing jointness

The scalar application of (1) has a two-row version that
also handles cores where the original challenge is already
genuine. Use the cyclic quotient of
[the last-coefficient argument](mca-core-directions.md#2-the-quotient-measurements-are-intrinsic).
Thus $m=2^{22}$ and the cores of size $132m-1$ consist of
$sm-1$ fixed sites and $\ell+4$ complete $m$-fibers, where
$\ell=128-s$ and $1\le s<128$. Suppose $\ell\ge2$.
Allow repeated quotient masks $T_i$ at different labels $t_i$.

Shorten at the fixed sites. On the union $D$ of the used
quotient values let $V_j$ denote **pairs** of words whose
folds at $t_i$ interpolate below degree $j$ on $T_i$.
Decomposing the two physical rows by powers modulo $m$ gives
one pair $w_0\in V_{\ell+1}$ and $m-1$ pairs in $V_\ell$.
The decomposition uses only the folded agreements on each
core.

Suppose
$$
                  w_0\in V_\ell+YV_\ell .                        \tag{6}
$$
Then the higher-score conclusion of
[Section 5 of the scalar argument](mca-core-directions.md#5-the-obstruction-to-projection-is-a-quartic-relation)
holds for these labels, including its guaranteed factor
$1-16448/m$ in the count.

To verify this, split $w_0$ into two short pairs and use
them as channels $0,m$, preserving the physical records under
the test $(1,x,\ldots,x^m)$. Each original folded polynomial
is the corresponding combination of the short folded
polynomials, by uniqueness on the shortened core. Use the
following distinction **after** splitting.

* If at least one short pair is nonjoint on the quotient
  mask, projection onto this channel witnesses that the
  jointness condition after blanking is a proper subspace.
  For this step use
  [the scattered erasure lemma](mca-quotient-repair.md#2-even-scattered-blanks-preserve-a-scalar-obstruction)
  at degree below $m\ell$. A possible joint explanation
  after dividing out the blank vanisher may have degree up
  to $m\ell-|B|$. Since $|B|\ge1$, this is below $m\ell$.
  Keep the original challenge.
* Otherwise all short pairs have joint explanations. Apply
  the old physical test to their polynomials. This gives a
  joint pair in degree at most $m\ell$ on the shortened core
  and recovers the old message when folded. Choose an outside
  witness of disagreement with this pair and reselect the
  challenge there. The two-site avoidance proof applies
  directly.

Here $|B|=(256-s)16448\le m-1$. Even with $m-1$ erasures
the scattered erasure proof still applies, since the erased
basis vectors are independent and at least one site survives
on each fiber. In fact the stated choice leaves at least
64 sites of slack relative to $m$. This proves the assertion.

There is also a lossless version. If each label of the second
kind has at least 16 sites of disagreement **among its old
hits**, choose the blank slots independently across the
blocks. Within a block use a uniform subset of 16448 slots.
The probability of blanking all 16 chosen sites of a label
is at most $(16448/m)^{16}$ by sampling without replacement.
An unblanked leftover site can only lower this probability.
Since $M(16448/m)^{16}<1$, one choice protects every label.
Choose one surviving witness for each and proceed as above.

By (1) with $k=\ell+1$, failure of (6) is exactly the existence
of polynomials of degree at most four such that
$$
 \sum_i a_i Q_i(1,t_i)=0,\qquad
 \sum_i a_i Q_i f_{i,0}=Z_D,\qquad Q_i=Z_{D\setminus T_i},
$$
where $f_{i,0}$ is the long folded quotient polynomial.
Moreover this relation has a representative on at most
$2(|D|-\ell+1)+1\le259$ labels, since $|D|\le256-s$.
So a family of this type at a maximum, if the higher score
would violate maximality, needs an actual short certificate
on the quotient. This is a much smaller search space for an
obstruction than the physical grid. The existence of the
cores themselves is a separate question.

## 6. A certificate need not come from any small triangle

A tempting shortcut is to look only at three labels. With
three distinct $t_i$, the equation $\sum a_i Q_i(1,t_i)=0$
forces the three $a_i Q_i$ to be fixed nonzero scalar
multiples of the same polynomial for a nonzero relation.
That polynomial is divisible by the lcm of the $Q_i$,
so its degree is at least $n-|S_1\cap S_2\cap S_3|$.
The cap $N+1$ therefore requires $k-1$ shared sites.
With $k$ shared sites the messages are affine in the
challenge and cannot give (2).

Here is a different mechanism. A point omitted by **all**
the masks can force a particular label to occur in **every**
certificate. The test uses the first derivative of the
identity there, or equivalently a simple pole after division.

### The family

Choose $b\ge4$ distinct values $t_i$ having complete fibers
of size $d\ge b$ for $Y=X^d$ on the grid, and one point $r_i$
in each fiber. Choose $z$ common sites outside the fibers,
with monic vanisher $H$. Take
$$
          k-1=z+(b-3)d,\qquad
          \Pi(T)=\prod_i(T-t_i),\quad \sigma=\sum_i t_i .
$$
Assume $|F|>b$. The messages are
$$
       f_i=H\left(\frac{\Pi(Y)}{Y-t_i}
                 -Y^{b-1}-(t_i-\sigma)Y^{b-2}\right).
$$
The two subtracted terms cancel the two highest powers, so
$\deg f_i\le k-1$. On the common sites and all points of the
chosen fibers except the $r_i$, receive
$$
                  (u,v)=H(-Y^{b-1}+\sigma Y^{b-2},-Y^{b-2}).
$$
On all other sites choose records missing every label, possible
by fixing the slope and avoiding at most $b$ intercepts.
Then $S_i$ consists of the common sites and the $d-1$ retained
points in every chosen fiber other than $i$. Indeed the
uncancelled value on fiber $i$ is $H\Pi'(t_i)\ne0$.
The common score is
$$
                       s=k+2d-b .
$$
The direction row on $S_i$ agrees with a polynomial of degree
$z+(b-2)d>k-1$, strictly below $s$ since $d\ge b$. It cannot
have a degree-below-$k$ explanation there. All labels are
therefore genuine.

### Why every label is necessary

Let $U$ be the monic vanisher of the unused sites, including
the $r_i$, and put $R(X)=\prod_i(X-r_i)$. Then
$$
         Q_i=U\frac{Y-t_i}{X-r_i},\qquad
         Z_G=UH\frac{\Pi(Y)}{R(X)}.
$$
In the message sum of a certificate the affine terms cancel
by its first two equations. Dividing by $UH\Pi(Y)$ gives
$$
                   \sum_i\frac{a_i(X)}{X-r_i}=\frac1{R(X)}.     \tag{8}
$$
Thus $a_i(r_i)=1/R'(r_i)\ne0$ for **every** $i$.

For existence set $c_i=1/R'(r_i)$, $D_i=(Y-t_i)/(X-r_i)$,
$C_0=\sum_i c_iD_i$ and $C_1=\sum_i t_i c_iD_i$.
Choose polynomial coefficients $p_i$ of degree at most $2d-b$
such that
$$
         \sum_i p_i=0,\qquad
         \sum_i t_i p_i=C_0,\qquad
         \sum_i t_i^2 p_i=C_1+YC_0 .
$$
The apparent difficulty is the product $YC_0$. The coefficient
of $X^{d-1-j}$ in $C_0$ equals $\sum_i c_i r_i^j$ for
$0\le j<d$. This vanishes for $j<b-1$ by Lagrange
interpolation on the omitted points. Thus $\deg C_0\le d-b$
and all three right sides have degree at most $2d-b$.
A constant invertible three-column Vandermonde matrix now
gives the $p_i$, even supported on three indices.

Set $a_i=c_i+(X-r_i)p_i$. The two locator equations hold by
substitution. Equation (8) follows from $\sum p_i=0$ and the
partial fractions of $1/R$. Finally $\deg a_i\le 2d-b+1=s-k+1$,
so this is a certificate with the required degree bound.

On the actual BLS grid use $d=2^{24}$, $b=34$, $z=d-1$.
There are 64 complete fibers available. The dimension is
$2^{29}$, the full score is $570425310$ and each triple
has $536870880=k-32$ common hits. All 34 labels are
indispensable to (2). This refutes the triangular shortcut
on the target grid. It is a small family, with no implication
that a family of size $M$ exists.

## 7. What must hold at each physical point

A useful feature of (2) is that its consequences for one
certificate persist after **every** deletion satisfying (4).
For example, homogenize the messages in degree $k-1$ and
subtract any fixed pair of binary forms of that degree,
folded by the labels. The gcd of the remaining messages in
the subfamily divides the homogeneous grid vanisher. This
follows immediately on homogenizing (2) in degree $n$.

In particular, at any point of the projective line outside
the grid, even over the algebraic closure, the labels at
which the message values disagree with **any one** affine
function of the challenge have total excess strictly above
$3W/(8n)$. Otherwise delete the disagreements and subtract
a pair attaining the prescribed values. The left side of
(2) vanishes there and the grid vanisher does not. At a
common grid hit the same conclusion holds for the first
derivatives, using a pair with the correct value and the
proposed derivatives. A second vanishing order is impossible.

There is an exact local interpretation of the smaller
relations on the full maximizing family. Interpolate the two
received words globally by $U,V$ of degree below $n$, and put
$$
       R_i=\frac{Q_i(f_i-U-t_iV)}{Z_G}.
$$
This is a polynomial. For each finite $y$ consider the
three-row matrix with columns
$$
                      (Q_i(y),t_iQ_i(y),R_i(y))^\top .           \tag{9}
$$
The image of $K_0$ under evaluation $a\mapsto(a_i(y))_i$
is exactly its kernel.

Indeed, evaluating both identities for a lower relation gives
containment. The kernel of evaluation on $K_0$ is
$(X-y)K_{-1}$, by division. Hence the image has dimension
$$
          \dim K_0-\dim K_{-1}=L-w_0+w_{-1}=L-3.
$$
The first two rows of (9) are independent at every point by
double coverage on the grid and nonvanishing of every
locator elsewhere. The third row is independent because a
certificate gives zero against the first two and one against
the third. This also proves the assertion after scalar
extension.

At a grid point with a miss, each miss column of (9) lies
on the third coordinate axis and is nonzero there.
Thus **any two misses can be isolated at that point** by
a lower relation with all other coefficients vanishing
there. The result is local. Choosing these values at many
points simultaneously involves a further interpolation
problem.

## 8. Proof status and remaining problem

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaLocatorDuality.lean)
proves the linear alternative used to factor the coefficient
test, the dimension calculation given the rank and
annihilator identities, simultaneous specialization of a
split, the integer budget, and the greedy disjoint-support
lemma. The Lagrange checks, passage to polynomial identities,
application of the preceding rigidity and projection results,
geometric statements and construction are written proofs.

The [replay](../../../scripts/probes/probe_mca_locator_duality.py)
checks every field input of the construction for $b=4,6,8$
over the field of order 257, including the full masks and
the identity with grid vanisher. On BLS it checks the order,
degrees, omitted-point moments, and the two locator equations
and cleared residue identity at the 34 omitted points and
six further inputs. The polynomial proof supplies the general
identity.

This obstruction is independent of recognizing a quotient.
There is no bound here forcing the number of coexisting
certificates below the necessary count. The construction
also shows why a reduction to small common intersections
would require an extra argument using the population or
maximality.
