# Counting the challenges in the last coefficient

The [quotient repair](mca-quotient-repair.md) spends the degree
saved by projection on additional hits. It stops at a core with
$132m-1$ hits. Exactly one coefficient can use up all that
degree. Is it necessary to eliminate this coefficient?

Here is a different construction. Keep the long coefficient
and let one other coefficient vary on the physical grid.
There is a canonical way to decide which observations can use
this freedom. It depends only on the chosen sets of quotient
points. When the answer is yes, a single observation supplies
**1,024 distinct challenges** at $132m+2452$ or more hits.
When the answer is no, its one challenge gains a whole fiber.
All these challenges can be obtained from the same pair.

## 1. A principle for any linear code

Let $C$ be a linear code over a finite field $F$, determined
by any $k$ coordinates. Consider a vector space $V$ of received
words, each of which agrees with a codeword on every specified
core $T$ of size at least $k$. The codeword $p_T(w)$ for $w\in V$
is unique, hence depends linearly on $w$.
Every extra site supplies a linear functional on $V$,
$$
                   D_{T,x}(w)=w(x)-p_T(w)(x).
$$
For each nonzero projective direction in this collection take
the largest multiplicity of that direction **on a single core**,
also allowing every zero functional on that core as an
automatic hit.

More precisely, for a direction $a$ use the best score
$$
    s(a)=\max_{T:\,\exists x,\ [D_{T,x}]=a}
           |\{x:D_{T,x}=0\text{ or }[D_{T,x}]=a\}|.             \tag{1}
$$
For any $L$ distinct such directions with $L^2<|F|$, a single
pair $u,v\in V$ achieves all $L$ scores at distinct genuine
challenges. Choose $v$ avoiding the kernels. Normalize the
functionals by their values at $v$, then choose $u$ avoiding
the kernels of their pairwise differences. Both steps exclude
fewer than $|F|$ proper hyperplanes.

For each $a$ the challenge is $-a(u)/a(v)$. Use the folded
codeword $p_T(u)+t p_T(v)$ for a maximizing core. The sites
counted in (1) are hits. The nonzero discrepancy at one of
them makes joint interpolation impossible, since the core
already determines both codewords. No comparison with other
thresholds or maximality is required.

This is exact for independent generic projection as long as
the whole collection can be separated. A special pair can
merge distinct directions and gather enough hits to qualify
from several small classes. Equation (1) alone is therefore
a lower bound for the unrestricted maximum.

## 2. The quotient measurements are intrinsic

Take $m=2^{22}$, $n=256m$, $k=128m$, $Y=X^m$ on $\mu_n$
over the BLS scalar field. Write
$M=\lfloor |F|/2^{128}\rfloor+1$.
Choose an integer $1\le s<128$ and set $\ell=128-s$.
Fix a nonempty collection $\mathcal T$ of $(\ell+4)$-subsets of
$\mu_{256}$ whose union $D$ omits at least $s$ points.
Outside these used fibers reserve $sm-1$ common zeros $Z$,
with vanisher $H$. Each physical core
$$
                 Z\cup\{x:x^m\in T\},\qquad T\in\mathcal T
$$
has $132m-1$ sites. The polynomial degree available after
division by $H$ is exactly $\ell m$. For $s=1$ the masks
$T$ have size 131.

On the quotient define
$$
 \mathcal V_j=\{a\in F^D:a|_T\in\mathrm{RS}_j(T)
                                  \ \text{for all }T\in\mathcal T\},
 \quad V=\mathcal V_{\ell+1},\quad U=\mathcal V_{\ell}.
$$
Write $a_T$ for the unique interpolating polynomial of degree
at most $\ell$ for $a\in V$. It has degree below $\ell$ for
$a\in U$. To each $T$ and $y\in D\setminus T$ associate
$$
          \delta_{T,y}:V\to F,\qquad a\longmapsto a(y)-a_T(y).
$$
Discard zero functionals and count the other ones projectively.
Let $b$ count the different directions nonzero on $U$ and $c$
the different directions vanishing on $U$.

These functionals describe the discrepancies of the coordinate
decomposition. For **any** received row jointly explained
with another on all the cores, subtract its interpolation on
$Z$ and divide by $H$. On every used fiber, write its $m$
entries as the values of a polynomial of degree below $m$
in $X$. In this way the row has the form
$$
                       a(Y)+\sum_{j=1}^{m-1} X^j u_j(Y),
                  \qquad a\in V,\quad u_j\in U.                \tag{2}
$$
Indeed on each core decompose its polynomial explanation by
exponents modulo $m$. The zero residue has degree at most
$\ell$ in $Y$, all other residues at most $\ell-1$.
Uniqueness of interpolation on the whole fiber gives (2).
Conversely every such choice works on all cores.

Each direction nonzero on $U$ **determines its outside
point $y$**. In fact $YU\subseteq V$, where $Y$ acts by
coordinatewise multiplication, and
$$
                \delta_{T,y}(Yu)=y\,\delta_{T,y}(u).
$$
Thus $y$ is recovered by one ratio. This recovers the physical
fiber from the equations, even if we initially identify all
proportional observations across different points.

## 3. Simultaneous groups with no degree left for blanks

For any divisor $h<m$ of $m$ the following score is achievable
by a single pair at the indicated number of genuine challenges.
$$
 \begin{array}{c|c}
     \text{number, capped at }M & \text{minimum score}\\ \hline
         (m/h)b+c &132m-1+h
 \end{array}                                                     \tag{3}
$$
In particular, $h=4096$ gives $1024b+c$ challenges before
capping. Each reaches at least $132m+4095$ agreements.

Use the space of words parametrized by $V\oplus U$,
$$
                H(X)\bigl(a(Y)+X^h u(Y)\bigr).
$$
Take zeros outside the used fibers. The corresponding
polynomial on a core is obtained using $a_T,u_T$. Its degree
is at most
$$
           sm-1+\max\{m\ell,h+m(\ell-1)\}=k-1.
$$
At a used fiber outside $T$, divide the discrepancy by
the nonzero $H(x)$. The functional on $V\oplus U$ is
$$
                \bigl(\delta_{T,y},x^h\delta_{T,y}|_U\bigr).
$$
Different first directions stay different. For any one first
direction nonzero on $U$, the possible values of $x^h$ in its
fiber are $m/h$ distinct field elements each repeated $h$
times. All the resulting forms are projectively different.
For a first direction vanishing on $U$ the whole fiber
supplies one repeated form. Apply Section 1, taking any
$M$ directions if necessary. This proves (3).

For the unrestricted budget, a violation at the score of (3)
would already imply failure at $520091244$ errors. Thus
**safety at that error count would force**
$$
             1024b+c<M
$$
for every collection of these quotient sets. This is a test
on scalar interpolation spaces of length at most 255.
Its converse would require a reduction of arbitrary
physical witnesses to this construction.

## 4. Counting free fibers at the same time

There is a useful way to add observations outside $D$.
For each $y\in\mu_{256}\setminus D$ let
$$
       K_y=\#\{\,a\mapsto a_T(y)\text{ on }V:T\in\mathcal T\,\},
$$
counting actual linear functionals, with no projective
identification. Write $F_y$ for the number of sites above $y$
outside $Z$. Partition any such sites into groups on which
$X^h$ is constant. If $N_y$ disjoint groups of size at least
$g$ can be chosen there, with $1\le g\le h$, then the score
$132m-1+g$ is achievable for
$$
                 \min\left(M,(m/h)b+c+\sum_{y\notin D}N_y K_y\right)
                                                                    \tag{4}
$$
distinct labels. In particular each entirely free fiber allows
$m/h$ such groups. One may locate $Z$ to leave all but $s$
of the unused fibers entirely free.

Indeed introduce one free scalar coordinate $r_C$ per group
into the parameter space. Use $H(x)r_C$ as the received value
on the group. With $x^h=z_C$ its normalized discrepancy
functional is
$$
                      r_C-a_T(y)-z_C u_T(y).
$$
The coefficient of $r_C$ is one. Thus it differs projectively
from every direction in Section 3 and every one from a
different group. Within the group, different evaluations on
$V$ are distinguished just by setting $u=0$. This proves (4).

### Keeping only the long coefficient

Taking $u=0$ throughout permits arbitrary disjoint groups of
$g$ sites on any free fiber. Every nonzero quotient discrepancy
then gives at least $m$ extra hits together with its direction.
In particular we have the independent lower bound
$$
           \min\left(M,b+c+
                  \sum_{y\notin D}\left\lfloor F_y/g\right\rfloor K_y\right)
                                                                    \tag{5}
$$
at score $132m-1+g$ for $g\le m$. Here all the quantities use
only the scalar interpolation spaces of the masks. There is
no assumed pole, derivative, common phase or root pairing.

For $g=2453$ the coefficient of a full free fiber in (5) is
$1709$. In the [three-region placement](mca-concurrent-lines.md#2-one-scale-per-group)
take $s=1$, leave $m-2127$ sites over $1$, $m-325$ over $-1$
and $2453$ over $\rho$. These give coefficients $1709,1709,1$,
for a total of $3419$ groups. The familiar derivative values
in that construction come from evaluating particular elements
of $V$. Formula (5) allows the whole space of compatible rows.

## 5. The obstruction to projection is a quartic relation

This section gives the scalar instance of
[locator duality](mca-locator-duality.md#1-an-exact-duality-on-arbitrary-masks).
The [two-row version](mca-locator-duality.md#5-the-quartic-obstruction-applies-before-testing-jointness)
allows the same projection test even if some cores are
already genuine.

There is a more powerful move when the long coefficient
splits. Suppose $L\le M$ labels of one pair have these joint
cores, genuine full masks and scores at least $132m+2451$.
For each received row take its long coefficient $a$ in (2).
If **both** long coefficients belong to
$$
                              U+YU,                              \tag{6}
$$
then at least $(1-16448/m)L$ distinct genuine labels are
achievable at score **555687679**. In particular the unrestricted
maximum of total excess at the original score threshold is at
least $4.46867mL$. When discussing the threshold $132m+2452$,
assume the starting labels qualify at that threshold too.

Here is the construction. Write $a=v_0+Yv_m$ with $v_0,v_m\in U$.
Together with (2) this describes each row on the used fibers by
an array of $m+1$ channels, all in $U$. The old test at $x$ is
the vector
$$
                           (1,x,\ldots,x^m).
$$
On any core the interpolants combine to the original polynomial
explanation by uniqueness. As every core is joint, each label
has an outside witness $x_i$ as in
[the repair argument](mca-quotient-repair.md#3-recovering-one-challenge-per-surviving-request).
Use the same linear projection $\lambda_0+X\lambda_1$ on the
$m+1$ channels. It can still reproduce the two old tests at
any two different sites. No invertibility of this enlarged
array is needed.

There are $(256-s)m+1$ remaining sites after shortening.
Keep the used fibers as blocks and group the rest into blocks
of size $m$ with one leftover site. Choose $16448$ common
slots per block and leave the leftover site untouched.
There are at most $255\cdot16448=4194240\le m-1$ blanks.
Each core gains $124\cdot16448=2039552$ hits, and averaging
leaves at least the stated number of designated witnesses
outside the blanks. The projected polynomials have degree
at most $m(\ell-1)+1$, so multiplication by the blank
vanisher fits in degree $m\ell$. Choose the new challenges at
the surviving witnesses as before. Even after erasures the
core retains at least $(\ell+4)m-(m-1)>m\ell$ shortened
sites. A joint explanation would divide down and coincide
therefore with the projected explaining polynomials, which
fail at $x_i$. This proves the assertion.

### A test using only the masks

For $N=|D|$, put
$$
       Q_T(Y)=\prod_{y\in D\setminus T}(Y-y),\qquad
       W_j=\sum_T Q_T F[Y]_{<j},\qquad w_j=\dim W_j.
$$
Then
$$
    \boxed{\quad
    \dim V/(U+YU)=2w_4-w_3-w_5 .
    \quad}                                                       \tag{7}
$$
Indeed $U\cap YU=Y\mathcal V_{\ell-1}$.
If both $u,Yu$ interpolate below degree $\ell$ on each $T$,
then uniqueness in degree at most $\ell$ forces $u_T$ to have
degree below $\ell-1$. The converse follows by multiplication.
The annihilator of $\mathcal V_{\ell+i}$ for $i=1,0,-1$
is evaluation of $W_{4-i}$ with the Lagrange weights
$1/Z_D'(y)$. This follows by restricting to each $T$, where
the weights times $Q_T$ equal $1/Z_T'(y)$. The powers
through degree $4-i-1$ give the full set of checks by
interpolation and dimension. All the evaluated polynomials
have degree below $N$, even for $\ell=1$. Here
$\mathcal V_0$ uses the zero code. Subtract the three
dimensions to obtain (7).

Equivalently, take any basis $q_1,\ldots,q_b$ of the constant
span of the $Q_T$ and form polynomial relations
$\sum_i A_i q_i=0$. Write $K_j$ for the space of these
relations with $\deg A_i\le j$. Then
$$
           \dim K_4/(K_3+YK_3)=2w_4-w_3-w_5.
$$
In fact $\dim K_j=(j+1)b-w_{j+1}$ and $K_3\cap YK_3=YK_2$.
Thus if (6) cannot be arranged for all rows, some degree-four
relation is independent of all the cubic relations and their
shifts. The four comes from the difference between the
quotient mask size and the short dimension. It is independent
of the number of physical sites per fiber.

### The relation detects a specific received row

For a degree-at-most-four relation on the original generators,
$\sum_T A_T Q_T=0$, put
$$
      \mathcal B(A,a)=
      \frac{\sum_T A_T Q_T a_T}{Z_D}.
$$
The numerator has degree at most $N$ and vanishes on $D$.
Thus the quotient is a scalar. It vanishes for $a\in U+YU$,
since for $a\in U$ the numerator has degree below $N$, and
multiplication by $Y$ commutes with interpolation of $U$.
Likewise it vanishes for lower-degree relations and their
shifts.

In the other direction, suppose the scalar vanishes for
every such relation. On $W_5$ the rule
$$
                   \sum_T A_T Q_T\longmapsto \sum_T A_T Q_T a_T
$$
is well defined with values of degree at most $N$. Its
coefficient in degree $N$ gives a linear functional $\lambda$.
Extend it to the space of all degree-below-$N$ polynomials,
and represent $\lambda$ by evaluation against a word $b$ with
the Lagrange weights. For $0\le i\le3$ the product
$Y^i Q_T a_T$ has degree below $N$, so $\lambda$ vanishes on
$W_4$. Hence $b\in U$. For $i=4$ it gives the coefficient of
$Y^\ell$ in $a_T$. By Lagrange interpolation this is also
the coefficient of $Y^{\ell-1}$ in $b_T$, since the tested
word is $Y^4 b_T$ on $\ell+4$ points. Consequently
$a-Yb\in U$, proving (6) for this row.

Constant relations merely replace one generator by its basis
expansion. Their products with polynomials pair to zero,
since the numerator for a constant relation vanishes on $D$
and has degree below $N$. We may therefore work with the
chosen basis. The nondegeneracy just proved and equality of
dimensions give a perfect pairing between the two quotients.
It can also be written without any rational functions,
$$
      \mathcal B(A,a)=
      \sum_T ([Y^4]A_T)\,([Y^\ell]a_T) .
$$

## 6. A useful rigidity test and an example

If $\dim V=\ell+2$, then $U=\mathrm{RS}_{\ell}(D)$.
Indeed, suppose $u\in U$ were nonglobal. Its class in $V$ modulo
$\mathrm{RS}_{\ell+1}$ is nonzero since any global polynomial
of degree at most $\ell$ agreeing on a core with one of degree
below $\ell$ already has the latter degree bound. The same
quotient has dimension one, so $(Y-c)u$ is global of degree
at most $\ell$ on $D$ for some $c$. On every $T$ its polynomial
is $(Y-c)u_T$. Hence these polynomials coincide, forcing all
$u_T$ equal and $u$ global since $D$ is the union of the masks.

In this case (7) equals one. There is just one nonzero
projective direction on the used fibers. Otherwise all compatible
words would be global by comparison with the interpolant on
one fixed mask. More concretely, modulo a global codeword the
original received rows on those fibers must both be multiples
of the same $H(X)a(X^m)$, where $a$ represents the single extra
class of $V$. This follows from (2) because every shorter
coefficient is global. It recovers a scalar source without
prescribing a pole or a form for the quotient masks.

For a small example take two sets of size $\ell+4$ meeting
in exactly $\ell$ sites. The dimension in the preceding
paragraph is attained. A word in $V$ is given by any first
polynomial of degree at most $\ell$ and a second differing
from it by a multiple of the common-site vanisher. Here
$Q_1,Q_2$ have degree four and no common root. The relation
$(Q_2,-Q_1)$ pairs nontrivially with a word whose two
polynomials have different leading coefficients. In particular
the obstruction is real already for two sets, and just finding
a quartic relation is insufficient to count the labels.

## 7. Proof status

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaCoreDirections.lean)
proves avoidance of the kernels, simultaneous projection to
distinct finite challenges and the resulting codeword and
nonjointness assertions for any linear code with the stated
uniqueness and discrepancy data. The quotient decomposition,
counts, amplification under (6), perfect pairing and scalar
rigidity are written proofs. The [slot lemma](mca-quotient-repair.md)
and two-site projection tests are also available in Lean.

The construction applies to a prescribed family of joint cores.
There is no proof that arbitrary full witnesses contain such
cores. Even for the joint-core problem, the number of different
extrapolation functionals $K_y$ can remain hard to determine.
Bounds (3) through (5) do not themselves exhibit $M$ labels
at the higher score.
