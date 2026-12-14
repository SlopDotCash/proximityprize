# Two different directions for Paley rows

Consider the [squared norm bound](paley-response-images.md#a-bound-summed-over-directions)
for arbitrary rows $X$ in the projective line $\Omega$ over
$\mathbb F_p$. Write $M=|X|$. Recall that $G_L$ is the
group of invertible points on a projective matrix line $L$
through the identity. In each direction independently we
allow every column set $Y$ of size $n\ge p^\beta$ with
$$
                 |JY|\le p^\delta n,\qquad
                 J\subseteq G_L,\qquad |J|=r ,
$$
where $JY$ is the union of the images. Write $D_L$ for
the largest operator norm normalized by $\sqrt{Mn}$,
using zero for an empty family.

**Written result.** Fix $0<\alpha,\beta,\epsilon<1$. For
some $c=c(\alpha)>0$ either of the following conditions
suffices for a choice of $\delta>0$ depending only on the
fixed parameters.
$$
 \begin{array}{ll}
 \text{I.}& p^\beta\le M\le\sqrt p,\qquad r^2 M^3\ge p^{2+\epsilon},\\
 \text{II.}& p^{1/2-c}\le M\le\sqrt p,\qquad r\ge p^\alpha .
 \end{array}
$$
In both cases
$$
          \boxed{\quad\sum_{L:\ D_L\ge p^{-\delta}}D_L^2
                                    \le 1+O(p^{-2\delta}).\quad}    \tag{1}
$$
For example $M=p^{2/5+o(1)}$ in I allows $r\ge p^{2/5+\eta}$
for any fixed $\eta>0$. At $M=\lfloor\sqrt p\rfloor$, II
allows **any fixed positive exponent** for $r$. The
multipliers may be completely unrelated across directions.
The [spectral form](#simultaneous-control-of-all-large-singular-values)
controls all the large singular values together.
For finite centers $b$ this includes columns $b+Y_b$ with
$|Y_b|\ge\max(r,p^\beta)$, $Y_b\subseteq\mathbb F_p^\times$ and
$|Y_bY_b|\le p^\delta |Y_b|$ by taking dilations about $b$.

The essential assertion is that two different directions
cannot both have large responses on many of the same
rows. When the rows are smaller we have to concentrate
the images into an even smaller set, trading off the
number of maps against the square of the new set size.
Near the square-root length we can use all the maps.

## The common rows

For each $Y$ under consideration take a unit vector $v$,
and call $|n^{-1/2}\sum_{y\in Y}P(x,y)v_y|$ its response
at $x$. We prove for some fixed $\theta>0$, using
$|JY|\le p^\theta n$, that the number of rows with both
responses at least $p^{-\theta}$ is at most $Mp^{-\theta}$
for any two different directions and any choices in them.

Suppose this fails. Taking $\theta$ tending to zero gives a
sequence of primes tending to infinity and common row sets
$E\subseteq X$ of size $h\gtrsim M$ with both responses
at least $p^{-o(1)}$. Here $\lesssim$ absorbs factors
$p^{o(1)}$, and $\gtrsim$ is its reverse. Both enlargement
factors are $p^{o(1)}$. We give separate contradictions
for I and II. The common row set has polynomial size in both cases.

## I. Retain a concentrated family of maps

Use one direction first. For any $E_0\subseteq E$ of size
$h_0\gtrsim M$, we can find a target $S$ of size $N$ and
$R$ maps of $J$ such that
$$
     M\lesssim N\lesssim\sqrt p,\qquad
     R\gtrsim rN^2/p,\qquad
     |jE_0\cap S|\gtrsim M\quad\text{for every retained }j.          \tag{2}
$$
Here is a proof using the
[Gram covering argument](paley-surface-transfer.md).
Write $I=JY$ and $e_z=|I|^{-1/2}(P(z,i))_{i\in I}$.
For each $j$, transport the vector giving the large
responses to $jY$, with its column signs, and extend by
zero. Each $e_{jx}$ for $x\in E_0$ has absolute inner
product at least $p^{-o(1)}$ with that unit vector. Choose
phases so their mean $v_j$ after rotation has norm at
least $p^{-o(1)}$.

Put $S_t(v)=\{z:|\langle e_z,v\rangle|\ge t\}$. Expanding
$\|v_j\|^2$ shows that $S_{t_0}(v_j)$ contains $\gtrsim M$
images of $E_0$ for a common $t_0=p^{-o(1)}$. Indeed we
can use half the minimum squared norm. Take successive
thresholds $t_{i+1}=t_i^2/4$. Take a number of steps $l$
tending to infinity so slowly that $l\le\log p$ and
$2^l\log(4/t_0)=o(\log p)$. For each $j$ some consecutive
pair enlarges the set by at most $(p+1)^{1/l}$. Pigeonhole
the step and a dyadic size class. For $\gtrsim r$ maps
and one $t$ we have
$$
             N_0\le |S_t(v_j)|<2N_0,\qquad
                            |S_{t^2/4}(v_j)|\lesssim N_0 .
$$

Each of the smaller sets contributes at least
$p^{-o(1)}N_0^2$ to the sum of the entries of the common
test matrix $A$ of [the image estimate](paley-response-images.md#images-of-large-responses).
This follows by the same response argument, since
$\|v_j\|\le1$. Its squared Frobenius norm is $O_k(p)$
with $k=\lceil1/(2\beta)\rceil$. Applying
[the low-degree bound](../../../ArkLib/Research/ProximityGap/Frontier/PaleyResponseImages.lean)
to these copies gives a label in $\gtrsim r N_0^2/p$ of
the smaller sets, and $N_0\lesssim\sqrt p$.

Orient the corresponding $v_j$ toward the vector at that
label. The squared norm of their mean is at least $t^2$.
By expanding, some $v_*$ has absolute inner product at
least $t^2/2$ with at least a $t^2/2$ fraction of them.
Expanding each such $v_j$ as an average of rows shows that
at least a $t^2/4$ fraction of $jE_0$ belongs to
$S_{t^2/4}(v_*)$. Taking this last set for $S$ proves (2).

Apply (2) first on $E$. On $\gtrsim M$ rows at least
$p^{-o(1)}R$ retained maps hit the target by averaging.
Apply (2) in the second direction **on just these rows**.
Use primes on the notation for the second extraction. The
$Q=RR'$ distinct quotient maps now have $\gtrsim MQ$
incidences on the grid $S\times S'$, of size $W=NN'$.
As in [the graph calculation](paley-response-images.md#comparing-two-directions),
[Le Quang-Ham, Theorem 1.2](https://arxiv.org/pdf/2609.33327#page=3)
gives
$$
          MQ\lesssim(WQ)^{2/3}+W+Q+WQ/p .
$$
But $Q\gtrsim r^2W^2/p^2$, $W\gtrsim M^2$ and $W\lesssim p$.
Divide by $MQ$. The four terms are at most, up to
subpower losses,
$$
        (p^2/(r^2M^3))^{1/3},\qquad
        p^2/(r^2M^3),\qquad 1/M,\qquad 1/M .
$$
All four tend to zero by a power, proving the contradiction.

## II. Use every map close to the square-root length

For two different directions take independent uniform maps
$g\in J$ and $h'\in J'$, with both families of size at least
$p^\alpha$. We claim for any targets $S,S'\subseteq\Omega$
and some $\sigma=\sigma(\alpha)>0$ that
$$
 \mathbb E|h'g^{-1}S\cap S'|\ll_\alpha
            1+|S||S'|/p+p^{-\sigma}\sqrt{|S||S'|}.                  \tag{3}
$$
The constant term allows a common fixed point. We establish
this estimate below.

Apply [image concentration](paley-response-images.md#images-of-large-responses)
in each direction to $E$ with $\rho=1/8$, obtaining targets
of size $\lesssim p/M$. By the union bound at least $3/4$
of all triples $(x,g,h')\in E\times J\times J'$ have both
$gx\in S$ and $h'x\in S'$. Fixing the maps, distinct such
rows give distinct hits in (3). It follows that
$$
                   M\lesssim 1+p/M^2+p^{1-\sigma}/M .
$$
With $0<c<\min(1/6,\sigma/2)$ this is impossible under II.

### Directions having no common geometric fixed point

Write $G=\mathrm{PGL}_2(\mathbb F_p)$ and $G^+=\mathrm{PSL}_2(\mathbb F_p)$.
Every nonidentity invertible member of the line spanned by
$I,A$ has exactly the eigenlines of $A$ as its geometric
fixed points. On any other point the evaluation of distinct
members is injective, since their quotient is in the same
group. For any geometric $x,y$ we therefore have
$$
              \Pr[h'g^{-1}x=y]=\Pr[g^{-1}x=h'^{-1}y]\le p^{-\alpha}.
$$
Indeed if neither map of the parameters is injective, both
are constant and their values differ.

Every proper subgroup of $G^+$ has a geometric orbit of size
at most 60. By [Dickson's classification as stated by Giudici,
Theorem 2.2](https://arxiv.org/pdf/math/0703685#page=4), for
large primes it lies in a point stabilizer, a dihedral
normalizer of a torus, or a group of order at most 60.
The dihedral case preserves the pair of eigenlines over
the algebraic closure. There are no proper subfield cases.
It follows by summing over the image of such a short orbit
that the quotient law gives any left coset of such a
subgroup mass at most $60p^{-\alpha}$.

Split by the two determinant square classes. A part with
mass below $p^{-\alpha/2}$ contributes at most that much
in operator norm on mean-zero functions. For any remaining
part normalize and translate on the left to $G^+$. Lift
uniformly over the fibers to $\mathrm{SL}_2(\mathbb F_p)$.
Every proper subgroup upstairs has proper image, since
otherwise it would have index two and the elementary
unipotents of odd order generate the whole group. Thus
every proper subgroup coset upstairs has mass at most
$60p^{-\alpha/2}<p^{-\alpha/3}$ for large $p$.

Apply the convolution estimate of
[Bourgain, Gamburd and Sarnak, §7, (7.2)–(7.8)](https://www.ias.edu/sites/default/files/math/Bourgain_Gamburd_Sarnak_GenSel.pdf#page=17).
This gives a power saving on the mean-zero regular
representation, including for a nonsymmetric probability.
Mean-zero functions on $\Omega$ embed there by pullback
along an orbit map, using probability norms. Translation on
the left is unitary. Summing the two parts and restoring
the constant functions gives (3).

### Directions sharing a fixed point

A common geometric fixed point must be rational. Otherwise
its Frobenius conjugate would also be fixed, and the two
directions would be the same diagonal group over the
algebraic closure. Send the point to infinity and delete
it at cost at most one. In the finite chart a line through
the identity fixing infinity consists of translations or
of dilations with a common finite center. At least one of
the two is a dilation family. Interchange the two groups
and targets if necessary, then put its center at zero.
The second group is translations or, after rescaling,
dilations about one.

For $\pi(u)f(x)=f(u^{-1}x)$ on the mean-zero functions on
$\mathbb F_p$ we need a power bound on the norm of
$K=\mathbb E\pi(h'g^{-1})$. Write $D=\mathbb E_g\pi(g^{-1})$.
Then
$$
      K^*K=\mathbb E_{b,b'\in J'}D^*\pi(b^{-1}b')D.
$$
The diagonal costs at most $p^{-\alpha}$. Off the diagonal
$b^{-1}b'$ is a dilation followed by a nonzero translation,
since it moves zero. The extra dilation commutes with $D$.
The [dilation estimate](paley-involution-walk.md#a-dilation-estimate)
bounds each resulting term by a power saving. It applies
because a mean-zero function fixed by all translations is
zero. Restoring constants proves (3). An independent
[affine calculation](paley-affine-words.md) uses the last
unequal prefix of two products to prove the same estimate.

## From response intersections to a squared norm bound

In either case the contradiction proves the assertion
with some $\theta>0$. Take $0<\delta<\theta/6$. For each
contributing direction use an optimizing unit vector and
the rows with response at least $p^{-2\delta}$. Their
relative size is at least $D_L^2-p^{-4\delta}$ because
each response is at most one. The intersections have
relative size at most $p^{-6\delta}$. Inclusion-exclusion
on any $s$ directions gives
$$
       \sum_{L\ {\rm selected}}D_L^2
                 \le 1+s p^{-4\delta}+\binom{s}{2}p^{-6\delta}.
$$
Taking $s=\lceil2p^{2\delta}\rceil$ is impossible by the
threshold defining the sum. Therefore using every
contributing direction gives (1).

There is a consequence for **one prescribed direction**.
Take $t$ projectivities $u_i$ for which the conjugate groups
$u_iG_Lu_i^{-1}$ are all distinct. Put $V=|\bigcup_i u_i X|/M$.
Then
$$
                   D_L^2\le p^{-4\delta}+V/t+\sqrt V\,p^{-3\delta}.  \tag{4}
$$
Indeed, transport the same response set to each $u_i X$.
The two-direction argument only uses the common rows, so
it also holds for row sets of the same size in different
positions. If the original response set has relative size
$a$, Cauchy on the image multiplicities gives
$a^2\le V(a/t+p^{-6\delta})$, proving (4).

## Simultaneous control of all large singular values

Shrink $\delta$ to satisfy $24\delta<\theta$. One can even
choose **disjoint row sets** $X_L\subseteq X$ such that
for every admissible choice of $Y$ in direction $L$,
$$
             \frac{\|P_{X\setminus X_L,Y}\|_{\rm op}^2}{Mn}
                           \le 3p^{-8\delta}.                        \tag{5}
$$
Start with all rows unassigned. Whenever some direction,
admissible set and unit vector have response at least
$p^{-4\delta}$ on at least $Mp^{-8\delta}$ unassigned
rows, assign all those unassigned hits to that direction.
This takes at most $p^{8\delta}$ steps. For any test in
direction $L$ there are now at most $Mp^{-8\delta}$
unassigned hits and at most $Mp^{8\delta-\theta}$ hits
assigned to other directions by the intersection bound.
On remaining rows outside $X_L$ the squared response is
at most $p^{-8\delta}$. This proves (5).

Let $s_i(X,Y)$ be the singular values divided by $\sqrt{Mn}$.
Then
$$
   \sum_L\ \sup_{Y\ {\rm admissible\ for}\ L}
             \sum_{i:\ s_i(X,Y)\ge p^{-\delta}}s_i(X,Y)^2
                           \le 1+O(p^{-6\delta}).                    \tag{6}
$$
Use zero for an empty supremum. For each retained right
singular vector (5) bounds the fraction of its squared
output outside $X_L$ by $3p^{-6\delta}$. For each choice
of $Y$ the total squared output inside $X_L$ over these
orthonormal vectors, after normalization, is at most
the normalized squared Frobenius norm $|X_L|/M$.
Disjointness gives (6).

Consequently if the columns are a disjoint union of
admissible blocks $Y_i$ in distinct directions, horizontal
concatenation and (1) give
$$
 D\left(X,\bigcup_i Y_i\right)^2
        \le p^{-2\delta}
        +(1+O(p^{-2\delta}))\frac{\max_i |Y_i|}{\sum_i|Y_i|}.
$$
The blocks, maps and directions can all depend on $X$.
In particular a polynomial number of comparable blocks
suffices for a power saving.

If all available maps normalize the column group this
argument supplies only one conjugate. For example all
dilations preserving a multiplicative subgroup preserve
its direction too. Also, the [small-image obstruction](paley-response-images.md#why-small-images-cannot-be-assumed-for-arbitrary-columns)
still applies to arbitrary columns. Neither the incidence
nor the mixing argument controls an unrestricted rectangle.
