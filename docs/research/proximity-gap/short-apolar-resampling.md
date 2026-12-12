# Polynomially growing apolar degree at two extra agreements

**Written theorem.** Let $n$ grow through powers of two, let
$k=n/a$ with $a\in\{2,4,8,16\}$, and put $P=\binom n{k+1}/n$.
Work on any multiplicative coset of size $n$ in characteristic zero
or characteristic $p>2^{n/4}$. Fix $0<\beta<2/9$. Uniformly for
$2\le d\le n^\beta$, every positive interleaving width, and every
centre whose individual rows have apolar annihilator degree at most
$d$, the number of codewords with at least $k+2$ joint hits satisfies

$$
 L_{\rm centre}(k+2)
 \le 1+P\,2^{-\Omega((n/\log n)^{2/9}/d)}.                    \tag{1}
$$

The nodes of the annihilators may repeat, lie off the grid or include
infinity. Each row may use different nodes. The count is for the
actual joint list, without any assumption about the agreement sets
being unions of fibres.

For any fixed $0<\gamma<2/9-\beta$, on prime fields in the window

$$
       P\,2^{-n^\gamma}\ \le\ B=\lfloor p/2^{128}\rfloor<P,     \tag{2}
$$

the first failing error count **among these centres** is exactly
$n-k-1$ at every positive width for sufficiently large $n$.
If the scalar budget passes and some interleaved budget fails,
there must be a two-dimensional syndrome space all of whose nonzero
elements have least annihilator degree greater than $n^\beta$.
Thus exceptions in this window require high degree in every
direction of a witness pencil. No bound on all such pencils is
claimed.

The [short apolar argument](short-apolar-lists.md) and its
[adaptive cyclotomic refinement](short-apolar-height-transfer.md)
use a constant number of resamplings at each dimension and pay an
exponential factor $3^d$ in the denominator of the exponent. Here
we replace it by $O(d)$. We do not need to assert that three generic
translates of every subspace nearly triple its codimension.
Instead we sample many copies of the first part of a product while
holding the remaining part fixed. Whenever the next sample adds
no constraint, it satisfies a test of **small dimension on a
quotient algebra**. Its probability is subtracted before taking
a power, so the costs of the successive dimension tests add.

## 1. Random factors and the number of blocks

Let $K$ be an algebraic closure of the field in question. Use a
finite collection of distinct projective nodes with assigned
positive lengths $b_\theta$. Write
$$
 R=\prod_{\theta} K[z]/(z^{b_\theta}),\qquad s=\sum_\theta b_\theta.
$$
The image $l_x$ of the form $X-xY$ is obtained by evaluating at
$(\theta+z,1)$ at finite nodes and at $(1,z)$ at infinity. We remove
any site equal to a node. Every retained $l_x$ is a unit. A
**quotient** below means decreasing some lengths, possibly to zero,
discarding zero-length factors. In particular it preserves the
formula for $l_x$.

Choose $m\ge2$. As in the adaptive cyclotomic refinement, let $g$
be the least power of two at least $32m$ and $2^J$ the least power
of two at least $4m^3$. Set $M=g2^J\le512m^4$ and assume $M\mid n$.
Let $u$ be a primitive $M$th root and $u_j=u^{2^{J-j}}$ for
$0\le j\le J$. We use translates in the grid of the set
$$
                     D=\bigcup_{j=0}^J u_j\mu_g .
$$
Here $u_0\mu_g=\mu_g$. In each such block we may remove up to $m$
sites in total. We will take $s\le d\le m$. Put an independent bit
with common selection probability $1/32\le\rho\le31/32$ at each
retained site. Let $U$ be the product of $l_x$ over the selected
sites of a block, using $1$ for the empty selection.

We use two precise consequences of the earlier proofs.

* In characteristic zero, or $p>2^{C m^{9/2}\log(2m)}$ for an
  absolute constant $C$, every allowed single statistic in the
  [block lemma](short-apolar-lists.md#1-a-test-for-single-variable-statistics-on-the-grid)
  has maximal atom at most $\epsilon=(m+1)(31/32)^m$. The
  [adaptive proof](short-apolar-height-transfer.md) only records
  equations on $\mu_g$ and $u_j\mu_g$, and finds the required
  dissociated sites in these cosets. Its last mixed additive test
  uses just levels $0,J$. Hence the same argument applies to
  $D$, without including the rest of $\mu_M$. The choice of the
  dissociated sites is made separately for each statistic before
  revealing the bits.
* For independent copies $U_0,U_1,U_2$ on one such block, except
  with probability at most
  $\Delta=(d^2+d+1)\epsilon$, the algebra generated over $K$ by
  $U_1/U_0,U_2/U_0$ contains the subalgebra $R_0$ obtained by
  requiring equal residues at $0,\infty$ when both nodes occur.
  If either is absent set $R_0=R$. This is the
  [generation argument](short-apolar-lists.md#2-cutting-down-a-subspace-by-random-locator-factors).
  Indeed the multiplicative tests separate the other pairs of
  nodes, while the additive tests give the required linear terms
  at repeated nodes, including two independent linear parts at
  $0,\infty$ when both repeat. The same conclusion holds separately
  on each fixed quotient with the original deletions. Alternatively
  project the two generators: the image of $R_0$ contains the
  corresponding subalgebra of every quotient.

Disjoint blocks can be packed much more efficiently than disjoint
whole copies of $\mu_M$. Normalize the grid to $\mu_n$.
A chosen translate rules out at most
$|DD^{-1}|\le g(J+1)^2$ translating elements, since each ordered
pair of cosets contributes one coset to the difference set.
A greedy maximal packing therefore contains at least
$n/(g(J+1)^2)$ disjoint translates. We will need at most $2d$.

## 2. A test for failure to add a constraint

Use the nondegenerate bilinear form
$$
       \langle v,w\rangle=\tau(vw),\qquad
       \tau(x)=\sum_\theta [z^{b_\theta-1}]x_\theta .
$$
Multiplication by any element is self-adjoint. Nondegeneracy follows
by multiplying the lowest nonzero coefficient of a component up
to its top degree. The orthogonal complement of a subspace $V$
contains a unit exactly when $V$ contains no nonzero ideal. In fact
every nonzero ideal contains a coordinate top power, which pairs
against the residue in that coordinate. If none of those powers
belongs to $V$, each residue is nonzero somewhere on $V^\perp$,
and finitely many proper hyperplanes cannot cover a vector space
over the infinite field $K$.

Only rings with at least one coordinate beyond the two simple
residues at $0,\infty$ are needed. Equivalently, the ring has a node
outside these two or length at least two at one of them. In every
such ring $R_0$ contains a nonzero ideal. We call a linear functional
exceptional if it is in the span of the available residue evaluations
at $0,\infty$. For a subspace containing a unit, the exceptional
functionals annihilating it have dimension at most one.

**Lemma.** Suppose $U_*\subseteq W\subseteq R$ are linear subspaces,
$U_*$ contains a unit, and $W^\perp$ contains a unit. Put
$h=\dim W-\dim U_*$. Define
$$
                 E=\{y\in R:yU_*\subseteq W\}.
$$
There is a quotient $\pi:R\to R'$ still having a coordinate beyond
the two simple residues, and a linear space $L\subseteq R'$ with

$$
       \pi(E)\subseteq L,\qquad \dim L\le h+2,\qquad
                    L^\perp\ \text{contains a unit}.           \tag{3}
$$

Here orthogonality on $R'$ uses its own top coefficients.

**Proof.** There is a nonexceptional functional annihilating $W$.
Indeed take $w\in W^\perp$ a unit. The functional $\tau(w\,\cdot)$
has nonzero top coefficient in every component, so cannot be
exceptional. Choose a quotient $R'$ of smallest length for which
$\pi W$ has a nonexceptional annihilating functional $\ell$.
This already excludes rings having only simple residues at
$0,\infty$. In every component of $R'$, $\ell$ is nonzero on the
top power. Otherwise it would descend to a shorter quotient and
remain nonexceptional, since exceptional functionals pull back to
exceptional functionals.

Moreover $\operatorname{codim}_{R'}\pi W\le2$. Trim one component
of $R'$ by one. The annihilating functionals that descend to this
smaller quotient are the kernel of one linear equation on the
annihilator of $\pi W$. By minimality they are all exceptional, and
their dimension is at most one because the projected space contains
a unit. The zero quotient, if reached, has zero-dimensional dual.
This proves the codimension assertion. Hence
$$
 \dim R'-\dim\pi U_*
 \le 2+\dim\pi W-\dim\pi U_*\le2+h .
$$

Write $\ell=\tau'(w'\,\cdot)$ where $\tau'$ is the top-coefficient
sum on $R'$. The condition on each top power makes $w'$ a unit.
For $y\in E$ and $v\in U_*$ one has
$\ell((\pi y)(\pi v))=0$, so take
$L=(w'\,\pi U_*)^\perp$. This has dimension $\dim R'-\dim\pi U_*$
and its orthogonal complement contains a unit. This proves (3).

## 3. Subtracting the failed samples before Jensen

Fix a collection of disjoint blocks as above and assume $0<\Delta<1$.
We take only quotients from Section 2 retaining at least one
coordinate beyond the two simple residues at $0,\infty$. The
original ring is allowed under this same restriction. For $j\ge1$ let $P_j$ be the supremum of probabilities
$$
                  \Pr[T\in V]
$$
over products $T$ on at least $b_j=\max(1,2j-2)$ distinct blocks, optionally
multiplied by a fixed unit, and subspaces $V$ of dimension at most
$j$ whose orthogonal complement contains a unit. Take the supremum
over all the allowed quotients as well. The original deletions stay
in place in each quotient. Products on disjoint blocks are
independent. We use $P_j$ only when at least $b_j$ blocks are available.

**Base.** $P_1\le\Delta^{1/3}$ and $P_2\le 2\Delta^{1/9}$.
For the proof, split off one block, leaving a product $Y$ of units
on the other blocks, with any fixed multiplier. Jensen's inequality
bounds $\Pr[UY\in V]^3$ by the probability that $Y$ belongs to
all three spaces $U_i^{-1}V$, where the $U_i$ are independent copies
of that one block. If their intersection has the full dimension
of $V$, the three spaces coincide, so the two ratios stabilize $V$.
If $V$ contains a unit and generation succeeds, $V$ then contains
a unit times $R_0$, hence a nonzero ideal, which is impossible.
The case when $V$ contains no unit is trivial. When dimension drops,
the new subspace still contains no nonzero ideal, being a subspace
of $U_0^{-1}V$. This gives $P_1^3\le\Delta$ and
$P_2^3\le\Delta+P_1$, as claimed. This use of the no-ideal
condition is why the argument also works for hyperplanes in
trimmed quotients.

**Recursion.** For $j\ge3$ one has
$$
                  P_j\le P_{j-1}+P_2^{1/(j-1)}.              \tag{4}
$$

It suffices to use $\dim V=j$, as the smaller cases already satisfy
the first term. Split the product as $TY$, where $T$ uses
$b_{j-1}=2j-4$ blocks and $Y$ the rest, including at least two
blocks and the fixed multiplier. This is a partition into two
independent groups. Copies of $T$ used below are independent
resamplings of the same group and consume no further grid sites.

For a fixed $Y$ put $f(Y)=\Pr_T[TY\in V]$. Set $r=j-1$ and
sample $T_1,\ldots,T_r$ independently. Require each sample to
satisfy $T_iY\in V$. After the first sample also require the
dimension of the running intersection
$$
                 X_i=\bigcap_{a=1}^i T_a^{-1}V
$$
to decrease strictly at each step **until** it is at most two.
Thereafter require only membership. The probability of meeting all
these requirements conditional on $Y$ is at least
$$
                       (f(Y)-P_{j-1})_+^r .                  \tag{5}
$$

To verify (5), the first sample has success probability $f(Y)$.
Given any successful history with $\dim X_i>2$, write
$$
           U_*=T_1 V^\perp,\qquad
           W=X_i^\perp=\sum_{a=1}^i T_a V^\perp .
$$
Here $U_*$ contains a unit and $W^\perp=X_i$ contains the unit
$Y$. We have $h=\dim W-\dim U_*=j-\dim X_i\le j-3$.
Failure of strict decrease for the next sample is equivalent to
$$
            (T_{i+1}/T_1) U_* \subseteq W.
$$
By (3) this forces the projected next product, multiplied by the
fixed unit $\pi(T_1)^{-1}$, into a space of dimension at most
$h+2\le j-1$ whose orthogonal complement contains a unit. The
quotient and space are fixed by the history before the new random
bits are sampled. Its conditional probability is at most $P_{j-1}$,
as $T_{i+1}$ uses $b_{j-1}$ blocks. It is essential here to charge
the probability of the failed dimension test **without conditioning
the new sample on membership**. Subtract this from $f(Y)$ to obtain
the lower bound for the next step. This proves (5).

Now expose all $T_i$ first. The dimension conditions themselves
depend only on them. If they hold, $X_r$ has dimension at most two,
since there were $j-2$ opportunities for a strict decrease. It
contains no nonzero ideal because $X_r\subseteq T_1^{-1}V$.
Membership of $Y$ in $X_r$ therefore has probability at most $P_2$.
Combining with (5) and Jensen gives
$$
             \bigl(\Pr[TY\in V]-P_{j-1}\bigr)_+^r
             \le \mathbb E_Y(f(Y)-P_{j-1})_+^r\le P_2,
$$
which proves (4). The two conditioning orders use the very same
event. No quotient-specific probability estimate is applied after
seeing the bits to which it is meant to apply.

Since $P_2\le1$, telescoping (4) yields for $j\ge2$
$$
      P_j\le(j-1)P_2^{1/(j-1)}
          \le 2j\,\Delta^{1/(9(j-1))}.                     \tag{6}
$$
This is the improvement over repeating a three-copy argument one
dimension at a time.

## 4. Applying the recursion to the list and the budget

For clarity, we recall exactly which space is tested. Normalize
the grid to $\mu_n$ and set $N=n-k$, $e=N-2$. Use the syndrome
$\Phi(P)=\sum_{x\in\mu_n}x w(x)P(x,1)$ of a row $w$ on homogeneous
forms of degree $N-1$. An annihilator is a nonzero homogeneous form
$G$ such that $\Phi(GQ)=0$ for every complementary form $Q$.
Take $G$ of least degree at most $d$ over $K$. The
[locator argument](short-apolar-lists.md#3-application-to-the-actual-reedsolomon-list)
represents $\Phi$ by a functional on the product of local algebras
at the roots of $G$, nonzero on every coordinate top power.

Pad the joint errors of a candidate to any set $E$ of size $e$.
Then $Z_E=\prod_{x\in E}(X-xY)$ satisfies
$\Phi(XZ_E)=\Phi(YZ_E)=0$. Condition on which grid roots of $G$
belong to $E$, decreasing their lengths by one and absorbing
those factors into the functional. Its top coefficients remain
nonzero in the remaining algebra $R$. All other selected factors
are units. If $s=\dim R$ is one or two, the two equations are
impossible for a unit since the images of $X,Y$ span the algebra.
If $s=0$, the corresponding row codeword is uniquely specified
across all such $E$, by the fixed representation supported on the
grid roots and Vandermonde independence on $E$. This also covers
the zero syndrome with constant annihilator.

For $s\ge3$, the remaining functional is $\tau(w_*\,\cdot)$ for
a unit $w_*$. The two constraints put the random product into
$$
                    V=(w_*\operatorname{span}\{X,Y\})^\perp .
$$
The images of $X,Y$ are independent, since a nonzero linear form
vanishes to order at most one in total. Some linear combination
misses every node because $K$ is infinite. Hence $\dim V=s-2$
and $V^\perp$ contains a unit, as needed for (6).

Set $m=\lfloor c(n/\log n)^{2/9}\rfloor$ for sufficiently small
fixed $c>0$. Then the characteristic bound of Section 1 holds,
$M\mid n$ by dyadicity and $512m^4=o(n)$, and $d\le m$ for
large $n$. The packing supplies at least $2d$ blocks, as
$d\,g(J+1)^2=O(dm\log^2 m)=o(n)$. Choose the sample $E$ initially
by independent bits of probability $\rho=e/n\in[1/32,31/32]$.
After conditioning on the grid nodes, remove those sites from
the random blocks. There are at most $d$ deletions in all.
Condition on the bits outside the blocks as well. These give
a fixed unit multiplier. For samples not of size $e$ the product
test is simply the same test in $R$, without claiming a
homogeneous syndrome identity at other degrees. Apply (6) with
$j=d$ to the resulting distribution. The bound is uniform over
all these conditionings. Since $d\le n^\beta$ and $\beta<2/9$,
$$
       2d\,((d^2+d+1)(m+1)(31/32)^m)^{1/(9(d-1))}
               \le 2^{-\Omega(m/d)} .
$$
The law at fixed size $e$ costs at most a factor $n+1$, since $e$
is a mode of the binomial distribution. Thus for a single row
there are at most
$$
              (n+1)\binom ne\,2^{-\Omega(m/d)}               \tag{7}
$$
choices of padded $E$ in the positive residual length case.

Choose at most $n$ actual centre rows spanning all rows. On the
$k+2$ common agreement sites every candidate respects their linear
relations, so interpolation extends those relations to the full
codeword. If all chosen rows have residual length zero, at most one
candidate results. Otherwise charge the candidate to a row and a
set in (7). A single $E$ determines the entire candidate.
Now $\binom ne/P=n(n-k-1)/(k+2)\le16n$ and $m/d$ dominates
$\log n$, giving (1).

Finally the product-class centre $x^k+c_0/x$ has annihilator degree
at most two and realizes at least $P$ words at $k+1$ hits, by taking
$c_0$ to be the common constant coefficient in a largest class
of monic $(k+1)$-site locators. Repeating the row is valid at any
positive width. This proves the restricted threshold in (2).
The prime progression in (2) is nonvacuous by the same
[Siegel–Walfisz argument](short-apolar-lists.md#4-why-the-restricted-threshold-is-sharp)
with exponent $\gamma$ in place of $1/20$. In particular (2) itself
implies $p>2^{n/4}$ at large lengths.

For the direction assertion, take the
[width-two witness](scalar-projection-list.md#1-counting-erased-errors)
at any point of discrepancy. Its threshold is at least $k+2$.
If one nonzero row combination has degree at most $n^\beta$,
make it the first row by an invertible change. Charge the words
of positive residual length in that row to (7). All others have
the same first row. For the projections row two plus $\lambda$
times row one, each colliding pair uses at least one charged word.
At three or more sites it differs from the other word where that
word agrees with the centre. The projection must erase each of
these errors, and each nonzero vector error can be erased by at
most one $\lambda$. Thus at most $n/3$ times (7) parameters can
have a collision, which is less than $p$ by (2). A separating
parameter contradicts scalar safety. The two syndrome vectors must
in particular be independent since the zero syndrome has degree
zero. This proves the assertion for the entire pencil.
