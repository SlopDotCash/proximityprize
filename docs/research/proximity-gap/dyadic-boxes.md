# Short coefficient boxes at two extra agreements

**Update.** The [sixth moment of the short powers](dyadic-sixth-moment.md)
further improves the list bound by changing the Jacobian rank estimate.
It uses the finite-set and short-relation results proved here.

Let $n$ be a power of two, $k=n/d$ for $d\in\{2,4,8,16\}$, and
let $p$ be prime with $n\mid p-1$. Use any multiplicative coset of
size $n$ in $\mathbb F_p$ and any positive interleaving width. Let
$L(t)$ be the largest possible number of messages with at least $t$
joint agreements with one received word. Set
\[
 P=\frac1n\binom n{k+1},\qquad J=\min(n,\log_2 p).
\]

**Written theorem.** Put $s=\lfloor(J/2^{44})^{1/5}\rfloor$. If
$s\ge 2^{16}$, then
\[
                  L(k+2)\le P\,2^{-s/6000}.                 \tag{1}
\]
In particular, for $n\ge2^{130}$ and
\[
         P\,2^{-2^{-24}n^{1/5}}\le B=\lfloor p/2^{128}\rfloor<P ,
                                                                    \tag{2}
\]
the first error count with more than $B$ words is **exactly $n-k-1$**.

The exponent improves from $1/6$ in the
[gradient bound](dyadic-gradient.md) to $1/5$. The only change to
that proof is how we select error tuples. Previously one had to lift
a matrix of relations with entries of bit length $O(s^2)$ and minors
of bit length $O(s^3)$. We now work with the relations in the original
field, lifting only **one scalar sum of powers** at a time. The required
bit length before taking a norm is $O(s^2)$. The part of the proof that
uses locator gradients still needs a large characteristic. These are
asymptotic results and do not evaluate the $2^{30}$ benchmarks.

## 1. A finite-set inequality

Let $M=2D\ge4$ be a power of two. Let $\xi$ have order $M$ in a
field $F$. Fix an integer $Q\ge2$. Suppose the $Q^D$ sums
\[
       \sum_{j=0}^{D-1} c_j \xi^j,\qquad 0\le c_j<Q,\quad c_j\in\mathbb Z
                                                                    \tag{3}
\]
are distinct. In particular this holds in any extension of $\mathbb F_p$
if $p>(DQ)^D$. Indeed, the difference of two distinct coefficient
vectors gives a nonzero polynomial of degree below $D$. At a primitive
complex $M$th root it cannot vanish since the minimal polynomial is
$X^D+1$. Each conjugate has modulus below $DQ$. A vanishing reduction
at $\xi$ would make the nonzero integer norm divisible by $p$.

A family $U(t)$ of finite subsets of $F$, indexed by nonnegative
integers, will contain zero, be symmetric under negation, and satisfy
\[
            U(t)+U(t')\subseteq U(t+t').
\]
Such a family is increasing. We use another such family $V(t)$.
For every integer $t\ge1$, put
\[
       I=\prod_{a=0}^{D-1} |\xi^a U(t)\cap V(t)| .
\]
Then, for every nonnegative integer $w$ such that $|V(Dt)|\le Q^w$,
\[
                 I\le |U(D^3Qt)|^w .                         \tag{4}
\]
The number of scales, the size of the ambient field, and whether
these families have unique representations play no role in the proof.

### Pair rotations by sums and intersections

Start with the family $A=U$ and $d=D$. We have $\xi^d A=A$ at every
scale since $\xi^D=-1$. When $d=2e$, put $C=\xi^e A$ and make
two new families with parameter $e$,
\[
         A_+(u)=A(u)+C(u),\qquad A_-(u)=A(u)\cap C(u).
\]
Both are again symmetric families with the displayed addition
property. Multiplication by $\xi^e$ exchanges $A$ and $C$, so the
two new families are invariant under $\xi^e$.

For $0\le a<e$, take a pair in
\[
 (\xi^a A(u)\cap V(u))\times(\xi^a C(u)\cap V(u)).
\]
The sum lies in $\xi^a A_+(2u)\cap V(2u)$. Within one nonempty
fiber of this sum, fix a pair $(x_0,y_0)$. The map
$(x,y)\mapsto x-x_0=y_0-y$ injects the fiber into
$\xi^a A_-(2u)\cap V(2u)$. Thus the product of the two intersection
sizes is at most the product of the corresponding sizes for the two
new families at twice the scale. Pairing $a$ with $a+e$ and iterating
down to $d=1$ gives $D$ families $A_j$, each invariant under $\xi$,
and
\[
                  I\le\prod_{j=1}^D |A_j(Dt)\cap V(Dt)|.     \tag{5}
\]

There is a second inequality in the other direction. At any scale
$u$ choose one representation $x_z+y_z=z$ for each $z\in A_+(u)$.
The map
\[
             (z,b)\mapsto(x_z+b,y_z-b),\qquad b\in A_-(u)
\]
injects $A_+(u)\times A_-(u)$ into $A(2u)\times C(2u)$. Recover
$z$ by addition and then $b$ by subtraction. Hence
$|A_+(u)|\,|A_-(u)|\le |A(2u)|^2$. Going back up the same tree yields
\[
                   \prod_{j=1}^D |A_j(T)|\le |U(DT)|^D        \tag{6}
\]
at any common scale $T$.

### Count nonzero families

If $0\ne x\in A_j(Dt)$, all the multiples $\xi^a x$ belong to
the same set. Multiplying the sums (3) by $x$ gives $Q^D$ distinct
elements of $A_j(D^2Qt)$ by the addition property. If there are
$b$ such families, (6) at $T=D^2Qt$ gives
\[
             Q^{Db}\le |U(D^3Qt)|^D .
\]
All other factors in (5) are one. Therefore
$I\le |V(Dt)|^b\le Q^{wb}\le |U(D^3Qt)|^w$, proving (4).

The finite subsets in this argument carry information lost on taking a span.
In a split prime field every nonzero scalar generates the whole
field as a vector space over the prime field. The
[linear orbit bound](pp26-torus.md) explains the obstruction to
using that dimension here. Distinctness in (3) gives a quantitative
replacement at the larger scale.

## 2. Count bad extensions of a tuple

For $i$ prescribed pairs $X_j,Y_j$ in $F$ and $1\le A\le Q$,
suppose $Q\ge3D^3$. At most **$24i^2$** elements
$\tau\in\langle\xi\rangle$ admit integers $|b_j|\le A$ with
\[
         0\ne\sum_j b_j X_j,\qquad
         \sum_j b_jY_j=\tau\sum_j b_jX_j.                     \tag{7}
\]
Only (3) is required of the field. Define
\[
 U(t)=\left\{\sum b_jX_j: |b_j|\le t,\ b_j\in\mathbb Z\right\}
\]
and define $V(t)$ using $Y$ in the same way. Take $t=Q^2$.
Then
\[
 \begin{aligned}
 |V(Dt)|&\le(2DQ^2+1)^i\le Q^{3i},\\
 |U(D^3Qt)|&\le(2D^3Q^3+1)^i\le Q^{4i}.
 \end{aligned}
\]
For any $\tau=\xi^a$ witnessing (7), the multiples by
$0,\ldots,Q-1$ of the nonzero common value give at least $Q$
distinct elements in $\xi^a U(t)\cap V(t)$. Distinctness of these
integers follows from (3) using only the constant digit. By (4) the
product for $0\le a<D$ is at most $Q^{12i^2}$. The other half of
the group has the same intersection sizes by symmetry, proving the
claim. This even counts shifts admitting *different* coefficient
vectors for $X$ and $Y$.

## 3. Plug the estimate into the gradient proof

Let $2\le s\le\min(D,n-k-2)$, $M\mid n$ and take
\[
 R=(s+1)!\prod_{j=0}^s\binom sj,\quad A=4sR,\quad
 Q=\max(A,3D^3),\quad p>(DQ)^D .
\]
Take $h=\lceil\sqrt{Ms}\rceil$, $r=\lceil s/3000\rceil$ and
\[
                 \eta=\frac{M(n-k-s-1)}n-24s^2>0.
\]
Then with $(z)_a=z(z-1)\cdots(z-a+1)$ we have
\[
 L(k+2)\le
 \frac{\binom nk}{\binom{k+s+2}k}+
 \frac{\binom n{k+s+1}}{(k+1)\eta^s}\binom sr(sh)^r
 \frac{(M)_{s-r}(k+s+1)_{s-r}}{(n)_{s-r}} .                 \tag{8}
\]

Here are the details of the change in hypotheses. In one coset of
order $M$, each error supplies a pair $(\lambda_j,\tau_j\lambda_j)$
in the packed field $\mathbb F_p(Z)$, where $\lambda_j\ne0$ and
$\tau_j$ is its coordinate in the normalized coset. Starting with
the empty tuple, exclude a candidate $\tau$ whenever (7) holds with
the existing pairs. This excludes repeats by taking a unit vector.
At each step the number lost is at most $24s^2$, uniformly in the
pairs and independently of the received word.

The resulting two rows of length $s$ cannot both lie in the reduced
row span of an integral matrix of entry bound $R$ and rational rank
$m\le s/2$. Indeed, apply $m$ independent rows to the integral cube
$\{0,\ldots,A\}^s$. Its $(A+1)^s$ points give at most
$(2sRA+1)^m<(A+1)^s$ outputs. Subtract two inputs with the same
output. The resulting nonzero vector kills the whole integral matrix
by rational linear dependence, hence also the two reduced rows.
Its last nonzero entry survives reduction since $A<p$.
Transferring that term to the other side of each row gives (7) for
the earlier prefix, with a nonzero first sum.

For clarity, here is where large characteristic is used in the rest
of the argument. In [one punctured column](dyadic-gradient.md#what-one-puncture-records)
the variable locator determinants evaluated at actual tuples have
at most $R$ signed roots in their expansion. Their vanishing lifts
by the norm estimate since $p>R^D$. Their logarithmic gradient
coordinates have integral power-basis entries of absolute value at
most $R$. This step lifts only the locator determinants, with no
additional minor of a matrix of size $2s$. For two different
omissions of marked hits $x$, the respective derivative rows have
entries $-\lambda_j(c\tau_j-x)$, where $c$ is the fixed coset
representative. If both expansion ranks are below $s/4$, their
stack would contain the two forbidden rows by taking linear
combinations. Thus at least $k+1$ of the $k+2$ omissions have
expansion rank at least $s/4$.

The [short powers and Jacobian argument](dyadic-gradient.md#short-powers-and-jacobian-rank)
now takes place in characteristic zero without changing $h$ or $r$.
In a column with $z_0$ available sites the number of counted ordered
tuples is at most $\binom sr(sh)^r(z_0)_{s-r}$. For each message
with between $k+2$ and $k+s+1$ hits and a coset with $e$ errors,
we have at least $(e-24s^2)_+^s$ choices before making omissions.
Summing over cosets by convexity gives at least $(n/M)\eta^s$.
The [incidence count](dyadic-gradient.md#the-finite-estimate)
therefore gives (8), including its first term for messages with
at least $k+s+2$ hits.

## 4. Explicit scales

Choose $s$ as in (1), with $s\ge2^{16}$, and $M$ the smallest
power of two at least $2^{40}s^3$. Thus
\[
     2^{39}s^3\le D<2^{40}s^3,\qquad
     n\ge J\ge 2^{44}s^5 .
\]
In particular $M\mid n$ and $2\le s\le\min(D,n-k-2)$. Using
$\binom sj\le2^s$ and $\log_2(s+1)\le s$, we get
\[
 \log_2(4sR)\le \log_2(4s)+(s+1)\log_2(s+1)+s(s+1)
             \le 3s^2 .
\]
Also $\log_2(3D^3)<122+9\log_2s\le s^2$, so
$D\log_2(DQ)<2^{42}s^5<J$. Hence the characteristic hypothesis
holds. Write $\rho=k/n$ and put
\[
       x=1-\frac{\eta}{(1-\rho)M}
       \le\frac{2(s+1)}n+\frac{48s^2}{M}.
\]
Then $2sx\le1$ and $2s^2/n\le1$, so in particular $\eta>0$.

Divide the second term of (8) by $P$. As in the
[gradient estimate](dyadic-gradient.md#choice-of-scales),
cancelling the factorials bounds this ratio by
\[
 \frac{n}{k+1}(1-x)^{-s}(1-s/n)^{-s}
             \binom sr\left(\frac{sh}{\rho M}\right)^r .
\]
Each reciprocal power is at most two by Bernoulli's inequality.
Since $h\le2\sqrt{Ms}$ and $\binom sr\le(3s/r)^r$, the last two
factors together are at most
\[
       \left(\frac{96s^2}{r}\sqrt{\frac{s}{M}}\right)^r
       \le(288000/2^{20})^r\le2^{-r}.
\]
The first term of (8) divided by $P$ is at most
$2n(16(s+2)/n)^{s+2}\le2^{-s}$ since $n\ge512(s+2)^2$.
Thus $L(k+2)/P\le65\cdot2^{-s/3000}\le2^{-s/6000}$.

Finally assume (2). We have
$\binom n{k+1}\ge(n/(k+1))^{k+1}\ge 2^{n/32}$ since $k+1\le
n/\sqrt2$ and $k+1\ge n/16$. It follows that
$\log_2 p\ge\log_2 B\ge n/32-\log_2n-2^{-24}n^{1/5}\ge n/64$.
Hence $s\ge2^{16}$ and $s\ge n^{1/5}/2^{11}$, so
$s/6000\ge 2^{-24} n^{1/5}$. This gives safety at $k+2$ hits.
For $k+1$ hits, normalize the grid to the subgroup. Some constant
coefficient $c$ is shared by at least $P$ distinct monic locators
$L_T(X)$ of $(k+1)$-sets, since there are at most $n$ choices for
$c$. The messages $(X^{k+1}+c-L_T(X))/X$ have degree below $k$
and agree with $(X^{k+1}+c)/X$ on their sets. Repeating the row
gives failure at any positive width. Monotonicity proves (2).

## 5. Verification scope

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/DyadicBoxPolarization.lean)
proves (4) for additive automorphisms under the digit-separation
hypothesis. The formal proof uses a single induction, bounding the
$D$th power of the product to combine (5) and (6) without indexing
the final families. The theorem `bounded_shifts` also proves
the $24i^2$ bound for the two boxes of integer combinations at
radius $Q$, allowing independent coefficients. For (7) use the
same coefficient vector in each box and $A\le Q$. The field norm
argument and list estimate remain written proofs.

The [finite checks](../../../scripts/probes/probe_dyadic_boxes.py)
build both sets in every pairing and count all fibers on 90 examples.
They also compare equal and independent coefficient witnesses on
160 examples and check 28 rate and scale combinations. These are
regression tests. The proof applies beyond the samples.

~~~sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/DyadicBoxPolarization.lean
python3 -B -O scripts/probes/probe_dyadic_boxes.py
~~~
