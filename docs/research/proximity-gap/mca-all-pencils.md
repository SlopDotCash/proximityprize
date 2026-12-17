# What the two poles can remember

A large family of explanations can be built by taking roots in a
binary tree, arranging for every explanation to have the same
values at two poles, then extending each explanation to one more
group of sites using its derivative. In that picture the tree
looks like a convenient choice by the constructor. What if we
specify just the denominator of the ordinary received values and
let both numerators, the padding point and the exceptional values
vary?

For the class below the tree reappears. The products specify
integer path sums. These sums need not be the ones in the known
example. The same local counting rule, applied to every possible
path vector, shows that most of the alternatives give too few
different derivatives. One case looks large until we count how
often an empty branch and a full branch have exactly the same
effect. It is possible to count these two possibilities together
without deciding which of them to use.

There is another way in which the apparent freedom is deceptive.
A discrepancy that loses a whole fiber might have many more
possible derivatives. To recover enough hits it needs a large
group of identical equations at one of the poles. That group
has already used up the sites one would like to use to translate
many different derivatives independently. A single incidence
inequality accounts for both costs.

## Statement

Use the BLS scalar field of size $p$, the grid $\mu_n$ and
$$
 m=2^{22},\quad n=256m,\quad k=128m,\quad
 B=\lfloor p/2^{128}\rfloor,\quad Y=X^m,\quad D(Y)=Y(Y^2-1).
$$
Choose any $a$ on the grid with $\rho=a^m\ne\pm1$. The ordinary
sites are all sites other than $a$ and the two poles $x^m=\pm1$.
Allow arbitrary received pairs on the exceptional sites. On
the ordinary sites suppose that, after subtracting two codewords,
$$
 u(x)+t v(x)=\frac{A_t(y)}{(x-a)D(y)},\qquad y=x^m,
 \qquad A_t=A_0+tA_1,\quad \deg A_t\le132,\quad A_t(\rho)=0 .
$$
All choices of representation are allowed, fixed for a given pair.
A label qualifies if it has an actual MCA witness with polynomial
$f$ of degree below $k$ after the same subtraction, such that
on **each nonpole fiber** where $(X-a)f$ is nonconstant, the value
$A_t(y)/D(y)$ occurs at most **99,097 times**. In particular this
includes every witness with $(X-a)f\in K[Y]$, where $K$ is the
scalar field. The eligible labels can use different witnesses.

**Theorem.** The first failure for this class is exactly
**520,091,245 errors**. At $132m+2452$ hits each such pair has
fewer than $B$ qualifying labels. At $132m+2451$ hits one such
pair has more than $B$. The latter assertion follows from the
[eighth-root example](mca-phase-collisions.md#moving-the-padding-changes-the-answer),
whose ordinary numerator is $(Y-\rho)L_{T_0}$ and whose witnessing
messages have the indicated quotient form.

This is a computer-assisted written theorem. It removes the
initial-mask and overlap hypotheses of the
[previous converse](mca-fiber-values.md) in favor of a hypothesis
on the ordinary received values. It leaves open both arbitrary
ordinary values and high repetition on nonconstant fibers.

## The four linear forms

Write $g=2452$. If a positive residue coefficient of $(X-a)f$
modulo $m$ is nonzero it has degree at most 127 in $Y$. It can
vanish on at most 127 fibers. On all other nonpole fibers use
the repetition bound. The resulting upper bound is
$$
       127m+127\cdot99097+2m+1=132m+g-44.
$$
Thus $(X-a)f=F(Y)$ and $F(\rho)=0$, $\deg F\le128$.
The argument is the [fiber count](mca-fiber-values.md#forcing-a-polynomial-in-the-quotient-coordinate).

The four linear forms on homogeneous challenge coordinates are
$$
       [Y^{132}]A_t,\quad A_t(0),\quad A_t(1),\quad A_t(-1).
$$
If their rank is two, apply the [moving-pole proof](mca-moving-poles.md)
after the reduction just made. The quotient witnesses there have
no nonconstant fibers. If their rank is zero, $A_t/D$ is a polynomial
of degree at most 128 vanishing at $\rho$, and dividing by $X-a$
gives an affine family of codewords. All witnesses agree with this
family at at least $k$ ordinary sites and therefore equal it.
Badness requires a nonidentity hit, with at most $2m+1$ labels
in total.

In rank one make a linear change of the two received rows, sending
a kernel direction to the second row. Subtract its quotient codeword
as above. This is an invertible projective reparametrization of
the challenges, with at most one original label lost to infinity.
Joint explainability is preserved by the invertible change, and
scaling and subtracting quotient messages preserves the quotient
form of the witness. We now have a fixed ordinary pair
$(A/((X-a)D),0)$. Write
$$
 E=A-DF,\qquad \alpha=[Y^{132}]A,\qquad v_0=A(0).
$$
The polynomial $E$ is nonzero by rank one. It has at least 131
distinct nonpole roots including $\rho$. Indeed $r$ such roots
supply at most $rm-1$ ordinary hits. Call the witness **regular**
for 132 roots and **irregular** for 131. Even granting $a$ they need
at least $g$ and $m+g$ pole hits, respectively.

For each pole group the sites there by identical equations
$$
          F(\sigma)=(x-a)(u(x)+t v(x)),\qquad \sigma=x^m=\pm1 .
$$
The right sides are affine. Discard at most $2\binom m2<m^2$
labels at which distinct equations at the same pole coincide.
Each remaining witness meets at most one group at either pole.
A group is active if its slope is nonzero.

For **a fixed $E$**, at most $2m+1$ labels can use it. The witness
message is fixed and paired with zero it explains both ordinary
rows on every ordinary hit. If all its exceptional hits were also
identities this would be a joint explanation. Each exceptional
nonidentity site selects at most one label. This argument uses
badness of the actual pair.

## The two types of locator

Suppose first that $A(1)A(-1)\ne0$. A regular witness gives
$$
              E=\alpha(Y-\rho)L(Y).
$$
Here $\alpha\ne0$ and $L$ is monic of degree 131 with simple
nonpole roots, **omitting** $\rho$. Its values at $0,1,-1$ are
specified. At either pole
$$
              D'(\sigma)F(\sigma)=A'(\sigma)-E'(\sigma),
$$
so the amplitude $F(\sigma)$ is an affine function of $L'(\sigma)$
with nonzero slope.

There is one special case. Suppose such a regular locator has
equal sibling occupancies and path sum seven, as defined in the
[phase calculation](mca-phase-collisions.md), with $\rho$ of
order four or eight. Take it as $L_0$. After scaling by $\alpha$,
subtract the codeword with numerator
$$
          (A/\alpha-(Y-\rho)L_0)/D.
$$
Here a numerator means the polynomial before dividing by $X-a$.
It is polynomial by the three fixed evaluations, has degree at
most 128 by cancellation of the leading coefficient, and vanishes
at $\rho$. In fact it is the normalized regular message. The new
ordinary pair is $((Y-\rho)L_0/((X-a)D),0)$. Every mask of the
same phase now supplies an ordinary interpolant by replacing
$L_0$ with $L_0-L_T$ in this expression. Hence the initial
interpolation hypotheses hold. Apply the
[quotient converse](mca-fiber-values.md) to the **whole** pair,
including the irregular witnesses. Equivalently use its count
after normalization, which already allows one projective exception.
No collision deletion is required for this case.

To see the scope of this reduction, index the grid by
$\zeta^u$, $\zeta=7^{(p-1)/256}$, $u$ odd, to put $\rho$ at
index 64 or 32. Multiplication by an odd unit preserves inversion,
the sibling pairs, and doubling. It permutes primitive chords and
the coordinates of formal signed sums up to signs. Thus separation
of formal values in the fixed indexing implies separation in this
indexing by the same permutation. Equivalently, the identities
among formal cyclotomic quantities are preserved by the
cyclotomic automorphism, and the actual roots in the finite field
are just relabeled. The last-site test involving a *specific* set
of sixteen indices is run separately in all six indexings by the
verifier below.

For an irregular witness let $L$ be the monic locator of all
131 roots. It **contains** $\rho$. With $z$ the product of its
roots we have
$$
               E=L(Y)(\alpha Y-v_0/z).
$$
There are at most 256 choices for $z$. For each, both pole values
of $L$ are fixed and nonzero, and the derivative-to-amplitude
slopes are nonzero since the cofactor cannot vanish at the poles.
The expression allows a constant cofactor, an off-grid root,
a zero root or a repeated root. If $\alpha=v_0=0$ no such
nonzero discrepancy exists.

## Using one budget for both kinds of witness

The following amplitude bounds will be proved below. We have
already treated the special case, so it may be excluded.
For simple locators with both pole values fixed, at each pole
the numbers of different derivatives are bounded by
$$
 \begin{aligned}
 K_0&=43973087248708714665069250542158182
                  &&\text{for the regular omission},\\
 K_1&=68582462248708714665069250542158182
                  &&\text{for the mandatory root}.
 \end{aligned}
$$
Thus an active group meets at most $K_0$ regular labels and
at most $K_1$ irregular labels for each $z$. An inactive group
fixes a derivative. The [fixed derivative lemma](mca-moving-poles.md#arithmetic-lemma-for-arbitrary-simple-locators)
gives at most $2^{85}$ locators, hence at most $(2m+1)2^{85}<K_0$
labels for either type at a fixed cofactor.

Choose one witness per label. At a group of size $s$ count
$\min(s,g)$ units for each regular label using it. For each
irregular label using it count $g$ units if $s>m/2$ and zero
otherwise. Every label gets at least $g$ units. Each group
supplies at most $sK_0$ units, immediately for $s\le m/2$, and
for larger groups because
$$
             2g(K_0+256K_1)\le mK_0 .
$$
This pays for all 256 possible cofactors at once. Including
the discarded labels, the count is at most
$$
     1+m^2+\lfloor 2mK_0/g\rfloor
        =150437598482551351349558433437191127121 < B .
$$

### When one pole cancels

If $A(\sigma)=0$ for a pole $\sigma$, it is an extra root
of $E$. There cannot be two such poles. All witnesses are
irregular with $E=\alpha(Y-\sigma)L$ and $\alpha\ne0$. The
product $z$ is fixed by $E(0)$, and $L(-\sigma)$ is fixed
and nonzero. At the canceled pole
$$
        \alpha L(\sigma)= A'(\sigma)-D'(\sigma)F(\sigma).
$$
After the collision deletion the group pairs used have total
size at least $m+g$. Any two pairs share a group since two
disjoint pairs would use more than $2m$ sites. In a bipartite
graph these pairs form a star. Indeed if two different pairs
share their first group, every other pair must have it too.
Every participating group has at least $g$ sites, so at most
$\lfloor m/g\rfloor=1710$ pairs occur.

If the canceled group is active, $L(\sigma)$ identifies the label.
The [product identity](mca-moving-poles.md#counting-possible-products)
at fixed $z$ gives at most $2P$ values with
$P=2155615762788610795634894015020657$, and $2P<K_1$.
If inactive it fixes $L(\sigma)$. The other group's amplitude
is still a nonconstant affine transform of $L'(-\sigma)$.
The bound $K_1$ applies for an active other group, and the fixed
derivative bound applies otherwise. Thus even allowing the
discarded labels the count is at most $1+m^2+1710K_1<B$.

## Uniform derivative counts

Use the [tree and arithmetic lemma](mca-moving-poles.md#arithmetic-lemma-for-arbitrary-simple-locators).
For clarity write $c_j$ for the number of roots in the inverse
pair with indices $\pm j$, $1\le j\le127$. A block has the
two inverse pairs $j,128-j$ with $1\le j<64$. Its imbalance
and deviation are
$$
       \delta_j=c_j-c_{128-j},\qquad
       d_j=(c_j+c_{128-j}-2)/2 .
$$
The 32 paths consist of six blocks, from folded odd indices
to 32 by doubling and folding modulo 128. They form a binary
tree of height six with leaves of height one. The inverse pair
at 64 is separate. For fixed nonzero pole values the path vector
$w$ with coordinates $2c_{64}+\sum_{\rm path}(2+2d_j)$ is fixed.
The [translated lattice estimate](mca-moving-poles.md#counting-all-orientations-efficiently)
bounds the **total** population of locators with
$\|\delta\|^2>64$ by $8C/2^{24}$, where
$$
          C=106673471897867527514560635575389998208.
$$
There is at most one other imbalance vector. Work with it for
the rest of the proof.

### A small correction for passing to one phase

For a fixed occupancy the singleton signs are free, except
possibly the sign at the marked inverse pair where we impose
membership or omission. The two pole values fix the sum of
the reversed free indices modulo 256 and the number reversed
modulo two. Indeed reversing index $j$ multiplies the value
at $-1$ by $\zeta^{-j}$ and at $1$ by $-\zeta^{-j}$. By the
[character estimate](mca-moving-poles.md#counting-all-orientations-efficiently)
the sign count for this phase is at most the unrestricted count
divided by 512, plus $2^{64}$. This holds for every subset of
free indices.

The correction must be used sparingly. The 31 internal block
occupancies together with $c_{64}$ determine all the others,
but the crude $2\cdot3^{31}$ estimate makes the correction too
large. Instead consider a height-two subtree. Prescribe all its
path targets up to a common additive shift of the targets.
The parent has at most three deviations, contiguous in steps of
one, and once it is chosen the two leaves are determined. There
can be three completions for **at most one shift**, since the
three required deviations of the first leaf must then be exactly
its entire three-element range. For a height-three subtree the
three choices at its top request three different shifts from
each child. By Cauchy–Schwarz the sum of the three products of
child counts is at most $3^2+2^2+2^2=17$. Shorter ranges can
be padded by zeros. After choosing $c_{64}$ in at most two ways
by parity and the first seven blocks in at most three ways each,
there are eight such subtrees. Thus
$$
              N_{\rm occ}\le 2\cdot3^7\cdot17^8 .
$$

We will bound the number before imposing phase by $222\cdot10^{35}$
for omission outside the special case, and $348\cdot10^{35}$ for
membership. In one omission case we count distinct sign vectors
instead of locators. In that case we justify applying the same
phase correction below. For either bound $H$ the final estimate is
$$
        \lceil H/512\rceil+2^{64}(2\cdot3^7\cdot17^8)
                      +\left\lceil8C/2^{24}\right\rceil.
$$
These are exactly $K_0,K_1$ above.

### Counting at arbitrary path targets

The degree forces $\sum d_j=(5-c_{64})/2$. A block of imbalance
magnitude $0,1,2$ has respective orientation polynomial
$$
       F=Z^{-1}+4+Z,\qquad G=2(Z^{-1/2}+Z^{1/2}),\qquad 1.
$$
Here $Z^d$ contributes $d$ to the total and to every path through
the block. The extra central pair has two choices if occupied
once, and one at either even occupancy. A prescribed omission in
a balanced block changes its weights to $(1,2,0)$. For membership
they become $(0,2,1)$.

First consider ordinary balanced weights with arbitrary integral
target vector $v$ on the leaves. At each subtree store the generating
polynomials for the totals at targets $v+t\mathbf1$, restricted to
that subtree. The exact recursion for a given vector is
$$
        P(t)=\sum_{d=-1}^1 w_d Z^d P_L(t-d)P_R(t-d).
$$
A leaf just uses the term of index $v+t$ when it exists. At height
$h$ it suffices to retain $|t|\le7-h$, since at the top we use
only $-1,0,1$. The leaf base values $-8,\ldots,8$ include all
obtainable rows and an all-zero row for everything farther away.

To make an upper bound uniform over all $v$, assign costs
$2,0,1$ to $d=-1,0,1$. Record the minimum cost of attaining each
shift, clipped at four with impossible shifts also recorded as
four. For this classification ignore the mark, even when computing
a marked polynomial. The corresponding recursion is
$$
       c(t)=\min\left(4,\min_d\{\operatorname{cost}(d)
                         +c_L(t-d)+c_R(t-d)\}\right).
$$
Among rows with the same entire cost vector keep the maximum of
each coefficient at each shift. This always dominates the exact
row by induction since all coefficients are nonnegative. The
asymmetry of the costs retains information about the direction of
a shift, which matters at total two. The six unmarked layers have
$16,37,71,55,39,23$ profiles. To mark a single block at any height
use marked weights there, then merge with an ordinary sibling at
each remaining height. Symmetry of the two subtrees makes this
sufficient for every location.

When all imbalances vanish, $c_{64}=1$. For a nonzero path target
the cost at shift zero must be positive. The maximum at total two
with one omission, including the central sign choices, is bounded
by $22024503564981021590000057315939037344$. A mark at the central
pair simply fixes its sign.

### Changing the imbalances

For coefficientwise inequalities use $\preceq$. Direct
multiplication gives
$$
 \begin{aligned}
 G &\preceq \tfrac25(Z^{-1/2}+Z^{1/2})F,\qquad 1\preceq F/4,\\
 F_{\rm omit}&\preceq (7+2Z^{-1})F/15,\\
 G_{\rm omit}&\preceq (7Z^{-1/2}+2Z^{1/2})F/15 .
 \end{aligned}
$$
Indeed $G_{\rm omit}\preceq2Z^{-1/2}+Z^{1/2}$. Reverse the
exponents for membership. A marked double imbalance either
satisfies the mark automatically or is impossible, so $F/4$
works there too. Each replacement shifts the total and the
paths through the block by the same amount. After these shifts
we can use the unmarked balanced tables above, uniformly over
the new path targets.

More explicitly let $a_1$ be the number of unit imbalances and
$b_2$ the number of doubles. In the expansion of the prefactors
let $q$ be the cumulative shift. The ordinary unit factors give
binomial weights $(2/5)^j\binom ji$ at shifts $i-j/2$ for $j$
such factors. Multiply by $4^{-b_2}$ and include any marked
factor separately.

* For $a_1$ even, take the maximum over profiles of the coefficient
  at total $2-q$ and shift zero. Multiply by two unless the mark
  fixes the central sign.
* For $a_1$ odd, $c_{64}=2$ or $0$. The targets in these two
  cases differ by two on every path. With $j=3/2-q$ take the
  maximum **within a common profile** of the sum of coefficients
  at $(-1,j)$ and $(1,j+1)$, in shift and total coordinates.
  If the central pair is marked only one occupancy works and a
  single shift-zero maximum at the corresponding total suffices.

The common base vector in the second rule is the midpoint of the
two targets. All queried path targets are integral after shifting
whenever a contribution is possible. The factors $4^{-b_2}$ are
decreasing so only $b_2=0,1$ need be tested. For $a_1\ge7$ the
[Fourier estimate](mca-moving-poles.md#counting-all-orientations-efficiently)
$2C\,2^{-7/2}<209\cdot10^{35}$ suffices. The remaining finite
sums give less than $209\cdot10^{35}$ for omission with a nonzero
imbalance, and less than $348\cdot10^{35}$ for membership with
any imbalance, including zero.

### When all deviations on paths sum to zero

Only balanced omissions with identically zero path targets remain.
Each path then has sum seven counting the central pair and one
occupancy per sibling block. Orders four and eight were treated
by normalization. The other orders mark a block of height one
through five.

In this case count the different orientation vectors. For a fixed
set of active blocks (both occupancies one), retain the **set**
of attainable pairs of common path sum and total deviation.
Start with $\{(0,0)\}$ below the leaves. If the children have
$(t,u)$ and $(t,v)$, insert $(t+d,u+v+d)$. For an active parent
use $d=0$ and weight four. For an inactive parent take the union
for $d=-1,1$ with weight one. A marked block changes four to two
and allows only $-1$ if inactive. Discard $|t+d|>6-h$ at height
$h$. Patterns giving identical sets can be counted together by
addition. At the top require $(0,2)$ and multiply by two for
the central sign. The verifier tests the top merge by intersecting
bit sets of totals. The two child path sums must agree at some
$t=-d$ and their totals must add to $2+t$.

The maximum over the five heights is
$22181161480005053046035142497402080000$.
All completions of the same signs have the same phase by the
[phase formula](mca-phase-collisions.md#three-levels-of-identification).
The pair of derivatives is also fixed, since the signed sums
specify it at fixed phase and size. Equivalently the even part
of each logarithmic derivative receives a constant contribution
per root, and its odd part only sees the signs. Thus it suffices
to take one occupancy completion per active pattern before imposing
phase. There are at most $N_{\rm occ}$ patterns. This proves the
remaining bound and completes the count.

## Verification boundary

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaAllPencils.lean)
checks the group-pair bound, the shared incidence inequality, its
numerical room condition and the final noncanonical rank-one
budget bounds from their stated inputs. The reductions, uniform
tree argument and combination with the earlier cases are written
proofs. The [new arithmetic verifier](../../../scripts/probes/probe_mca_all_pencils.py)
checks the six puncture tests, the tree bounds and the final
inequalities. Run it after the linked
[moving-pole](mca-moving-poles.md#verification) and
[phase](mca-phase-collisions.md#verification-boundary) checks.

```sh
uv run --python 3.12 --with python-flint python scripts/probes/probe_mca_all_pencils.py
```

A proof for general received pairs would still need an argument
that recovers a suitable ordinary presentation or bounds the
labels outside it. Even within a given presentation the proof
has used the repetition hypothesis to force a quotient message.
