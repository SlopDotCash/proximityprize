# Which agreement masks can share one pair of received words?

The [rank gap](mca-reciprocal.md) detects a quotient by looking
only at sets. But a set can look perfectly good in isolation and
still rule out most other sets. Here are two ways to use that
difference. One rules out a family that fits the numerical size of
the prize problem almost exactly. The other turns an entire branch
of the inverse theorem into an equivalent problem on 255 sites.

Use $m=2^{22}$, $n=256m$, $k=128m$, $g=2452$, $A=132m+g$ and
$B=\lfloor p_{\rm BLS}/2^{128}\rfloor$. Use one received pair on
$\mu_n$ over the BLS scalar field, with distinct bad challenges
$t_i$ and one $A$-site badness witness $S_i$ per challenge.
We allow any larger witnesses to be trimmed while preserving
badness as in the rank theorem. Write $M$ for the number of labels.

## 1. How much of each mask must be private?

Suppose there is a common set $Z$ of $z$ sites and $N$ disjoint
blocks of $d$ sites each, disjoint also from $Z$. Each witness
consists of $Z$ and the blocks in an $r$-subset $T_i$ of the $N$
blocks. No conditions on the locations of the blocks are needed.
For any $0\le t<r$ such that $(t+1)d\le A-k$,
$$
             M\binom{r-1}{t}\le\binom{N}{r-t}.                    \tag{1}
$$

Call a set of blocks bad if on the union of those blocks with
$Z$ the two received rows cannot both be interpolated in degree
below $k$. Every bad subset of $T_i$ is **private** to label $i$.
Indeed two folded messages give interpolants of the two rows
on their common sites by subtraction and division by the nonzero
difference of the challenges.

Why are there so many bad subsets? Start with a bad set of $h$
blocks and consider erasing any one block. Provided $h>r-t$, at
most one erasure can make the set good. Otherwise the explanations
after two distinct erasures agree on at least
$z+(h-2)d\ge A-(t+1)d\ge k$ sites. They coincide and together
explain the full set. Hence there are at least
$(r-1)(r-2)\cdots(r-t)$ ordered deletions that stay bad throughout.
Each final set is charged at most $t!$ times. This proves (1).

The order of deletion is important. Comparing two final sets
directly would require room for $2t$ lost blocks. With that much
room one can even distinguish a particular block of $T_i$.
Every shared final set has the same joint explanation by overlap.
Some block must be missed by all these sets, since otherwise that
explanation works on $T_i$. The stepwise count does without this
extra conclusion.

### An example that fails by thirty bits

Take 131 different values of $X^{m/2}$ from $\mu_{512}$, with no
two opposite. Use their full fibers as blocks and choose any
$A-65m/2$ common sites elsewhere. Choose 65 of the 131 blocks.
There are
$$
              \binom{131}{65}
               =188694833082770476622296176145946360850>B
$$
distinct masks. All their patterns on $m$-fibers differ. On
removing the common factors the two locator systems are the
complete polynomial spaces through degrees 65 and 66 in $X^{m/2}$.
Indeed the products omitting one member of a fixed set of $s+1$
roots are independent in degree $s$ by evaluation on those roots.
The product space has dimension 132 even over $K(X^{128m})$
since the extension in this coordinate has degree 256.

Thus a hypothetical strengthening of the rank theorem that forced
one common pattern through rank 132 would fail for sets. For one
actual received pair, (1) with $t=7$ gives instead
$$
              M\le\binom{131}{58}/\binom{64}7 < 2^{97}.
$$
The obstruction does not depend on the arrangement of the common
sites or on special positions of the 131 fibers.

## 2. A rank condition using the constant field

Write $R,S$ for the dimensions of the spans of the selected
locators and their complements **over the constant field**.
For actual bad witnesses,
$$
                   M>B\quad\Longrightarrow\quad R+S\ge134.       \tag{2}
$$
Moreover, if the two spaces are scaled sequences of powers of a
common rational function, then $R+S\ge149$.

To prove this, put $r=R-1,\ s=S-1,\ N=r+s$. Unless the two
spaces are compatible in the sense of
[the progression lemma](mca-reciprocal.md#6-the-last-dimension-in-one-class),
$N\le131$ is already impossible by the ordinary or discounted
binomial bound there. In the compatible case strip both common
factors and represent the rational generator by relatively prime
homogeneous forms of degree $d$. The degree-$r$ products of these
forms have no common zero, and similarly on the other side.
Thus, up to scaling, the stripped spaces are exactly these pullbacks.
For precision, homogenize each original space to the degree of its
monic factors, remove the homogeneous common divisors, and compare
the local minimum order in the two basepoint-free presentations.
The rational multiplier then has order zero everywhere.

The common product of the stripped systems at each label is
therefore a pullback of a *fixed* binary form of degree $N$.
Substitution is injective since the generator is nonconstant.
This common product divides $X^n-1$, so the $N$ roots downstairs
are distinct and each gives a whole unramified fiber of size $d$
on the grid. These are exactly the blocks of Section 1.

The ordinary binomial bound requires $N\ge131$. In particular
$d\le n/131<2m$. If $m<d<2m$ then $Nd\le n$ and
$N\ge131$ give
$$
              Nd>\tfrac25 n+14d .
$$
The [full-fiber estimate](mca-fiber-compression.md#how-much-of-the-grid-can-lie-in-nearly-full-fibers)
applies since $d<n/4$. It forces the generator to be cyclic or
dihedral of power-of-two degree, impossible strictly between
$m$ and $2m$. More explicitly the bound on independent components
there excludes any such component, and the remaining components
are graphs of scalings and inversions preserving the grid on
these full fibers. Their group has order a power of two.
Thus $d\le m$. We may delete three blocks in (1) whenever
$r\ge4$. For $131\le N\le146$ this yields
$$
          M\le \frac{\binom{N}{r-3}}{\binom{r-1}3}\le B,
$$
and $r<4$ is trivial by the ordinary count. This proves both
claims. At $N=131$ the much simpler single deletion already
suffices since $2d<4m$.

## 3. What the rank-128 alternative actually means

Put $Y=X^m$. Consider existence of a population $M>B$ as above
with
$$
       \dim_{K(X^{128m})}\langle L_i/L_j:i,j\rangle=128.
$$
This is **equivalent** to existence of a scalar received pair on
$\mu_{256}\setminus\{\rho\}$, for some $\rho$, with more than $B$
bad labels at **132 agreements in dimension 128**. The omitted
point can be specified in advance by scaling. A positive answer
implies failure of the original unrestricted problem already at
**515,899,393 errors**.

### From the original grid to the punctured quotient

By the rank theorem remove the common sites $Z$ and the unused
sites. On the varying fibers let $D\subseteq\mu_{256}$ be the
quotient grid and let $T_i\subseteq D$ have size $a$, with
$|D|=a+b$. We have
$$
           |Z|=(132-a)m+g,\qquad a\le132,\quad b\le123.
$$
There are at most $\binom{a+b}a$ masks, forcing $a\ge5$.
In fact (1) with $t=3$ and the two degree bounds force
$$
                     a\ge50,\quad b\ge45,\quad a+b\ge147.
$$

Interpolate both rows on $Z$, subtract these fixed polynomials
from the rows and their folded linear combination from each
message. Then divide by the vanisher of $Z$. This is possible
since $|Z|<k$, and gives the shortened dimension
$$
                        (a-4)m-g .
$$
The transformation preserves both folded agreement and failure of
joint interpolation on the designated sets. Any new interpolation
lifts by multiplying back and restoring the fixed interpolants.

On each remaining full fiber use the unique representation in
$1,X,\ldots,X^{m-1}$ of the two shortened received words. Each
coefficient gives two words on $D$. Decompose the shortened
messages in the same way, with coefficients in $Y$. By uniqueness
on each fiber, their folded agreements on $T_i$ hold separately
in all $m$ components. The first $m-g$ components have dimension
$a-4$, the last $g$ have dimension $a-5$. Joint interpolation of
all the components in their respective dimensions would reconstruct
a joint explanation of the shortened pair.

To put every component in dimension $a-4$, use both the original
and the $Y$-multiple of each shorter component. If a scalar row
and its multiple have interpolants $P,Q$ there in dimension $a-4$
on $T_i$, then $YP-Q$ has degree at most $a-4$ and $a$ roots.
Hence $Q=YP$ and $P$ has degree below $a-5$. Thus nonjointness
is preserved. Now project all components by a single scalar
linear combination. For each chosen label the projections
allowing joint interpolation on its set form a proper subspace.
Even $p$ proper subspaces cannot cover a space over $\mathbb F_p$,
as they have a common zero and at most $p^{h-1}$ points each in
dimension $h$. Choose one projection avoiding all of them.
This is the mechanism of [interleaving stability](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean).

Finally add $132-a$ fresh common quotient sites outside $D$.
There are enough since $b\le123$, with at least one site to spare.
Multiply the quotient rows and messages by the vanisher of these
new sites and give both rows value zero there. Any joint explanation
would divide back since it vanishes at the added sites. The dimension
is now 128 and the new designated sets have size 132. Extend the
words arbitrarily to the desired 255 sites.

### From the punctured quotient back to the original grid

Take any $1\le e<m$ and choose $e$ common sites above $\rho$,
with vanisher $P(X)$. Lift both quotient words and all messages by
substitution of $X^m$ followed by multiplication by $P$. Put both
received rows equal to zero at the common sites. The degree bound is
$127m+e<128m$. The folded agreements number $132m+e$.

A joint explanation on the lifted sets would vanish on the common
sites, hence divide by $P$. Its residue-zero component in $X$
modulo $m$ would then interpolate the quotient rows in dimension
128, since agreement holds on complete fibers and
$\lceil(128m-e)/m\rceil=128$. Thus every selected label stays bad.
For $e=g$ the lifted masks have ratios in $K(Y)$, giving rank 128
by the rank theorem. For $e=m-1$ the score is $133m-1$, giving
the stated failure ceiling.

## Verification and limits

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaPrivateSubsets.lean)
checks the abstract private-subset count, the successive deletion
induction, the overlap arithmetic and the bound for the 131-block
example. The [integer verifier](../../../scripts/probes/probe_mca_private_subsets.py)
checks the numerical windows and a small finite-field model of the
two dimension changes. The geometric progression criterion and the
reduction to 255 points are written arguments. A proof on those
255 points would resolve the rank-128 case. It would still leave
the larger ranks of the original problem.
