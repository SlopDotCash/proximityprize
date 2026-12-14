# Recognizing the eighth root after permuting the axes

An inverse pair is a pair of quotient points that can exchange
their roles in an agreement mask. Suppose we can recognize those
pairs but have lost the order in which they sit on a binary tree.
Can we tell whether the pairing is centered at a physical pole?
And can we identify which point is missing?

In the following model both answers can be recovered. One part
of the proof only uses how often each sign of a change occurs
at a coordinate. The other uses a **single marginal**. The
competing omission of a sixteenth root would have enough masks
by the total count, but would need one particular pair to be
doubly occupied more often than any of the original pairs can be.

## Exact hypothesis and conclusion

Let $p$ be the BLS scalar prime, $B=\lfloor p/2^{128}\rfloor$ and
$$
          N=\lceil B/3419\rceil
            =45070250839999607028026368682919429 .
$$
The threshold arises if at most one exceptional label can be
central and each scalar core supplies at most
$\lfloor(2\cdot2^{22}+1)/2453\rfloor=3419$ other labels.

Start with the abstract [eighth-root masks](mca-phase-collisions.md#moving-the-padding-changes-the-answer),
**without** the phase restriction. There are 127 axes, each with
two possible sites. Along each path from an odd leaf to 64 under
doubling and folding, the seven occupancies have sum seven. Each
occupancy is zero, one or two. The mask has size 131 and at axis
32 one specific site is unavailable. Thus there are 126 full axes
and one single site. The common path sums imply equal occupancies
at siblings, by induction starting with two leaves. The root 64
therefore has occupancy one by parity.

Embed the 253 sites injectively into $\mu_{256}$. Suppose the two
sites of every full axis have product $p_0$ for one $p_0\in\mu_{256}$.
There is no prescribed labeling of these physical inverse pairs.
Take $s^2=p_0$ and write $L_T$ for the monic locator of the physical
mask. For a family of at least $N$ distinct masks suppose that
$L_T(s),L_T(-s)$ are constant throughout the family. If either is
zero, also require the corresponding derivative to be constant.
This last condition holds, for example, for common ordinary
agreements at that pole with messages
$$
       F+cH(X)\frac{L_{T_0}(Y)-L_T(Y)}{Y(Y^2-p_0)},\qquad Y=X^{2^{22}},
$$
provided $c\ne0$ and at least one site of that pole has $H(x)\ne0$.

**Conclusion.** The two fixed points $s,-s$ of the reciprocal
involution lie in the physical quotient and are both unused.
Normalize by dividing all sites by $s$. In this coordinate the
unavailable site opposite the single site is a primitive eighth
root. The represented masks have path sums seven in the **physical**
doubling tree as well. They occupy a common phase there, and
changing the primitive generator identifies them with a subfamily
of the standard eighth-root construction.

This does not prove the existence of the abstract tree, a common
reciprocal pairing, or the two constant evaluations for an arbitrary
MCA family. It also does not show that the permutation itself is a
tree automorphism.

## 1. How many of the sparse patterns must occur?

For a fixed occupancy vector let $f$ count freely oriented
singletons. Within the pattern the two evaluations force two
orientations in the family to have the same phase. Indeed, in the
normalized coordinate the reversal from $z$ to $z^{-1}$ changes
the factors at $1,-1$ respectively by $-z^{-1},z^{-1}$. A
constant zero factor is first removed using the derivative. In
the square case choose representatives $\zeta^j$, $1\le j\le127$
for $\zeta$ of order 256. The subset of reversals from these
representatives has prescribed index sum modulo 256 and parity.
In the nonsquare case use $\omega^j$, odd $1\le j\le255$, for
$\omega$ of order 512. Here the sum modulo 512 already gives
the parity. Both tests have 512 characters.

For any nonidentity character write $a_j=|1+\chi(j)|$ on the
available sign axes, including the parity component in the square
case. The sum of $a_j^2$ over even the whole representative
system is at most 256. In the square case this follows by summing
the cosine over the 256 residues and removing 0 and 128, with
the pure parity character giving zero. In the nonsquare case sum
over all odd residues and halve by inversion, with the order-two
character again giving zero. Thus by the arithmetic-geometric
mean inequality
$$
                  \prod_j a_j\le(256/f)^{f/2}\le2^{68}.
$$
The [integer check](../../../scripts/probes/probe_mca_permuted_axes.py)
verifies the last inequality for $1\le f\le127$ and the empty
product also fits. Summing over fewer than $2^{37}$ occupancy
patterns gives the following bound on **any** subset of patterns,
even with different required residues in each. The number of
represented masks times 512 is at most its unrestricted orientation
count plus
$$
                        E=511\cdot2^{68}\cdot2^{37}.
$$

Put $U=2^{118}$. The unrestricted count is
$24389499542759580471798606018578635008$. Adding $E$ gives
less than $512N+5U$. Both empty and occupied top blocks must
occur. Indeed the empty top alone accounts for more than the
available slack, and the occupied top includes the following
28 disjoint patterns, each of mass $U$.

Start at all ones. Call the two axes $b,128-b$ a block for
$1\le b<64$. Empty a block $a$ divisible by four other than
32. Double one child block, and double both children of its
other child. For the rules here the children of $a$ are
$a/2,64-a/2$. This gives 28 distinct changes $\delta$ of total
weight four supported on eight axes with entries $\pm1$ there.
Each preserves the path sums. The signed degree check is
$$
  \#\{\delta:\delta_j=1\}\le2,\qquad
  \#\{\delta:\delta_j=-1\}\le2
                     \qquad\text{for every axis }j.              \tag{1}
$$
An empty block has just two choices of the doubled child. A
positive coordinate can enter at most once as a doubled child
and once as a doubled grandchild.

At least 24 of the 28 patterns are represented. Also the single
site cannot be a fixed point of the involution. It occurs in
the occupied top and disappears with the empty top, contradicting
constancy at that fixed point. This leaves a genuine extra inverse
pair containing it.

## 2. An arithmetic input and a sign count

For $\zeta=7^{(p-1)/256}$ let $\ell$ be the discrete logarithms
of $1-\zeta^j$ at the 64 odd leaves $1\le j<128$. Let $T$ be the
$64\times127$ matrix of path indicators. We use the
[BLS profile certificate](https://github.com/SlopDotCash/proximityprize/blob/8756f5e9b3161aba4b1c185c3174f962105bf214/docs/research/proximity-gap/quotient-escape.md#residuals-and-profile-rigidity)
in the following form. An integral vector $v$ with
$$
 \ell^\top v=0\bmod (p-1)/256,\qquad
                  v^\top (TT^\top)^{-1}v\le135
$$
must vanish. Indeed the verifier checks the logarithms by
exponentiation and excludes nonzero kernel vectors in this
ellipsoid. For $v=Tq$ the quadratic form is at most $\|q\|^2$
by orthogonal projection. It is also at most $\|v\|^2$ for
arbitrary $v$, because the leaf columns of $T$ include the
identity matrix.

The following elementary observation is independent of that
certificate. Suppose a sum of entries of $\delta$ over any
**fixed** set of at most seven axes has a common integer value
over the represented sparse patterns. Sum first over patterns.
By (1) the absolute sum is at most 14. By constancy it is at
least 24 unless that integer is **zero**. This works after
every permutation of the axes.

## 3. Ruling out the odd coset

If $p_0$ is nonsquare in $\mu_{256}$ then the normalized sites
are odd powers of $\omega=7^{(p-1)/512}$. There are 128 inverse
pairs in this coset, of which 127 are used as axes. Squaring the
sites folds those 128 pairs two-to-one onto the 64 odd inverse
pairs of $\mu_{256}$. Multiply the two constant evaluations.
Up to a fixed factor, this gives the product of $1-z^2$ over
a normalized mask. Inverting a squared site only changes this
factor by a 256th root of unity.

Let $D$ be the coordinate map adding the two entries over each
folded pair, inserting zero for the unused axis. For two sparse
patterns the logarithm congruence therefore holds for
$v=D(\delta-\delta')$. Its squared length is at most
$2\cdot4\cdot8=64$. Hence $D\delta$ is constant. Each row uses
at most two axes. By Section 2 all these sums vanish. Their
total is four, a contradiction.

## 4. Reconstructing the profile in the square case

Now $s\in\mu_{256}$. The two fixed points are unavailable since
no full axis can contain either and the single site was handled
in Section 1. The 127 axes therefore correspond bijectively to
the 127 physical inverse pairs. Permute all changes into that
order. Modulo roots of unity the factor $1-\zeta^{2j}$ splits
into the two child factors, so a product with occupancy vector
$x$ has logarithm $\ell^\top T x$ modulo $(p-1)/256$.

For two sparse patterns the constant evaluation at $s$ gives
the congruence for $T(\delta-\delta')$ and
$\|\delta-\delta'\|^2\le32$. The profile certificate forces
$T\delta$ to be common to all represented sparse patterns. Every
path uses seven axes, so the sign count gives $T\delta=0$.
One represented sparse pattern now provides a reference with
the same logarithm modulo $(p-1)/256$ as all ones. For **every**
represented occupancy $x$, the certificate applies again with
$q=x-\mathbf1$, since $\|q\|^2\le127$. Thus $Tx=7\mathbf1$.
This argument does not take the difference of two arbitrary
patterns, which could exceed the certified radius.

The two physical evaluations now fix the usual phase by the
[phase identities](mca-phase-collisions.md#three-levels-of-identification).
In particular the product of the roots is constant as well.

## 5. One marginal identifies the missing root

It remains to identify the site opposite the single site. Odd
dilation preserves the folded doubling tree and acts transitively
on indices with a given power of two dividing them. Thus we need
only test omissions $j=1,2,4,8,16,32,64$.

Here are the details of the count. For a node $j$ with remaining
path total $t$, take the common occupancy $e=0,1,2$ of its children.
Multiply the two subtree polynomials at total $t-e$, multiply by
$X^e$ and by the number of orientations, then sum over $e$. The
orientation weights are $(1,4,1)$ normally or $(1,2,0)$ if the
omitted site is in this block. A leaf contributes $[t=0]$.
Use coefficient 65 at node 64 with total six, accounting separately
for the one root sign, with two choices unless it is the omitted
pair. To force a double occupancy, leave only the term $e=2$ at
the appropriate parent. To count the number of patterns set each
allowed weight to one.

With omission $j=1,2,4,8,64$ even the entire count plus $E$ is
less than $512N$. For omission 16 the total exceeds $512N$.
Consider the two events that physical axis 8 is double or is
not double. The number in the first event is bounded by the
largest count for doubling any **abstract** axis, because one
particular axis must map to it. The number in the second event
is bounded by its **physical** count.

| Unrestricted orientation count | Value |
|---|---:|
| Total with omission 16 | 23313226162131716706493202051994301248 |
| Of these, axis 8 double | 2804768695654970231140425493180963456 |
| Maximum double count with abstract omission 32 | 2416643920833153498347570942356414592 |

Subtract the second row from the first, add the third, and add
$2E$ for the two events. The result is strictly below $512N$.
Hence the omission must be 32 up to odd dilation. This finishes
the recognition proof.

## Checks

The [integer verifier](../../../scripts/probes/probe_mca_permuted_axes.py)
computes the pattern counts, sparse changes and error inequalities.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaPermutedAxes.lean)
checks the signed sum argument, folded contradiction, attendance
and final marginal comparison from their numerical inputs.

The external lattice input was replayed at downstream revision
`8756f5e9b3161aba4b1c185c3174f962105bf214`. At that revision run
the following from `scripts/probes` with a C++17 compiler available.

```sh
uv run --no-project --python 3.12 --with python-flint --with fpylll --with cysignals python -B - <<'PY'
from fourth_order_lists import quotient_escape as q
with q.TemporaryDirectory() as tmp:
    binary = q.compile_checker(q.PROBES / "probe_mu256_joint_transfer.cpp", tmp)
    q.profile(binary, q.P, 7, q.bls_logs())
PY
```

The run checked squared radius 135, with 5,426,738 search nodes
and zero hits. The character argument, the interpretation of the
lattice and the geometric hypotheses remain outside Lean.
