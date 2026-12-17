# A joint rank bound for messages and complementary locators

At the BLS scalar prime, any over-budget Reed–Solomon list with at
least $k$ agreements has **combined affine dimension at least 131**
for its messages and monic complementary locators. If the messages
satisfy one nonzero differential equation of order at most four and
total jet degree at most six, the minimum rises to **132**. Both
conditions hold for every choice of marked hits of the given size.
These are necessary conditions. The dimensions of general lists
remain uncontrolled, so no unrestricted first-failure integer follows.

The motivation is the [shared label in OpenAI's *Arithmetic tensor geometry*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L601-L616).
The [residue-field approximation in *The abc conjecture*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L3727-L3743)
is asymptotic for a fixed list of tensors over a number field.
Here we construct an identity matrix directly over the given field.
Neither preprint is a theorem input. Compared with the
[separate dimension bounds](mca-locator-dimension.md), this gives
a tradeoff between the two dimensions on the same scalar list.

## Two ways to recover a label

On an injective grid $\Omega$ of size $n$ over any field $F$, let
$M\ge2$ distinct polynomials $f_i$ of degree below $k$, $1\le k\le n$,
agree with a common received word $y$ on sets $S_i$ of size $A\ge k$.
Extra hits are allowed. Put
$$
 L_i(X)=\prod_{x\in\Omega\setminus S_i}(X-x),\quad
 u_i=y-f_i|_\Omega,\quad v_i=L_i|_\Omega .
$$
Let $r,s$ be the affine dimensions of the $f_i,L_i$ respectively.
Their associated row spaces $U=\langle u_i\rangle,V=\langle v_i\rangle$
have dimensions $r+1,s+1$. Indeed $y$ cannot be a codeword by
uniqueness from $k$ hits. The locators are monic of one degree below
$n$ and evaluation is injective. We have
$$
 u_i(x)v_i(x)=0,\qquad
 |\operatorname{supp}u_i\cap\operatorname{supp}v_j|\ge A-k+1
 \quad(i\ne j),
$$
since the distinct polynomials coincide on at most $k-1$ sites.

Fix $i$ and start with $W=U$. While some other $u_j$ remains in
$W$, choose a site with $v_i(x)u_j(x)\ne0$. Intersect $W$ with
the kernel of that coordinate. Each step drops dimension by one
and preserves the nonzero $u_i$, so this takes at most $r$ steps.
The product of the chosen coordinates on $V$ is nonzero at $v_i$
and zero at every other $v_j$, since each removed $u_j$ was nonzero
at a selected coordinate. Repeat a nonvanishing coordinate to reach
degree $r$. Rescaling gives a diagonal test with unit diagonal.
Exchanging $U,V$ gives the same result on $u_i$ in degree $s$.
Thus both homogeneous evaluation maps have rank $M$, and
$$
                    M\le\binom{r+s}{r}.                              \tag{1}
$$
In particular, polynomials of degree at most $s$ in affine message
coordinates realize every function on the list by substitution in
the second test.

For an interleaving of any finite positive width, pack the rows
with successive powers of an indeterminate over $F(T)$. Distinctness
and the marked hits survive, and the packed affine dimension over
$F(T)$ is at most the original affine dimension over $F$. The
locator dimension is unchanged. The differential refinement below
requires an equation on the scalar or packed messages themselves.

## Restriction to whole subspaces

More generally take subspaces $U_i\subset U$, $V_i\subset V$ of
positive dimensions $a,b$ in ambient row spaces of dimensions
$R,S$. Require coordinatewise disjointness for every pair from
$U_i,V_i$, and intersecting supports for every pair of nonzero
vectors from $U_j,V_i$ when $i\ne j$. With $d=R-a$ the map on
formal homogeneous polynomials
$$
 \operatorname{Sym}^d(V^*)\longrightarrow
       \bigoplus_i\operatorname{Sym}^d(V_i^*)
$$
is surjective. In particular
$$
             M\binom{d+b-1}{d}\le\binom{S+d-1}{d}.                  \tag{2}
$$

To prove surjectivity fix $i$. For each $U_i\subset W\subset U$
let the competitors be $j\ne i$ with $W\cap U_j\ne0$. We can
prescribe any form of degree $\dim W-a$ on $V_i$ while vanishing
on every competitor's $V_j$. With no competitors this follows by
extending linear forms. This covers dimension $a$ because
$U_i\cap U_j=0$. Otherwise choose a nonzero vector in $W\cap U_j$
for one competitor. The coordinates in its support span $V_i^*$
on restriction, as their common kernel in $V_i$ is zero. Ignore
coordinates vanishing identically there. Each remaining coordinate
cuts $W$ properly and preserves $U_i$. Expand the prescribed form
as a sum of these coordinates times forms of one lower degree.
For each term apply induction on the cut space. Any competitor lost
in this cut has a nonzero coordinate on $U_j$ there, so the chosen
linear factor vanishes identically on $V_j$. This proves the claim.
Taking $W=U$ and summing over $i$ proves (2), also with sides exchanged.

For the list use $U_i=u_iF[X]_{\le t}$ and $V_i=v_iF[X]_{\le w}$,
multiplying evaluations coordinatewise, with $t,w\ge0$ and
$t+w\le A-k$. The two multipliers can erase at most $t+w$ common
sites. Thus the cross condition holds and the subspace dimensions
are $t+1,w+1$. In particular at $t=0$ put
$S_w=\dim\langle X^j L_i:0\le j\le w,\ 1\le i\le M\rangle$.
Evaluation preserves this dimension since $n-A+w<n$. We get
$$
                  M\binom{r+w}{r}\le\binom{r+S_w-1}{r}.             \tag{3}
$$
The [multiplication kernel](mca-syzygy.md) at width $w+1$ has
dimension $(s+1)(w+1)-S_w$. Thus a sufficiently large kernel
can itself certify a list bound given $r$.

## Spending dimension on a common equation

Assume characteristic zero or characteristic greater than $\max(k,d)$,
and suppose each message satisfies
$G(X,f,f^{[1]},\ldots,f^{[j]})=0$ with Hasse derivatives and a
nonzero polynomial in the jets over $F(X)$ of total jet degree
$d\ge1$. Partition $r$ into block sizes $\ell_\nu>j$. Then
$$
 M\le [z^s]\frac{\prod_\nu
 \left(1-z^{d-1}(1-(1-z)^{\ell_\nu-j})\right)}
 {(1-z)^{r+1}} .                                                     \tag{4}
$$

Clear coefficient denominators and extend the field by independent
generic centres, one per block. The Taylor coefficients
$c_0,\ldots,c_{\ell_\nu-1}$ of the message at the corresponding
centre, taken together, are affine coordinates on the message span.
Indeed restrict at each step to the direction space annihilated by
the earlier coefficients. Choose $\ell_\nu$ independent polynomials
there with distinct leading degrees. The determinant of their first
$\ell_\nu$ Taylor coefficients has leading scalar proportional to
the Vandermonde in those degrees divided by $\prod_{i<\ell_\nu}i!$,
nonzero by the characteristic assumption. Thus each new block has
full rank. Extension of scalars preserves the interpolation rank.

Let $j'$ be the highest jet occurring in the degree-$d$ part of
$G$. Order monomials by total degree then lexicographically, higher
indices first within each block. In that block use the Taylor
coefficients of $G$ of indices $0\le t<\ell_\nu-j$.
The first leading monomial is $m_\nu c_{j'}$ for some monomial
$m_\nu$ of degree $d-1$. For $t>0$ the highest variable in the
degree-$d$ part is $c_{j'+t}$. It occurs linearly with coefficient
$\binom{j'+t}{j'}$ times the last occurring partial of the degree-$d$
part evaluated at the centre and initial jets. This follows by
putting all $t$ increments on one highest jet. Its leading monomial
is $m_\nu$ since the initial leading term differentiates with nonzero
coefficient. Hence the leading monomials are precisely
$m_\nu c_{j'+t}$ for the indicated indices.

Reduction by these equations never raises total degree and leaves
a spanning set of monomials divisible by none of these leading terms.
In a block the excluded multiples are $m_\nu$ times monomials using
at least one of the $\ell_\nu-j$ indicated variables. Their series is
$z^{d-1}(1-(1-z)^{\ell_\nu-j})/(1-z)^{\ell_\nu}$. The blocks use
disjoint variables. Multiply the surviving series, then by $1/(1-z)$
to count through degree $s$. The interpolation following (1) proves
(4). Only spanning is needed.

## Exact checks and sharpness

For a list exceeding the indicated budget, central binomial coefficients
give the following necessary conditions from (1).

| Budget | Minimum $r+s$ | Possible $r$ at that sum |
|---|---:|---:|
| $2^{30}$ | 33 | 16–17 |
| $2^{31}$ | 34 | 16–18 |
| BLS scalar budget | 131 | 62–69 |
| $2^{128}-1$ | 132 | 64–68 |

At sum 131 use ten blocks as equal as possible in (4). At order
four and degree six the maximum over $62\le r\le69$ is
$149587748802559631598458196802601583438$, below the BLS budget
$154095187621958656428822154526901524485$. Smaller orders or degrees
only decrease the count, since they increase the number of forbidden
variables or shorten the common factor. This proves the stated
conditional minimum of 132.

For equality in (1), let $n=Nh$ be dyadic with $n$ distinct roots
of unity in $F$, take $h\ge2$, $1\le r<N-1$, $s=N-1-r$, $k=rh$.
On $\mu_n$ put $Y=X^h$ and take $H$ monic of degree $h-1$ with
roots $\mu_h\setminus\{a\}$ for a fixed $a\in\mu_h$. For each
$r$-subset $T$ of $\mu_N\setminus\{1\}$ use
$$
 y=HY^r,\qquad f_T=H\left(Y^r-\prod_{z\in T}(Y-z)\right).
$$
Leading cancellation gives degree below $k$. There are exactly
$k+h-1$ hits, and the complementary locator is
$(X-a)\prod_{z\in\mu_N\setminus(\{1\}\cup T)}(Y-z)$.
The two affine dimensions are at most $r,s$ by inspection. Both
bounds are attained by (1) since the list contains $\binom{r+s}{r}$
distinct messages. For example, $n=2^{30},N=256,r=128$ at BLS gives
an over-budget list at 541065215 agreements.

Run the [checker](../../../scripts/probes/shared_locator_rank.py)
with assertions enabled.

    python3 -B scripts/probes/shared_locator_rank.py

It checks (4) against small monomial enumerations and tests the
35-message equality case $n=16,h=2,r=3$ at primes 17, 97, the two
named primes and BLS. Over $\mathbb F_{17}$ it also verifies the
one-sided shift restriction ranks 140 on 220 columns and 175 on
330 columns. The general results above are written proofs.

## Lean

[SharedLabelBound](../../../ArkLib/Research/ProximityGap/Frontier/SharedLabelBound.lean)
proves inequality (1) with no hypothesis left. `card_le_choose` is the
statement for two families of vectors on a finite set. The site
selection is `exists_sites`. The count of monomials enters through
a factorization of the diagonal test matrix over multisets of
coordinates, `rank_prod_le`. `list_card_le_choose` applies it to
distinct polynomials of degree below $k$ with at least $k$ marked
hits each, on an injective grid over any field. The marked sets may
have different sizes. `bls_dimension` gives combined dimension at
least 131 above the BLS scalar budget. Inequalities (2) through (4)
and the interleaved reduction remain written.
