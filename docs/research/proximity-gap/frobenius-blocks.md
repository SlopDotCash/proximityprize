# What additive interpolation can certify at partial agreement

[Theorem 1 on additive certificates](https://arxiv.org/pdf/2612.22617)
preserves feasibility at the strict **all-site** threshold for affine
local lists. In the prize setting a list may be successful on only
$t<n$ sites. Here is a limitation on using the additive form at the
stricter threshold. It allows arbitrary local multiplicities and
arbitrarily high Frobenius powers.

## A block theorem

Work over a field of characteristic $p>0$. Fix $n$ distinct sites
$x_i$, a received word $y_i$, and nonnegative integers $m_i$. Let
$0<D\le n$, $t\le n$ and $1\le a<p$. Consider nonzero
$Q=\sum_j A_j(X)Y^j$ satisfying the following conditions.

1. Every positive exponent with $A_j\ne0$ has the form $j=u p^e$
   with $1\le u\le a$. We call the terms with the same $e$ a block.
2. $Q$ has multiplicity at least $m_i$ at each $(x_i,y_i)$. Equivalently,
   the coefficient of $Y^j$ in $Q(X,Y+y_i)$ is divisible by
   $(X-x_i)^{(m_i-j)_+}$. This follows by expansion in the two
   translated coordinates.
3. A common weighted degree bound $W$ satisfies
   $\deg A_j+Dj\le W$ at every nonzero coefficient and
   $W<\sum_{i\in S}m_i$ for **every** $t$-element set $S$.

**Theorem.** If
$$
                 ta(n-D)\le(n-t)pD,                           \tag{1}
$$
then all positive exponents lie in a single block. There are at most
$a$ distinct messages of degree at most $D$ agreeing at $t$ or more
sites. In particular an affine additive certificate ($a=1$) can only
give this uniform guarantee in the unique-list case.

Both the collapse and list conclusion are proved in Lean in
[FrobeniusBlocks.lean](../../../ArkLib/Research/ProximityGap/Frontier/FrobeniusBlocks.lean).
The grid can be arbitrarily labelled by a cyclic group of order $n$.
There is no compatibility assumption between its group operation and
the evaluation sites.

### Proof

Let $M=\sum_i m_i$. Average the uniform test over the $n$ translates
of any one $t$-element set in the cyclic labelling. Every index occurs
$t$ times, giving
$$
                         nW<tM.                              \tag{2}
$$

Suppose two or more blocks occur. Take the lowest active block, put
$P=p^e$, and let $H$ be its largest exponent. Thus $0<H\le aP<pP$.
Every exponent above $H$ is divisible by $pP$. In characteristic $p$,
translation $Y\mapsto Y+y_i$ of these terms still gives only exponents
divisible by $pP$. Terms below $H$ cannot contribute either.
Consequently the coefficient at $H$ is still $A_H$ at every site.
Distinctness and the multiplicity condition give
$$
 \deg A_H\ge\sum_i(m_i-H)_+\ge M-nH,
 \qquad M\le W+(n-D)H.                                       \tag{3}
$$
The higher block costs $W\ge DpP$. Combining this with (1) gives
$$
 t(M-W)\le t(n-D)aP\le(n-t)pDP\le(n-t)W,
$$
contradicting (2). The proof also covers $m_i=0$ and weights so
large that the initial degree bound alone permits many blocks.

Write the resulting certificate as $A(X,Y^P)$ with $\deg_Y A\le a$.
If $Q$ is constant in $Y$ take $P=1$. For each qualifying $f$, the
polynomial $Q(X,f(X))$ has degree at most $W$ and carries all the local
factors $(X-x_i)^{m_i}$ at its hits. This forces it to vanish. Hence
$f^P$ is a root of the same nonzero polynomial over $K[X]$ of degree
at most $a$ in its last variable. Frobenius is injective on $K[X]$,
proving the claim.

## Production parameters and a sharp example

At $n=2^{30}$ and $D=n/2^j-1$ for $1\le j\le4$, the Lean lemma
`production_gap` checks (1) simultaneously for all $p\ge2^{254}$,
$t<n$ and $a\le2^{219}$. This includes the BLS scalar prime. In the
additive case the weaker sufficient condition $pD\ge(n-1)(n-D)$
already covers every $t<n$.

The underlying weight inequality is sharp. For $a=1$, two active
blocks imply $W/M\ge pD/(pD+n-D)$ whenever $M>0$, by (3).
Choose $D<n$ sites and put $v=\prod(X-x_i)$ over these sites. Take
$$
                 Q=Y^p-v^{p-1}Y.
$$
Use multiplicity $p$ and symbol zero at these $D$ sites. At the rest,
use multiplicity one and choose each symbol to be either zero or
$v(x_i)$. Both terms have local order at least $p$ at the common
zeros. Both choices at each other site make $Q$ vanish.
This realizes $W=pD$ and $M=pD+n-D$. In particular $W<M$ always holds.
Split the other symbols as evenly as possible between the two choices.
The messages zero and $v$ both agree on at least
$\lfloor(n+D)/2\rfloor$ sites. When (1) holds with $a=1$ at that
agreement count, **no** choice of nonnegative multiplicities gives
an additive certificate passing the uniform test for this word.

This distinction concerns the every-$t$-set test. On the same example,
a test restricted to actual supports of just those two messages could
charge the $D$ common sites heavily. The argument leaves such tests,
ordinary polynomials with unrestricted exponent support, and methods
with additional derivative variables open. It does not change a
production first-failure endpoint.

## Verification

Run the following from the repository root.

~~~sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FrobeniusBlocks.lean
~~~

`collapse` proves the one-block statement from the coefficient
conditions. `list_bound` includes the passage from agreement to roots
and their count. The equivalence with the ideal formulation and the
sharpness example above are written arguments. The formal results
do not assume the cited external theorem.
