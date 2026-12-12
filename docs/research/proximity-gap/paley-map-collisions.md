# Deterministic families of projective images and the small-template obstruction

We continue the [ordered-pair calculation](paley-pair-mixing.md) at the specified prime. This gives two incidence criteria computable on the family of maps alone. They allow an arbitrary partner and do not require an expansion theorem for the action. We also explain why using the original row set as its own template, or combining certificates on many subpolynomial templates, cannot prove the conjecture this way.

## Incidence instead of a spectral hypothesis

Let $g_1,\dots,g_t$ be distinct projectivities and set
$$
 A=\bigcup_i g_i X,\qquad x=|X|,\quad n=|B|,\qquad
 D=\max\left(1,\max_{h\ne1}\#\{(i,j):g_jg_i^{-1}=h\}\right).
$$
Take $x^{2k}\ge p$, $n\le\sqrt p$, and write $\Delta=\|P_{A,B}\|_{\rm op}/\sqrt{txn}$. For a family of affine maps, with $B$ finite, we have
$$
 \Delta^{8k}\ll_k \frac1{n^2}+\frac p{tn^2}+\frac p{n^4}
                      +\frac{pD^{2/3}}{(tn)^{4/3}}.                  \tag{1}
$$
For general projectivities we have
$$
 \Delta^{8k}\ll_k \frac1{n^2}+\frac p{tn^2}+\frac p{n^4}
                      +\frac{pD^{2/5}}{(tn^2)^{4/5}}.                \tag{2}
$$
In either estimate polynomial $x$ means a fixed $k$ suffices. One may omit a point at infinity from the affine partner at relative cost $O(n^{-1/2})$. For $n>p^{1/2+\epsilon}$ the complete Gram moment on the other side already suffices.

For the proof, write $r_B(h)=|B\cap hB|$. As in the [pair argument](paley-pair-mixing.md#proof-of-the-operator-estimate),
$$
 \Delta^{8k}\ll_k n^{-2}
     +\frac p{t^2n^4}\sum_{i,j} r_B(g_jg_i^{-1})(r_B(g_jg_i^{-1})-1).
$$
The diagonal costs at most $tn^2$. At occupancy $u\ge C$ the number of possible maps is $O(n^4/u^3)$ in the affine case by the [point-line estimate](paley-affine-amplification.md#tools-and-conventions), and $O(n^6/u^5)$ in the projective case by the [rich-projectivity bound](paley-rich-projectivities.md). For the latter, discarding pairs with an infinite input or output costs at most two per map, and one can enlarge the finite grid to size $n^2$. Use a sufficiently large absolute $C$. For $a=3$ or $5$, respectively, split the off-diagonal count at
$$
                 U=\max\{C,(Dn^{a+1}/t^2)^{1/a}\}.
$$
Below it use $t^2U^2$. Above it sum $O(Dn^{a+1}u^{2-a})$ over dyadic $u\ge U$, also $O(t^2U^2)$. This proves both estimates including the case $U>n$.

## A family with nonlinear dependence on its labels

For any set $T$ of $t$ nonzero elements put $g_i(z)=iz+i^2$ for $i\in T$. Then $D\le2$ since the relative map has slope $c=j/i$ and intercept $c(c-1)i^2$, where $c\ne1$ off the diagonal. There is no hypothesis on the additive or multiplicative energies of $T$ or $X$. If $|A|\gg tx$, $x\ge p^\beta$, $t\le\sqrt p$ and $tn\ge p^{3/4+\epsilon}$ then (1) gives a relative power saving against every such $B$. Here $n\ge p^{1/4+\epsilon}$ and $tn^2\ge p^{1+2\epsilon}$.

For example take $t=\lfloor p^{19/50}\rfloor$, arbitrary distinct integers $i$ between $t$ and $3t$ as the $t$ parameters, and $X$ any $\lfloor p^{1/100}\rfloor$ distinct positive integers below $\sqrt t$. All images are distinct for large $p$. Indeed there is no wraparound, and $4(iz+i^2)=(2i+z)^2-z^2$. Distinct values of $2i+z$ have square gap greater than $4t$, while $z^2<t$. Equality then forces the two positive $z$ equal and the two indices equal. This gives cancellation against **every** partner of size $\lfloor p^{19/50}\rfloor$ or larger, using a partition into sizes between that threshold and twice that threshold for larger partners.

More generally the affine calculation applies to points $(a,b)$ specifying maps $z\mapsto az+b$ on any fixed-degree irreducible nonlinear affine plane curve, provided no nonidentity homothety-plus-vertical-translation $(a,b)\mapsto(ca,cb+d)$ preserves the curve. Indeed any specified nonidentity relative map gives two such points related by that transformation. Bézout bounds their number by the squared degree. This condition can be weakened to a bounded stabilizer, adding $O(tn^2)$ for those finitely many relative maps.

## Two limits on eliminating the template

The [spectral estimate](paley-pair-mixing.md) uses the norm $\lambda$ of the map average off constants on ordered distinct pairs. It dominates the corresponding norm on individual points by embedding a function into the first coordinate. For any $A\subsetneq\mathbb P^1$ of size $m>0$, apply that norm bound to the centered indicator to obtain
$$
      \frac1{tm}\sum_i |A\cap g_i A|
                   \le \frac m{p+1}+
                          \lambda\left(1-\frac m{p+1}\right).        \tag{3}
$$
Thus reusing the original set as the template and demanding $p^{-o(1)}$ occupancy on average already prevents the power-small $\lambda$ needed in (1) of the pair argument for $m,n\le\sqrt p$. This is an unconditional incompatibility of these **sufficient hypotheses**, with no conclusion about the actual bias.

For another attempted extension, partition $A$ into nonempty arbitrary blocks $A_i$ of size at most $H$. Suppose one bounds the operator by adding the squared norms of the blocks $A_i\times B$. Even at the exact block norms this certificate, after normalization by $\sqrt{|A|n}$, is at least
$$
        \sqrt{\frac{1-1/n}{H}},
$$
since any row has squared norm at least $n-1$. This applies to any number of scales with $H=p^{o(1)}$. With nonuniform sizes the stronger lower bound uses the row-weighted average of $1/|A_i|$ in place of $1/H$. A power saving requires some joint treatment of different small blocks or a polynomial scale. For unrestricted sets, polynomial-size common templates may also be absent after the [bias-preserving restriction](paley-weighted-replication.md). Neither proof excludes cancellation across blocks.

## What survives with subpolynomial templates

Write $W$ for the ordered distinct pair weights of the pair-mixing proof. Suppose that for a fixed $0<\epsilon<1/2$
$$
      n\ge p^\epsilon,\qquad \sqrt p\,\|W\|_2/n^2\le p^{-\epsilon}.     \tag{3a}
$$
All the preceding collision hypotheses with fixed power margins give (3a) for some sufficiently small $\epsilon$, independently of the template. Two uniform conclusions about $\Delta$ are available.

**Decay.** If $x/\log p\to\infty$, even arbitrarily slowly, then
$$
                       \Delta\ll (x/\log p)^{-\epsilon/16}.           \tag{4}
$$
Indeed let $k$ be a positive integer with $4k<p$ and expand the complete $4k$-th moment of the normalized Gram $K$ from the pair proof. All-even tuples have probability at most $(4k)^{2k}x^{-2k}$, by pairing the positions. Each remaining tuple gives the square of a complete split character sum bounded by $O(k^2p)$ with absolute constant by the same univariate Weil estimate, correcting for at most $4k$ roots. Hence
$$
    \sum_{z,w}|K(z,w)|^{4k}
         \ll k^2p+p^2(4k/x)^{2k}.
$$
Put $R=x/\log p$, $k=\lceil\log p/\log R\rceil$. For large $R,p$ we have $4k/x\le R^{-1/2}$ and $k\le 2\log p/\log R$ since $x\le p+1$. The complete moment is $O(k^2p)$. The same Jensen and Cauchy inequalities then give $\Delta^{4k}\ll k p^{-\epsilon}\le O(p^{-\epsilon/2})$, proving (4).

**Fixed gap at logarithmic size.** For fixed $C>0$ and $0<\sigma<\epsilon$ let $(1-2\epsilon+\sigma)\log_2 p\le x\le C\log p$. Then there is a fixed $0<\tau<1$ depending only on $C,\epsilon,\sigma$ with $\Delta^4\le\tau^2+o(1)$. In particular this gives a fixed relative operator gap below one for disjoint images.

For the proof average $\cosh(sxK(z,w))$ over all projective points $z,w$ independently. Every individual sign $a\in\{-1,0,1\}$ satisfies $e^{\pm sa}\le\cosh s\pm a\sinh s$. Multiply these inequalities over the $x$ sites and average the two choices of sign before taking expectations. The odd subsets cancel exactly. Each nonempty even product has mean equal to the square of a normalized complete character sum for distinct sites, hence at most $O(x^2/p)$ by Weil. Evenness cancels arbitrary projective lift factors. Thus for $s\ge0$ the expectation is at most
$$
                    (\cosh s)^x+O(x^2 e^{sx}/p).
$$
Fix $s$ large enough that $(1-2\epsilon+\sigma)(s-\log\cosh s)>(1-2\epsilon+\sigma/2)\log 2$, possible by the limit $s-\log\cosh s\to\log 2$. Next fix $\tau<1$ sufficiently close to one that
$$
  (1-2\epsilon+\sigma)(s\tau-\log\cosh s)\ge(1-2\epsilon+\sigma/2)\log2,
                      \qquad Cs(1-\tau)\le\epsilon .
$$
Markov bounds the proportion with $|K|>\tau$ by $O(p^{-1+2\epsilon-\sigma/2})$. The contribution of those pairs to $n^{-2}\sum_{z\ne w} W(z,w)|K(z,w)|^2$ is $O(p^{-\sigma/4})$ by (3a) and Cauchy. The rest cost at most $\tau^2$ because the mass of $W$ is $n(n-1)$. Restoring the $1/n$ diagonal gives the claim.

**Sharpness if only the pair norm is used.** For $1\le x\le (1-2\epsilon-\sigma)\log_2 p$ with a positive right-hand coefficient take any $X$ of this size and $n=\lceil p^\epsilon\rceil$. Partition $\Omega\setminus X$ into at most $2^x$ cells by the sign vector $(P(a,z))_{a\in X}$. Discard cells smaller than $n$. They contain at most $n2^x=o(p)$ points, so the number $Q$ of ordered distinct pairs lying in a common retained cell is $\gg p^2/2^x$ by Cauchy. Pick a cell with probability proportional to its number of ordered distinct pairs and a uniform $n$-subset $Y$ there. Every matrix $P_{X,Y}$ has normalized norm one, since all columns coincide. Yet the mean pair indicator $W$ takes the constant value $n(n-1)/Q$ on these pairs and zero elsewhere, giving
$$
              \sqrt p\,\|W\|_2/n^2\le\sqrt{p/Q}
                        \ll p^{-\epsilon-\sigma/2}.
$$
Thus even a mixture of actual column sets meets (3a) with room to spare and still gives full norm in every block. Those column sets need not be projective images of one prescribed partner. This shows precisely why a template-free argument must exploit additional information beyond the norm of the averaged pair indicator.
