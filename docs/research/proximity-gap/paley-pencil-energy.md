# Two affine energies remove a maximum multiplicity condition

Let $T$ be a set of $t$ affine permutations of the prime field, recorded as points $(u,v)$ for the maps $z\mapsto uz+v$. Put
$$
 J=\sum_u \#\{g\in T:\operatorname{slope}(g)=u\}^2,
 \qquad M=\max_{z,w}\#\{g\in T:g(z)=w\},
 \qquad Q^2=\max(J,M^2).
$$
Here $z,w$ are finite, and $\sqrt t\le Q\le t$. Take $1\le t,n\le\sqrt p$, $|X|=x$, $|B|=n$, $A=\bigcup_{g\in T} gX$, and $x^{2r}\ge p$ for a fixed positive integer $r$. Write $P(a,b)=\chi(a-b)$ and allow powers of $\log(2p)$ and constants depending only on $r$ in $\lesssim$. Then
$$
 \boxed{\displaystyle
 \left(\frac{\|P_{A,B}\|_{2\to2}}{\sqrt{txn}}\right)^{8r}
 \lesssim n^{-2}+\frac p{n^3}+\frac{p Q^{2/3}}{t n^{5/3}}.}                 \tag{1}
$$
In particular if $|A|\gg tx$, $x\ge p^\beta$ and $t^3 n^5/Q^2\ge p^{3+\epsilon}$ for fixed positive $\beta,\epsilon$, there is a relative power saving against every such partner. Indeed $t^3/Q^2\le t^2\le p$ implies $n\ge p^{(2+\epsilon)/5}$. The case $Q\ll\sqrt t$ includes the balanced sizes $t=n\ge p^{3/7+\epsilon}$. These hypotheses allow some relative maps to occur with multiplicity comparable to $t$.

The [ordered-pair argument](paley-pair-mixing.md) supplies the complete moment. The incidence inputs are written results. The numerical step is isolated in [PaleyPencilEnergy.lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPencilEnergy.lean).

## Multiplicities on pencils

Write $\mu(h)=\#\{(g,g')\in T^2:g'g^{-1}=h\}$ and $E(T)=\sum_h\mu(h)^2$. Three bounds suffice:
$$
 E(T)\ll t^2 Q,\qquad
 \sum_{\operatorname{slope}(h)=c}\mu(h)\le J,\qquad
 \sum_{h(z)=w}\mu(h)\le tM.                                      \tag{2}
$$
For the second, the slopes in the pair differ by the factor $c$, so Cauchy on the slope counts applies. For the third, given $g$, at most $M$ choices of $g'$ take $g^{-1}(z)$ to $w$.

For the first use [Petridis, Roche-Newton, Rudnev and Warren, Lemmas 3.1–3.2](https://arxiv.org/pdf/1911.03401#page=6). Left and right quotient energies agree by rearranging $g^{-1}h=u^{-1}v$ into $ug^{-1}=vh^{-1}$. In the lemma let $N_c$ count ordered map pairs with product of slopes $c$. Then $\max N_c\le J$ by Cauchy, $\sum N_c=t^2$ and every parameter line contains at most $Q$ points. The characteristic hypothesis holds since $t^2\le p$. Thus $E(T)\ll\sum_c (N_c^{3/2}+QN_c)\ll t^2Q$.

## The second energy

Write $b(h)=|B\cap hB|$. The quantity to estimate from the [map collision calculation](paley-map-collisions.md) is
$$
 \Gamma=\sum_h\mu(h)b(h)(b(h)-1),
 \qquad
 \Delta^{8r}\ll_r n^{-2}+p\Gamma/(t^2n^4)
$$
with $\Delta$ the normalized norm in (1). The contribution with $b(h)<2\sqrt n$ is at most $4t^2n$. Group the rest dyadically into classes $H$ of size $k>0$ on which $L\le\mu(h)<2L$, $an\le b(h)<2an$ with $an\ge2\sqrt n$. We have
$$
 kL\le t^2,\qquad kL^2\ll t^2Q,
 \qquad L^2 E(H)^2\ll k^4(Q^2kL+t^2Q^2).                              \tag{3}
$$
Indeed (2) gives the first two bounds and ensures that at most $Q^2/L$ members of $H$ are parallel, and at most $tQ/L$ on any parameter line since $Q\le t$. Apply [the same paper, Theorem 2.1](https://arxiv.org/pdf/1911.03401#page=3) to $H$. Its parallel count times $k$ is at most $k^2\le t^4\le p^2$. Squaring its conclusion gives the third bound.

For completeness let $\nu(f)$ count $h,h'\in H$ with $h^{-1}h'=f$. Cauchy on overlaps inside $B$ gives
$$
 \sum_f\nu(f)b(f)=\sum_{h,h'}|hB\cap h'B|
 \ge k^2a^2n.
$$
Removing $b(f)\le1$ costs at most $k^2\le k^2a^2n/4$. On the remaining maps use
$\sum b(f)^3\lesssim n^4$ by [the affine point-line bound](paley-affine-mixing.md#finite-concentration-estimate).
Hölder on $\nu^{1/3}(\nu^2)^{1/3}(b^3)^{1/3}$ yields
$$
 k^6 a^6 n^3\lesssim k^2 E(H)n^4,\qquad k^4 a^6\lesssim n E(H).       \tag{4}
$$
Square (4), multiply by $L^2$ and apply (3), then cancel $k^4$. This gives
$$
 k^4 L^2 a^{12}\lesssim n^2 t^2 Q^2.
$$
Multiplication by $(kL^2)^2\ll t^4Q^2$ now gives $(kLa^2)^6\lesssim n^2t^6Q^4$. Each class contributes at most $8n^2 kLa^2$ and there are $O(\log^2(2p))$ classes. Hence $\Gamma\lesssim t^2 n+t n^{7/3}Q^{2/3}$, proving (1).

## A family with unavoidable high relative multiplicities

Take $d=\lfloor p^{11/50}\rfloor$, a generator $s$ of the multiplicative group, $U=\{s^i:0\le i<d\}$ and $V=\{s^{dj}:0\le j<d\}$. Use $t=d^2$ maps
$$
                     g_{u,v}(z)=uvz+uv^2,\qquad u\in U,\ v\in V.
$$
All slopes differ, and for each $u$ at most two $v$ can take $z$ to any specified $w$. Hence $Q\le2\sqrt t$. For $n=t$ and $x=\lfloor p^{1/100}\rfloor$, (1) gives a relative power saving when the images are disjoint. Such $X$ exist by greedy selection. A new input avoids at most $t^2$ internal image equalities since slopes differ, and at most $xt^2$ previous image equalities. Both counts together are $o(p)$.

Yet the map $z\mapsto sz$ occurs at least $(d-1)d$ times. Even on a subfamily of size $l\ge 2d$, some nonidentity relative map has multiplicity $\gg l^2/t$. Indeed there are at least $l^2/d-l\ge l^2/(2d)$ off-diagonal pairs at the same $v$, by Cauchy, and their relative maps are dilations by at most $2d-2$ distinct ratios. Thus for these subfamilies the term $p D^{2/3}/(ln)^{4/3}$ in the [maximum multiplicity bound](paley-map-collisions.md) is $\gg p/(t^{2/3}n^{4/3})$, which grows. Subfamilies of size $O(d)$ also fail that test even at $D=1$.

## Scope and robustness

Deleting $s$ maps and adding $e$ arbitrary sites to the resulting union costs at most $\sqrt{(sx+e)/(tx)}$ in normalized norm if all deleted images are put back. This follows by Frobenius on the additional rows and holds for adversarial changes. The remaining maps can therefore obey (1) after pruning a power-small fraction of exceptional maps. Restricting to any subset of the union only decreases the unnormalized norm.

The example separates the two incidence criteria for the given representation. It does not rule out a different representation or a different proof. In particular the bound still uses $x^{2r}\ge p$. At $x=1$ any prescribed set $A$ of size $t$ is $T\{0\}$ with distinct slopes and at most two concurrent maps. Choose the slope of each prescribed intercept greedily. At the fresh intercept avoid all old slopes, zero, and all slopes giving a point on any parameter line through two old points. Since intercepts differ, no such line coincides with the horizontal line at the new intercept. At most $1+(t-1)+\binom{t-1}2<p$ slopes are excluded for $t\le\sqrt p$. Therefore the averaged pencil bound alone with no template-size condition would entail the unrestricted Paley claim in the indicated exponent range. The complete Gram moment in this proof is of order $p^2$ for a singleton, even in this favorable pencil geometry.
