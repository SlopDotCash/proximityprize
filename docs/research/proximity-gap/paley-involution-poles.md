# Signed Paley sums after inversion, uniformly in the shift

Let $X,Y\subseteq\mathbb F_p$ be prescribed with $m=|X|$, $n=|Y|$, and $m,n\ge p^\beta$ for fixed $0<\beta\le1/2$. The field is prime and odd. Put $g_r(x)=1/(x-r)$. In any sum omit inputs equal to the pole $r$. There are $\alpha,\kappa>0$ depending only on $\beta$ with the following property.

**For all but $O_\beta(p^{1-\kappa})$ poles**, each kernel below has
$$
 \sup_{|f|,|h|\le1}\frac1{mn}
 \left|\sum_{x\in X,\ y\in Y} f(x)h(y)\chi(K(x,y))\right|\le p^{-\alpha}.
$$
The weights are real and may be chosen after all parameters. The estimate holds simultaneously for

* $K(x,y)=g_r(x)+g_r(y)-s$, **every** $s\in\mathbb F_p$,
* $K(x,y)=(g_r(x)-c)(g_r(y)-c)-s$, every $s\ne0$ and every $c$ in a prescribed set of at most $p^\kappa$ centers.

The analogous difference statement with $s=0$ would imply the unrestricted problem. Indeed $g_r(x)-g_r(y)=(y-x)/((x-r)(y-r))$, so the inversion can be undone by vertex signs, up to the omitted inputs. For the product family at $s=0$ the matrix factors and the signed maximum is at least $(1-2/m)(1-2/n)$.

The [single-domain moment bound](paley-cross-ratio-moments.md) permits an arbitrary partner after a typical inversion with unweighted source. Here the first set and second set are fixed but both sets of weights vary. The proof uses a saving for **four images of a projective involution**. Two images by themselves do not give the saving.

The subsequent [surface argument](paley-projective-surfaces.md) gives a stronger count for involutions and handles nonzero shifts of ordinary differences. It uses a separate incidence theorem and a walk on the image labels.

## Four images

Fix four distinct projective inputs and four target sets of at most $M$ points each. Suppose $M^3\ll p^2$. At most $O(M^{15/8})$ nonidentity projective involutions put each input in its target set.

Conjugate so the inputs are $\infty,0,c,d$, where $c,d$ are distinct and nonzero. The target sets are transported too. If any input maps to infinity, its image determines the preimage of infinity and hence the image of infinity. Apart from a swapped pair, a further image determines the involution. More explicitly, an involution fixing infinity is $t\mapsto b-t$, and one with $T(\infty)=w$ finite is $t\mapsto w+k/(t-w)$ for $k\ne0$. These cases with a prescribed image of infinity cost $O(M)$.

Otherwise set $a=T(\infty)$ and $b=T(0)$. Here $a\notin\{0,c,d\}$ and
$$
 T(t)=\frac{a(t-b)}{t-a}.
$$
Let $G$ be the admissible pairs $(a,b)$. Put $u(a)=a/(c-a)$ and $v(a)=a/(d-a)$. Both functions are injective and nonzero. Cauchy–Schwarz over $b$ gives at least $|G|^2/M$ triples $(a,a',b)$ with both pairs admissible. Such a triple gives an incidence in the product of the last two targets at
$$
 (U,V)=(u(a)(c-b),v(a')(d-b)),\qquad
 V=\frac{v(a')}{u(a)}U+(d-c)v(a').
$$
The line determines $a'$ by its intercept, then $a$ by its slope. Its point determines $b$. There are at most $M^2$ lines. The [Stevens–de Zeeuw Cartesian incidence theorem, Theorem 4](https://arxiv.org/pdf/1609.06284#page=3) bounds this count by $O(M^{11/4})$. One can enlarge the targets to size $M$ and the line set to $M^2$ lines, so the theorem's size hypotheses follow from $M^3\ll p^2$. Thus $|G|\ll M^{15/8}$.

For any set $U$ of size at most $M$, counting ordered quadruples of distinct successful inputs in $Y$ proves
$$
 \#\{T:|T(Y)\cap U|\ge\lambda n\}\ll\lambda^{-4}M^{15/8}
                \qquad (\lambda n\ge8).                               \tag{1}
$$
Throughout, $T$ ranges over nonidentity projective involutions.

## How many involutions can have high discrepancy?

On $X$ with uniform probability measure take $e_u(x)=\chi(\det[\widetilde x,\widetilde u])$ for projective $u$, with arbitrary fixed nonzero lifts. Their real $L^2$ norms are at most one. Denote their Gram matrix by $K_{uw}$. With $k=\lceil1/\beta\rceil$,
$$
                  \sum_{u,w}|K_{uw}|^{2k}\ll_k p.                     \tag{2}
$$
Indeed expand the power and sum over the two labels. For $2k$ independent sites in $X$ this is the expected square of the complete sum of the products over one label. All-even tuples cost $O_k(p^2m^{-k})$. All others cost $O_k(p)$ by the [split character estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) with one extra term at infinity.

For a vector $v$ of norm at most one put $S_\tau(v)=\{u:|\langle v,e_u\rangle|\ge\tau\}$. Orient these vectors toward $v$. By Cauchy–Schwarz the absolute Gram entries on this set of size $M$ sum to at least $\tau^2 M^2$. Therefore at least $\tau^2 M^2/2$ ordered pairs in it have $|K_{uw}|\ge\tau^2/2$. In particular (2) gives
$$
                       M\ll_k p^{1/2}\tau^{-2k-1}.                    \tag{3}
$$

Suppose the kernel $e_{T(y)}(x)$ has signed maximum at least $\delta$ after normalization by $mn$. Choose witnessing weights $h_T$ on $Y$ and form
$$
                     v_T=\frac1n\sum_{y\in Y}h_T(y)e_{T(y)}.
$$
Then $\delta\le\|v_T\|\le1$ and the average of $|\langle v_T,e_{T(y)}\rangle|$ over $Y$ is at least $\delta^2$. Set $\tau_0=\delta^2/2$, $\tau_{i+1}=\tau_i^2/4$. Injectivity gives $|S_{\tau_0}(v_T)|\ge\tau_0 n$. For some $i<J$,
$$
                  |S_{\tau_{i+1}}(v_T)|\le p^{2/J}|S_{\tau_i}(v_T)|,
$$
since otherwise the final size exceeds $p+1$. Group the involutions by such $i$ and a dyadic range $M\le |S_{\tau_i}(v_T)|<2M$. Write $\tau=\tau_i$, $\sigma=\tau_{i+1}$.

Fix one label $u$. Among centers $v_T$ in this group with $u\in S_\tau(v_T)$, choose a maximal subfamily with pairwise absolute inner products less than $\tau^2/2$. Its size is at most $2/\tau^2$. Orienting its $q$ members toward $e_u$ gives $q^2\tau^2\le q+q(q-1)\tau^2/2$. Every center has absolute inner product at least $2\sigma$ with some chosen $v_R$. By the expansion of $v_T$, at least $\sigma n$ points of $T(Y)$ lie in $S_\sigma(v_R)$, of size at most $2p^{2/J}M$. Hence by (1) the number of such $T$ at $u$ is
$$
              O\left(\tau^{-2}\sigma^{-4}(p^{2/J}M)^{15/8}\right).
$$

Each $T$ supplies at least $\tau^2 M^2/2$ high Gram pairs by the proof of (3). There are $O_k(p\tau^{-4k})$ possible pairs by (2). For each, use the preceding bound at its first endpoint. Dividing, the number of involutions in the group is
$$
                \ll_k p^{1+15/(4J)}\tau^{-4k-4}\sigma^{-4}M^{-1/8}.    \tag{4}
$$

For explicit choices take $J=\lceil128/\beta\rceil$, $b=\beta/(1024(k+2))$, $\alpha=b/2^{J+2}$, $\delta=p^{-\alpha}$. The recurrence gives $\tau_i\ge p^{-b}$ through $J$ for sufficiently large $p$. Thus $\sigma n\ge8$. By (3), $2p^{2/J}M\ll_k p^{1/2+2/J+(2k+1)b}$, whose cube is $O_k(p^2)$. Since $M\ge p^{\beta-b}/2$, the exponent in (4) is at most
$$
 1+15/(4J)+(4k+8)b-(\beta-b)/8<1-\beta/16.
$$
Summing $O_\beta(\log p)$ groups leaves $O_\beta(p^{1-\beta/32})$ bad involutions.

## Why the shift costs no factor of $p$

Write $F_{a,b,d}(x,y)=axy+b(x+y)+d$. When $ad-b^2\ne0$, the projective map
$$
             T(y)=[-by-d:ay+b]
$$
is a nonidentity involution. Its matrix squares to $(b^2-ad)I$ and cannot be scalar in odd characteristic. The bracket defining $e_{T(y)}(x)$ is $F_{a,b,d}(x,y)$ for these lifts. A change of lifts only changes vertex signs. The projective coefficient triple is uniquely determined by $T$.

Pull $F_{A,B,C}$ back by $g_r$ in both variables. Clearing $(x-r)(y-r)$ gives the triple
$$
          (a,b,d)=(C,\ B-Cr,\ A-2Br+Cr^2)
$$
of the same determinant. The denominator factors give only vertex signs, and omitted inputs can be assigned zero weights. In the transformed chart each of the families in the theorem satisfies one fixed linear relation
$$
                             u B+v A=0.
$$
For the sum family take $(u,v)=(0,1)$, since $(A,B,C)=(0,1,-s)$. For products at $c$ take $(u,v)=(1,c)$, since $(A,B,C)=(1,-c,c^2-s)$. The respective determinants are $-1$ and $-s$.

For each fixed bad $T$, each pole that could give this $T$ satisfies
$$
                 u(ar+b)+v(ar^2+2br+d)=0.                            \tag{5}
$$
This is independent of the choice of representative. If $v=0$ the polynomial can vanish identically only if $a=b=0$. If $v\ne0$, compare its quadratic and linear coefficients to get the same contradiction to nondegeneracy. Thus at most two poles arise, regardless of the number of shifts. The number of excluded poles is $O_\beta((1+p^\kappa)p^{1-\beta/32})$. Taking $\kappa=\beta/64$ proves the claim.

There is also a version for a center given by a **fixed original point** $z$, namely $c=g_r(z)$ for $r\ne z$. Multiplying (5) by $z-r$ gives $F_{a,b,d}(r,z)=0$. Equivalently $T(z)=r$, leaving at most one pole per bad involution. A prescribed collection of at most $p^\kappa$ original points is allowed by the same union bound.

Lean verifies [the determinant, involution, coefficient recovery and two-pole bound](../../../ArkLib/Research/ProximityGap/Frontier/PaleyInvolutionPoles.lean). The incidence, averaging and covering arguments are written proofs. The [finite checks](../../../scripts/probes/probe_paley_involution_poles.py) enumerate every projective involution, pole, center and shift for primes $3,5,7,11,17,23$. They verify the pullback including the omitted entries, the pole multiplicities and the exact signed maximum at shift zero. At $p\le7$ they also enumerate signs to compare both maxima for each nondegenerate pullback.

## The missing case

The result confines the obstruction in the [root-product approach](paley-root-products.md) to the zero shift after a suitable change of coordinates. A persistent large signed difference matrix is consistent with small signed sums for every translated sum matrix in that chart. Controlling the zero shift needs a restriction on how the signs can be chosen, or an argument that uses the original labels. The determinant calculation shows exactly where the count of involutions stops applying.
