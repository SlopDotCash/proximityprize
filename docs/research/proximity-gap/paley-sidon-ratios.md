# A packing test on the original Paley matrix

Let $A,B$ be disjoint sets of sizes $m,n$ in an odd prime field. Put $P=(χ(c-a))_{a∈A,c∈B}$ and $D=\|P\|_{\rm op}/√{mn}$. Take a fixed integer $r≥1$ with $2r≤n$, and $m≥2$. For each ordered $a≠b$ in $A$ use $u(c)=(c-b)/(c-a)$ and form the quotients
$$
 v_{I,J}=\prod_{c∈I}u(c)\ \Big/\prod_{d∈J}u(d),
 \qquad |I|=|J|=r,\quad I,J⊂B,\quad I∩J=∅ .
$$
The number of ordered choices is $M=(n)_{2r}/(r!)^2$, where $(n)_j$ denotes a falling factorial. One may project the quotients to **any cyclic quotient of even order $q$ dividing $p-1$**, chosen separately for each anchor pair. For each group element $z$ let $R_{ab}(z)$ count occurrences after projection. Define the excess collision count $C_{ab}=∑_z R_{ab}(z)(R_{ab}(z)-1)$.

Then
$$
 \left(D^4-1/m\right)^{2r}
 \le E_{a≠b}\left(\frac qM\left(1+\frac{C_{ab}}M\right)-1\right)
       + O_r(1/n)                                           \tag{1}
$$
when $D^4≥1/m$. In particular if $q/M=1+O(p^{-σ})$ uniformly and $E C_{ab}≪M p^{-σ}$, then
$$
 D\ll_r m^{-1/4}+(p^{-σ}+1/n)^{1/(8r)}
$$
with dependence on the constants in the hypotheses. This bounds all bounded vertex weights on the original, unshifted rectangle. It applies with $q=p-1$ or, when the arithmetic permits, at smaller cardinalities with a smaller quotient.

## Proof

Because the kernel of the projection is contained in the squares, $χ$ descends to a nontrivial sign character $ψ$. Put $K_{ab}=E_{c∈B}χ(u(c))$. This is the normalized row Gram entry, with $K_{aa}=1$. Sampling $2r$ sites independently gives sign product mean $K_{ab}^{2r}$. Conditioning on distinct sites changes it by $O_r(1/n)$ by a union bound. The conditional product is $ψ(v_{I,J})$, since sign inversion changes nothing. Therefore
$$
 K_{ab}^{4r}≤\left|∑_z ψ(z)R_{ab}(z)/M\right|^2+O_r(1/n)
 ≤q∑_z\left(R_{ab}(z)/M-1/q\right)^2+O_r(1/n).
$$
Here $ψ$ sums to zero. The square sum times $q$ is exactly the parenthesis in (1). On the other hand $D^4≤m^{-2}∑_{a,b} K_{ab}^2$ by the Gram eigenvalue bound. Remove the diagonal and apply Jensen to obtain (1).

At $r=1$ the conditional sign mean is exactly $(nK_{ab}^2-1)/(n-1)$. With no projection, writing $Y=u(B)$ and $E_×$ for multiplicative energy, $C_{ab}=E_×(Y)-2n^2+n$. Indeed the diagonal alone contributes $n^2$ to the energy and all other ratios avoid one. With $ν(z)=R_{ab}(z)/M$ on the field, including zero with mass zero, one also has
$$
 ∑_{t∈𝔽_p}|E_{z∼ν}χ(z-t)|^2=p∑_zν(z)^2-1.
$$
This follows by expanding and using the complete correlation $p-1$ for equal inputs and $-1$ otherwise. Its $t=0$ term is the square of the conditional sign mean.

## Limitations

At $r=1$ and $q=p-1$, near-minimal energy gives a saving only at near-complete packing $n(n-1)≈p-1$. If $M$ is much smaller than $q$, injectivity alone leaves a large $q/M$ term. Higher $r$ asks for uniqueness of longer products on the corresponding scale. Sidon in the original group need not survive a projection, and no such projected packing is asserted for an arbitrary set. The [simultaneous thinning](paley-sidon-thinning.md) only controls the ordinary energy at its stated scales.

The [unrestricted nonzero shift estimate](paley-all-shifts.md) is for $u(c)u(d)-t$. Quotients instead give the numerator $(c-b)(d-a)-t(c-a)(d-b)$. At $t=1$ this equals $(b-a)(c-d)$ up to a global sign, and the associated projectivity is the identity, common to all anchors. Thus the nonzero product-shift theorem cannot be invoked as a nonzero quotient-shift theorem.
