# Pairing exceptional sixth-moment poles

[Lean checks the finite packing step](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPolePacking.lean)
with the image and collision bounds as inputs. See the
[common chart argument](paley-projective-poles.md) for their application.

Consider the common chart in which one rich pole is at infinity. Let $|A|=|B|=N≤√p$, and let $T$ consist of $1≤M≤N$ further finite poles. Suppose for each $t∈T$ there are $W_t⊂A×B$ of size at least $ρN^2$, and nonzero sets $X_t,Y_t,Z$ each of size between $N^2/K$ and $KN^2$, with quotient sets of size at most $K N^2$, such that
$$
             a-t∈X_t,\qquad b-t∈Y_t,\qquad a-b∈Z
                         \quad ((a,b)∈W_t).
$$
In addition assume that products of any bounded number (up to eight) of these sets and their inverses have size at most $K N^2$ after adjusting $K$ by a fixed power. This is automatic in the application where they are translates of bounded products of one common approximate multiplicative set. Then
$$
                 M\ll (K/ρ)^{O(1)}(1+(N^{1/3}+N^3/p)\log(2N)).
$$
If there are initially more than $N$ poles take any $N$ of them. Thus the claim gives a saving throughout $p≥N^{2+ε}$ for subpower losses.

Indeed for distinct $t,s$ every common edge gives
$$
 R=\frac{(a-t)(b-s)}{(a-s)(b-t)}∈X_tY_s/(X_sY_t),\qquad
 1-R=\frac{(t-s)(b-a)}{(a-s)(b-t)}∈(s-t)Z/(X_sY_t).
$$
Here the numerator for $1-R$ is $(a-s)(b-t)-(a-t)(b-s)=(s-t)(a-b)$.
Both containing sets and their quotient sets have size $K^{O(1)}N^2$ up to polynomial factors in $K$. The [shifted intersection estimate](paley-sixth-inverse.md#how-many-translates-can-meet-the-obstruction) bounds the number of possible $R$ by
$$
                    L=O(K^{O(1)}(N^{4/3}+N^4/p)).
$$
Let $E_A(t,s)$ denote multiplicative energy of $\{(a-t)/(a-s):a∈A\setminus\{s,t\}\}$, and similarly $E_B$. The squared sum of ratio multiplicities for $R$ over all eligible pairs is at most $\sqrt{E_A E_B}$ by Cauchy applied to equal quotients. Thus $|W_t∩W_s|^2≤L\sqrt{E_A E_B}$.

For either input $U=A,B$ one has
$$
             ∑_{t≠s∈T}E_U(t,s)\ll MN^3\log(2N).              \tag{1}
$$
Use the [pair-plane proof](paley-paired-products.md) with distinct unordered pole pairs from $T$ and all unordered pairs including repeats from $U$. Let the line occupancies be $i,j$. Only lines with eligible partner pairs are used, so no counted endpoint pair coincides with its pole pair. The two degree-one forms vanish simultaneously at the pole pair and neither vanishes at an eligible partner pair. Equal product values are collinear with the pole pair, so the total is bounded by a constant times $∑ i j^2$ over the used lines. This still works when the two site sets overlap.

First restrict to $i≥2,j≥2$. The two separate cubic sums are $O(M^4\log(2M))$ and $O(N^4\log(2N))$ by [Lewko's point-line bound](https://arxiv.org/pdf/2609.27023#page=2) on the two grids separately, since every line has at most the corresponding site count. Hölder gives $O(M^{4/3}N^{8/3}\log(2N))$. For $j≤N/M$ use $∑ij≪M^2 N^2$ on the used lines, because two distinct plane points determine the line and for any used line at most half of the cross pairs can coincide. This costs $O(MN^3)$. For $i=1,j>N/M$ sum $O(N^4/u³)$ rich lines over dyadic lower thresholds $u$ starting at $N/M$, giving $O(MN^3)$ as well. This proves (1).

Summing over the pole pairs, Cauchy gives
$$
  ρ^2 M^2 N^2-MN^2
       ≤∑_{t≠s}|W_t∩W_s|
       ≪ M\sqrt{LMN^3\log(2N)}.
$$
Thus either $M≤2/ρ^2$ or $M≪ρ^{-4}L\log(2N)/N$.

If $p≥N^{2+ε}$ for fixed $ε>0$ and $K/ρ=N^{o(1)}$, this first estimate ensures $M≤N^{1-δ}$ for some fixed $δ>0$. Return to the Hölder term in (1): $(M/N)^{1/3}\log(2N)≤1$ eventually. All other terms had no logarithm. Thus in this regime the final logarithm can be omitted.
