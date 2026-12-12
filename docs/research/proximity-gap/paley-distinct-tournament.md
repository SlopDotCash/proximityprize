# Recovering every Paley sign from cubic residues at odd primes

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDistinctTournament.lean)
proves exact reconstruction for every odd prime, including three. Write
$s_{ij}=\chi(i-j)$ and let
$$
 R(i,j,k)=\left(p-3+\sum_{x\in\mathbb F_p}s_{xi}s_{xj}s_{xk}\right)\bmod8.
$$
The decoder uses the field labels and this residue on distinct triples.
For any sets $A,B$ the sum of its entries on $A\times B$ is exactly the
original signed discrepancy sum. Both prime classes use auxiliary labels
outside the rectangle. The [local graph test](paley-distinct-cubic.md)
for $p\equiv1\pmod4$ needs only the labels in the rectangle and incurs
an additive error of at most one per row.

## Tournament primes

For $p\equiv3\pmod4$, write $i\to j$ when $s_{ij}=1$. Expanding
$\prod_{t\in\{i,j,k\}}(1+s_{xt})$ and summing gives the expression
inside the residue by first and second moment orthogonality. Only the
three poles can contribute modulo eight. Each vertex beating the other
two contributes four. Thus $R=0$ detects a directed cycle.

Fix $i$. Form a graph joining $j$ to $x$ when $i,j,x$ are distinct and
$R(i,j,x)=0$. Every edge crosses the two sign classes of $s_{ij}$.
For $i\ne j$, the weight
$$
 W_j(x)=(1+s_{ij}s_{xi})(1-s_{ij}s_{xj})
$$
is four on the neighbors of $j$ and zero elsewhere, including the poles.
Orthogonality gives $\sum_x W_j(x)=p+1$.

If $s_{ij}=s_{ik}$ but $j,k$ have no common neighbor, then
$W_j(x)+W_k(x)\le 2+2s_{ij}s_{xi}$ pointwise. Summing yields
$2(p+1)\le2p$, a contradiction. Opposite signs preclude a common neighbor.
Consequently $s_{ij}=1$ precisely when $j$ and $i-1$ have a common neighbor,
since $s_{i,i-1}=1$. This fixes the orientation using the field labels.
The proof includes $j=i-1$.

## Symmetric primes

For $p\equiv1\pmod4$ and $i\ne j$, let $v(k)$ be zero at $i,j$,
one at other labels with $R=4$, and minus one otherwise. At a third
label this is the majority sign of the triangle. Its polynomial formula is
$$
 2v(k)=s_{ij}+s_{ki}+s_{kj}-s_{ij}s_{ki}s_{kj}.
$$
At each excluded label subtract $2s_{ij}$ from the right side. Summing
over all labels now gives $2\sum_k v(k)=(p-3)s_{ij}$. The multiplier is
positive, so the vote determines the sign. The diagonal is always zero.

## Remaining bound

These are identities. They do not imply a power saving for sparse cuts.
In particular, regularity in the tournament link uses the whole field.
It does not estimate the frequency of common neighbors for a prescribed
collection of pairs tested against the anchor $i-1$.
