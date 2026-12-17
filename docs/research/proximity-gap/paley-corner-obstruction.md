# A rational obstruction to iterating the corner estimate

The triangle exclusion, absence of reciprocal edges and the clean-corner
condition alone permit a fixed directed density of $1/8$. This is possible
even with exact cross-ratio identities and an exact multiplicative
character projector. The example is over the rationals. Its characters
are not characters of the multiplicative group of a prime field.

Choose an even $N$ and partition $2N$ indices $1,\ldots,2N$ into a row
set $A$ and a column set $C$ of size $N$ each. Assign two colors, with
half of each set of each color. Fix any integer $M>8N^2$.
For each same-color unordered pair $ij$ take a distinct prime
$\ell_{ij}>2N$. There are distinct positive integers $x_i$ such that
$$
 v_{\ell_{ij}}(x_k-x_l)=\mathbf1_{\{i,j\}=\{k,l\}}
                 \qquad(k\ne l).
$$
Indeed for this prime prescribe residues $0,\ell_{ij}$ modulo
$\ell_{ij}^2$ for the designated pair and distinct nonzero residues
modulo $\ell_{ij}$ for all other indices. Combine by the Chinese
remainder theorem and take distinct representatives.

On $\mathbb Q^\times$ take the character
$$
 \theta(x)=\exp\left(\frac{2\pi i}{M}
          \sum_{i<j:\,\mathrm{same\ color}}ij\,v_{\ell_{ij}}(x)\right).
$$
One may give indices $1,2,3$ the same color for $N\ge4$, making its
order $M$ by the coprimality of the weights $2,3$.
Use $P(z)=M^{-1}\sum_{j=0}^{M-1}\theta(z)^j$.
For distinct $a,r\in A$ and $b,s\in C$ let
$$
 Z=\frac{(x_a-x_r)(x_b-x_s)}{(x_a-x_b)(x_r-x_s)}.
$$
Then $P(Z)=1$ exactly when $a,s$ have one color and $r,b$ the other;
all other values are zero. To see this, give each same-color edge its
weight $ij$ and every other edge weight zero. The alternating sum of
the four weights lies strictly between $-M$ and $M$. When all sites
have one color it is $(a-s)(r-b)\ne0$. With three sites of one color
and one of the other it is the difference of two distinct weights on
edges sharing an endpoint. For two sites of each color, either all
four weights vanish or the two nonzero weights have the same sign.

Thus the mean of $P(Z)$ on valid ordered quadruples equals
$N^2/(8(N-1)^2)$. The two orientations never activate together.
Every undirected link with anchors of one type and the other type
varying is either empty or complete bipartite. In any four-edge
event between ordered row pairs $(a_i,r_i)$ and ordered column
pairs $(b_j,s_j)$, both $a_i$ and both $s_j$ have one color, with
all $r_i,b_j$ the other color. In particular neither the base nor the
external corner is active. This is exactly the clean condition in the
corner argument. The fourfold multiplicative identity is preserved
and the product phase on those corners equals one.

The construction has arbitrary $N$, and $M$ can be taken between
$N^{5/2}$ and $N^{8/3}$ for large $N$. These exponents only compare
the alphabet and block sizes. No reduction of this character to
a cyclic character modulo a specified prime, no Jacobi coefficient
identity and no prime-field incidence hypotheses are asserted.

The [integer replay](../../../scripts/probes/probe_paley_corner_obstruction.py)
tests the congruences and counts all the directed rectangles for
$N=4,6,8$. See the [finite-field argument](paley-quarter-gap-box.md)
for the additional incidence inputs.
