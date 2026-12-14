# A sparse Paley correlation survives in almost every pair representation

Let $G=\mathrm{PGL}_2(\mathbb F_p)$ for an odd prime $p$, acting by permutations $\pi$ of the ordered distinct pairs $\Omega$ from the projective line. Put $D=|\Omega|=p(p+1)$. Take disjoint sets $A,B$ of respective sizes $m,n>0$ with $2mn\le p$, and $S=A\times B$, $M=mn$, $N=\max(m,n)$. Fix any orthogonal decomposition of $\mathbb C^\Omega$ into irreducibles and write $P_j$ for its projections and $d_j$ for their ranks.

**Written result.** There are between $p$ and $p+4$ summands and at least $p-2$ inequivalent types. For any two vectors $f,h$ supported on $S$ with entries bounded by $1/\sqrt M$, write $b=h^*f$. Then
$$
 \sum_j\frac{d_j}D
  \left|\frac D{d_j} h^*P_j f-b\right|^2
                   \ll \frac{N^2}{p}.                                \tag{1}
$$
In particular take $h=\mathbf1_S/\sqrt M$ and $f(a,b')=\chi(a-b')/\sqrt M$ on a finite rectangle, or insert arbitrary bounded vertex weights in $f$. If $|b|\ge\delta>0$, then outside $O(N^2/\delta^2)$ summands,
$$
        |h^*P_j f|\ge\frac{\delta d_j}{2D}.
$$
Both vectors also have projection norms at most $\sqrt{2d_j/D}$ outside this many exceptions. Thus their normalized projections have correlation at least $\delta/4$ there. At $N\le p^{1/2-\epsilon}$ and $\delta=p^{-o(1)}$, a putative obstruction must be visible in **$p-O(p^{1-2\epsilon+o(1)})$ inequivalent types**. In particular removing every copy of any $o(p)$ types cannot remove a fixed positive bias. These conclusions permit any prescribed choice of decomposition, including one depending on the rectangle.

There is a simultaneous version for very small sets. With $I_S$ the coordinate inclusion from $\mathbb C^S$, outside at most $1+O(M^2/\eta^2)$ summands one has
$$
          \left\|\frac{D}{d_j}I_S^*P_j I_S-I\right\|_{\rm op}
                      \le\eta .                                    \tag{2}
$$
Thus for $mn\le p^{1/2-\epsilon}$ one can take $\eta=p^{-\epsilon/2}$ and use the **same** good summands simultaneously for every vector supported on the rectangle, without an entry bound.

The [exact probe](../../../scripts/probes/probe_paley_pair_representations.py) checks the weighted orbit identity and the double-transposition count on 38 rectangles, enumerating 27,840 projectivities over seven small fields. It does not test an asymptotic cancellation statement.

The projections in (1) are for the ordinary permutation action on pairs. The character is inside the tested vector. This is not an assertion about different placements of one side of the rectangle. In fact the result holds equally for a planted sign pattern. It rules out concentrating this correlation in a short list of pair representations, and leaves its magnitude open.

## Counting orbits of two pairs

Averaging conjugates of $fh^*$ gives the matrix
$$
              W=\mathbb E_{g\in G}\pi(g)fh^*\pi(g)^* .
$$
Its entries on each orbit in $\Omega^2$ are the average of the original entries over that orbit. The diagonal value is $b/D$. For two different pairs in $S$ there are at least three different labels because $A$ and $B$ are disjoint. The corresponding orbit has cardinality $|G|=(p-1)D$ by sharp triple transitivity. Thus exactly
$$
 D\|W-bI/D\|_F^2=
    \frac1{p-1}\sum_{\mathcal O}
      \left|\sum_{(s,t)\in\mathcal O\cap S^2}f_s\overline{h_t}\right|^2,       \tag{3}
$$
where the sum uses only off-diagonal orbits meeting $S^2$.

For two pairs sharing their first label or their second label the two orbit populations are $M(n-1)$ and $M(m-1)$. For the orbits of four distinct labels write $R_\lambda$ for their populations, indexed by cross-ratio. We claim
$$
                        \sum_\lambda R_\lambda^2\ll M^3.             \tag{4}
$$
For clarity, if $(a,b,c,d)$ and $(a',b',c',d')$ are two quadruples in the same orbit, then there is a unique projectivity sending the first to $(b',a',d',c')$. Indeed the double transposition preserves cross-ratio by canceling the four determinant signs. Thus the left side counts maps with ordered quadruples of hits in
$$
                       (A\times B)\cup(B\times A).
$$
For an upper bound drop the ordering restrictions on which side supplies each input, while keeping all four inputs distinct. Each map hits at most $2\min(m,n)$ points. For $r$ hits in this grid of $L=2M\le p$ points, the [rich-projectivity estimate](paley-rich-projectivities.md) bounds the number with at least $u>140$ hits by $O(L^3/u^5+L/u)$, using its large-occupancy extension. The grid can be made finite by moving infinity away from both sets. For $3\le r\le140$ use the count of ordered distinct triples of grid points, at most $L^3$ since a map is uniquely determined by their distinct inputs and outputs. Summing $r^4$ dyadically above this range costs
$$
        O(L^3+L(2\min(m,n))^3)=O(M^3).
$$
This proves (4). Consequently (3) is $O(((m-1)^2+(n-1)^2+M)/(p-1))$. For each invariant projection $P_j$, $\operatorname{tr}(P_jW)=h^*P_j f$. Bessel on the orthonormal matrices $P_j/\sqrt{d_j}$ proves (1). Apply it also with each of $f,h$ repeated to bound the projection norms.

For (2), the diagonal entries of $P_j$ are exactly $d_j/D$ by transitivity. Apply (3) to two distinct unit coordinate vectors from $S$. Its right side is $1/(p-1)$. Bessel and summation over the ordered coordinate pairs give
$$
        \sum_j \frac{d_j}{D}
          \left\|\frac{D}{d_j}I_S^*P_j I_S-I\right\|_F^2
                      \le\frac{M(M-1)}{p-1}.                        \tag{5}
$$
The dimension bounds below and Frobenius domination finish the proof.

## Counting irreducible summands without a character table

Let $U$ be the upper unitriangular translations, $B_0$ the stabilizer of infinity, and $H$ the diagonal dilations. The pair representation is transitive with stabilizer $H$. The commutant has dimension the number of $H$-orbits on $\Omega$, since a commuting matrix has constant entries on every simultaneous orbit. There are two ordered pairs on $0,\infty$, four orbits with one of these special points and one nonzero finite coordinate, and $p-2$ orbits indexed by the ratio of two distinct nonzero finite coordinates. Thus for the multiplicities $m_\rho$,
$$
                         \sum_\rho m_\rho^2=p+4.
$$

Every irreducible $V$ of $G$ has dimension at most $p+1$. When $V^U\ne0$, this space is stable under $B_0$ and contains a line stable under $B_0$ since $B_0/U$ is abelian. Its translates span $V$ using at most $p+1$ cosets. When $V^U=0$, the nontrivial characters of $U$ are permuted transitively by $H$ and each occurs with multiplicity at most one, as proved below. This gives dimension $p-1$. More generally the same transitivity gives dimension at least $p-1$ unless $U$ acts trivially. In the latter case the kernel contains all conjugates of $U$, hence the image of $\mathrm{SL}_2$ by elementary row operations. The quotient has order two by determinant modulo squares, and the nontrivial character does not occur on pairs since a nonsquare dilation fixes $(0,\infty)$. Only the one-dimensional constants remain.

For the multiplicity claim, fix a nontrivial additive character $\psi$ of $U$. In the complex group algebra put
$$
                   e=|U|^{-1}\sum_{u\in U}\overline{\psi(u)}u .
$$
This idempotent acts on any representation by projection to its $\psi$-space. The algebra $e\mathbb C[G]e$ is commutative. Indeed the anti-involution
$$
               \begin{pmatrix}a&b\\c&d\end{pmatrix}
                  \mapsto\begin{pmatrix}d&b\\c&a\end{pmatrix}
$$
fixes $U$ pointwise and fixes each $ege$. For $c\ne0$, write $g=u_1wu_2$ with $u_i\in U$ and $w$ antidiagonal by clearing the two diagonal entries. The anti-involution exchanges $u_1,u_2$ in this factorization, which leaves $ege=\psi(u_1)\psi(u_2)ewe$ unchanged. For $c=0$ the element $ege$ vanishes unless $g$ preserves $\psi$ under conjugation, by moving translations across $g$. The stabilizing slope must be one, so the remaining $g$ lie in $U$. Thus the anti-involution fixes the whole corner and reverses products, proving commutativity. If the projected space in an irreducible representation had dimension greater than one, any nonzero projected vector would generate that space under the corner by irreducibility. A common eigenline of the commuting operators contradicts this.

Finally $\sum m_\rho\ge D/(p+1)=p$, whereas $\sum m_\rho\le\sum m_\rho^2=p+4$. Since $2(m_\rho-1)\le m_\rho(m_\rho-1)$ for positive multiplicities, there are at least $p-2$ distinct types. All but the constants have dimension at least $p-1$, as used above.
