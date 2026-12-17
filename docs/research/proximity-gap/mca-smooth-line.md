# The residual line occurs on smooth grids at budget plus one

This written construction tests the line alternative in the [deformation staircase](mca-staircase.md). It does not assume MCA safety and gives no evidence for safety at the constructed agreements. In fact the complete auxiliary list is far larger than the budget. The point is that even the **whole space** of compatible degree-at-most-\(k\) deformations of a selected list of size just one above budget can be collinear over the function field.

Let \(2^{250}<p<2^{256}\) be prime, \(n=2^{30}\mid p-1\), \(B=\lfloor p/2^{128}\rfloor\), and \(k=n/r\) for \(r\in\{2,4,8,16\}\). For any smooth coset of size \(n\) over \(F=\mathbb F_p\) and each \(s\in\{1,2,4,8,16,32\}\) there are \(B+1\) distinct polynomials of degree **at most** \(k\) with exactly \(t=k+2s\) hits to the same scalar word \(y\) on respective marked sets. The compatible center space on these marks is precisely
\[
 \{C+ay:\deg C\le k,\ a\in F\}.
\]
In particular every compatible tuple consists of the polynomials \(C+a f_i\), with the same \(C,a\) on all rows. The space of center words has dimension \(k+2\), including just one direction beyond the common polynomial translations. No assertion is made that these rows all have degree strictly below \(k\).

Here are the largest hit counts obtained by this argument. The [arithmetic probe](../../../scripts/probes/probe_mca_smooth_line.py) checks the parameter inequalities.

| Rate | \(k\) | Hits at \(s=32\) |
|---|---:|---:|
| 1/2 | 536870912 | 536870976 |
| 1/4 | 268435456 | 268435520 |
| 1/8 | 134217728 | 134217792 |
| 1/16 | 67108864 | 67108928 |

## Two asymmetric zero-sum masks

Put \(N=n/s\), \(K=k/s\), and \(H=\mu_N\). For each \(l\in\{3,-1\}\) separately, we claim there is an even-sized subset \(A\subset H\) of size at most \(2^{18}\), with no opposite pair and
\[
 \sum_{x\in A}x=0,\qquad \sum_{x\in A}x^l\ne0.
\]

First find a multiset relation in the subgroup \(H_0=\mu_{128}\), with primitive root \(\zeta\). The \(17^{64}>2p\) vectors of digits in \(\{0,\ldots,16\}^{64}\) give two vectors with the same sum against \((\zeta^i)_{0\le i<64}\) and the same digit-sum parity. Their difference gives a nonzero integral vector with entries \(|a_i|\le16\), even sum and \(P(\zeta)=0\) for \(P(T)=\sum a_iT^i\).

We have \(P(\zeta^l)\ne0\). Indeed multiplication by \(P\) in \(\mathbb Z[T]/(T^{64}+1)\) has nonzero determinant by irreducibility of the cyclotomic polynomial. Every column has Euclidean norm at most \(16\sqrt{64}=128\), so the absolute determinant is at most \(128^{64}<p^2\). Two zeros at these distinct 128th roots would give two independent left null vectors over \(F\) by evaluation, forcing divisibility by \(p^2\) by Smith normal form. This proves the claim for the multiset containing \(|a_i|\) copies of \(\operatorname{sgn}(a_i)\zeta^i\), since \(l\) is odd, also when \(l=-1\).

We now replace the repeated terms in at most sixteen layers. Each layer consists of the terms of multiplicity at least that layer number, taken once each. There are no opposites or repetitions within a layer. We use a set of 277 positions in the cyclic quotient \(H/H_0\) with distinct ordered differences between different positions.

Here is an elementary construction of those positions. In \(\mathbb F_{277^2}\) take a multiplicative generator \(\theta\), and use the 277 logarithms to base \(\theta\) of \(\theta+a\) for \(a\in\mathbb F_{277}\). Equal differences for pairs \((a,b),(c,d)\) give \((\theta+a)(\theta+d)=(\theta+c)(\theta+b)\), so the two unordered pairs \(\{a,d\},\{c,b\}\) agree by the independence of \(1,\theta\). When \(a\ne b\) this forces \((a,b)=(c,d)\). Choose integer logarithms between zero and \(277^2-2\). They retain distinct ordered differences modulo \(N/128\), since this modulus is at least \(2^{18}>2(277^2-1)\).

Choose one representative from each position in \(H\). For each layer, exclude only the pivot positions already used. At least \(277-15\ge257\) representatives remain. Take any 257. Their \(2^{257}>2p\) subsets give two distinct ones with the same field sum and cardinality parity. Cancel their intersection and negate the terms on the second side. This gives a nonempty even zero-sum set with distinct positions modulo \(H_0\), hence without opposites. Pick a term as the new pivot and scale the set by an element of \(H\) taking that term to \(-1\).

If this set already has nonzero \(l\)-th sum we are done. Otherwise the remaining set \(T\) after removing \(-1\) has odd size at most 256 and both sum and \(l\)-th sum equal to one. The positions of its elements are differences from the pivot to other positions, since \(-1\in H_0\). All these positions are distinct **across all layers** by the ordered-difference property and the use of different pivots.

Replace each term \(h\) in that layer by the terms of \(hT\). For each fixed element of \(T\), multiplication preserves distinctness and nonopposition of the layer. Different elements across all the sets \(T\) use disjoint positions modulo \(H_0\) and so cannot yield repeated or opposite elements. Both sums are preserved and so is the total parity. The size is at most \(64\cdot16\cdot256=2^{18}\), proving the mask claim.

## The base grid

Write \(Y\) for the polynomial variable on \(H\). Let \(t_0=K+2\), \(2L=N-t_0\). Use the center \(y_0(Y)=Y^{t_0}\). Use **all** subsets \(S\subset H\) with \(|S|=t_0\) and sum zero. With \(Z_S=\prod_{a\in S}(Y-a)\), set
\[
 f_S=Y^{t_0}-Z_S.
\]
The leading two terms cancel, giving degree at most \(K\). The marked hits are exactly \(S\), and different sets give distinct polynomials.

Let \(W\) be the vector space of all words on \(H\) represented on each \(S\) individually by a polynomial of degree at most \(K\). This space is invariant under dilation by a generator of \(H\), since dilation permutes the allowed sets. The monomials \(1,Y,\ldots,Y^{N-1}\) are an eigenbasis with distinct eigenvalues. Spectral projection by interpolation in the dilation operator shows that \(W\) is spanned by the monomials it contains.

For \(0\le b\le2L\), the degree-\((K+1)\) coefficient of the interpolant of \(Y^{K+1+b}\) on \(S\) is
\[
 [T^b]\prod_{x\in S}(1-xT)^{-1}
 =(-1)^b e_b(H\setminus S),
\]
where \(e_b\) is elementary symmetric of degree \(b\). Indeed Lagrange interpolation gives \(\sum_{x\in S}x^{K+1+b}/Z_S'(x)\), whose generating function is the displayed product by partial fractions. The second equality follows from \(\prod_{x\in H}(1-xT)=1-T^N\) and \(b<N\). Membership therefore requires this elementary coefficient to vanish for every admissible complement. For \(b=1\) it vanishes by zero sum.

We use the following elementary independence. On the size-\(u\) subsets of at least \(u+1\) distinct nonzero elements, the functions \(e_0,\ldots,e_u\) are independent. Fix \(u+1\) elements and omit each one in turn. The coefficient vectors of the resulting products \(\prod(1-xT)\) are independent by evaluating at the reciprocals of the omitted elements.

For every even \(b\) from zero to \(2L\), use a complement consisting of \(L\) opposite pairs. The required coefficient is, up to sign, \(e_{b/2}\) of their distinct squared representatives. Some choice makes it nonzero by independence.

For odd \(b\) use complements consisting of one mask \(A\) of size \(a\) and \(u=L-a/2\) free opposite pairs disjoint from \(A\cup(-A)\). This is possible with at least \(u+1\) free pair positions, since \(N/2-a-u=(K+2-a)/2\ge1\). If \(V\) denotes the chosen squared representatives, the elementary coefficient is
\[
 \sum_{i=0}^{u}(-1)^i e_i(V)e_{b-2i}(A)
\]
with out-of-range coefficients zero. It is nonzero for some choice as soon as one coefficient \(e_{b-2i}(A)\) is nonzero.

For the cubic mask \(e_3(A)=\sum x^3/3\ne0\) by zero sum and Newton's identities. This covers odd \(b\) from 3 through \(2L-a+3\). For the inverse mask \(e_{a-1}(A)=(\prod x)\sum x^{-1}\ne0\), covering odd \(b\) from \(a-1\) through \(2L-1\). The intervals overlap since both sizes are at most \(2^{18}\) and \(2L\ge2\cdot2^{18}\). We obtain
\[
 W=F[Y]_{\le K}|_H+F y_0.
\]

The center space for degree at most \(K-1\) on each set is exactly the restrictions of degree at most \(K-1\) polynomials. Indeed the unique interpolants of \(C+a y_0\) are \(C+a f_S\). On paired sets the degree-\(K\) coefficient of \(f_S\) is the sum of the squared representatives of the pairs. Exchanging one pair varies this sum, forcing \(a=0\) and then \(\deg C\le K-1\).

## Pullback and restriction to the budget

On \(\mu_n\) pull back the center, rows and supports under \(Y=X^s\). Each fibre has exactly \(s\) points, giving the claimed hit count. Every word has a unique decomposition
\[
 \sum_{j=0}^{s-1} X^j w_j(X^s)
\]
by decomposing its degree-below-\(n\) interpolant by exponents modulo \(s\). Agreement with a polynomial of degree at most \(sK\) on a full fibre implies equality of every component there, since a polynomial in \(X\) of degree below \(s\) vanishing at the \(s\) fibre points is zero. Hence on all base supports \(w_0\) admits degree at most \(K\) and each \(w_j\) for \(j>0\) admits degree at most \(K-1\). The two base results now give exactly the claimed center space. Scaling the grid by a nonzero element transports the construction to every coset.

There are at least \(\binom{N/2}{K/2+1}\ge\binom{512}{256}>2^{128}\) supports by the paired sets alone. Each lifted support imposes homogeneous linear conditions on the \(n\)-dimensional space of center words. Select a basis of all such equations from their union, and retain one corresponding support for each chosen equation. This uses at most \(n-k-2\) supports and already preserves the full center space. Add arbitrary other supports up to exactly \(B+1\), possible since \(n<B<2^{128}\). On each support the interpolant is unique by \(t>k\), so the tuple conclusion follows.

This shows why the line case is genuine even for the specified smooth primes, lengths and rates. The agreement surplus here is at most 64. It is well below the large surpluses at the four sponsor test points of the staircase. The construction gives no assertion about simultaneous external collisions of these selected rows or the safety of any of those test points.
