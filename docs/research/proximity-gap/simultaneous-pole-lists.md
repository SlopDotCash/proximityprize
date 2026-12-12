# Half-rate lists from simultaneous locator values at zero and both signs

A dyadic subgroup supports lists of size at least $2^{(c-o(1))/\eta}$ at agreement fraction $1/2+\eta$ along the sequence below, with

$$
2.0290470<c<2.0290509.
$$

The construction works in **every field containing the required roots of unity**, on every multiplicative coset, at every positive interleaving width. It gives a lower bound on the worst list size and hence an **upper bound** on the first failing error count. The exponent also has a matching upper bound for one restricted family of locator fibres in characteristic zero. The general finite-field optimum remains open.

This is a written proof with a [reproducible integer and finite-field check](../../../scripts/probes/sponsor_ceilings/simultaneous_poles.py). The new counting and lifting argument here has no Lean verification.

## Why require simultaneous values?

[Al Kindi, Theorem 1.1 and Corollary 1.2](https://opencryptology.org/2026/2245.pdf) fixes a product of quotient roots. At half rate the resulting entropy coefficient is two. One can further require the locator to take a fixed value at each of two opposite sites. This adds two full fibres of agreement, at the cost of having to preserve more than half of the original exponent to win asymptotically.

Earlier constructions in this repository [count reciprocal-pair signatures](reciprocal-fiber-lists.md), [subtract intersections between the two signs](oriented-fiber-list-bounds.md), and [serve a second sign on part of a fibre](sponsor-regime-ceilings.md). The key counting observation here is to use the intersection itself. In a pair of sibling nodes with equal occupancies, the four choices of singleton orientations preserve the two values up to a bounded phase space. A node and its two children already give **66** choices in place of the 64 obtained by taking only singletons. Repeating this calculation through the entire tree preserves the surplus at positive density. This builds on the existing tree mechanism. The comparison concerns these explicit constructions and makes no global priority claim.

## The finite statement

Take $d\ge1$, $s=4\cdot 2^d$, $n=sh$, $k=n/2$, with $h\ge1$ and a primitive $n$th root in the field. For the smooth challenge take $h$ a power of two. Let $F_0(0)=1$, $F_0(v)=0$ for all other integers, and set

$$
F_j(v)=F_{j-1}(v)^2+4F_{j-1}(v-1)^2+F_{j-1}(v-2)^2,\qquad C_j=F_j(j).
$$

There is one word at agreement at least $k+4h-1$ with at least

$$
\frac{C_{d-1}^2}{2s(2^d-1)}
$$

distinct codewords. For sharper finite bounds define $P_0(0;Z)=1$, $P_0(v;Z)=0$ otherwise and

$$
 P_j(v;Z)=\sum_{e=0}^2 w_e Z^e P_{j-1}(v-e;Z)^2,\qquad
 (w_0,w_1,w_2)=(1,4,1).
$$

For any integer $v$ the same construction, with the choice of centre depending on $v$, gives at least

$$
 \left\lceil \frac{[Z^{s/4}]P_d(v;Z)}{2s}\right\rceil
$$

words at that agreement. In particular a budget $B$ is exceeded whenever this coefficient is greater than $2sB$.

### Four roots at a node

Write $\mu_s$ for the quotient subgroup. Choose $i$ of order four and a square root $z$ of $i$ in $\mu_s$. Make a binary tree with $d$ levels. The root has label $z$. At a node with label $x$ take child labels $a,b$ with $a^2=x$ and $b^2=-x$. Stop after reaching order $s$. Associate to $x$ the four sites $\{x,x^{-1},-x,-x^{-1}\}$. Each node has order at least eight, so these are distinct. The two child blocks are disjoint since their squares lie in distinct inverse pairs. Together they are the full inverse image of the parent block under squaring. The root block consists of all four elements of order eight. Thus the $N=2^d-1$ blocks partition $\mu_s\setminus\{1,-1,i,-i\}$.

Select the same number $e$ from each of the two inverse pairs in a block. If $V$ is the set selected there and $L_V(Y)=\prod_{t\in V}(Y-t)$, then

$$
 L_V(1)=\lambda(1-x^2)^e,\qquad
 L_V(-1)=\sigma L_V(1),\qquad
 L_V(0)=\lambda^2(-x^2)^e .
$$

Direct multiplication gives the full table.

| Selection | $e$ | $\lambda$ | $\sigma$ |
|---|---:|---:|---:|
| Empty | 0 | $1$ | $1$ |
| $x,-x$ | 1 | $1$ | $1$ |
| $x^{-1},-x^{-1}$ | 1 | $-x^{-2}$ | $1$ |
| $x,-x^{-1}$ | 1 | $x^{-1}$ | $-1$ |
| $x^{-1},-x$ | 1 | $-x^{-1}$ | $-1$ |
| All four | 2 | $-x^{-2}$ | $1$ |

The child identities

$$
 (1-a^2)(1-b^2)=1-x^2,\qquad
 (-a^2)(-b^2)=-x^2
$$

make both factors telescope. If every root-to-leaf path has the same sum $v$ of the occupancies $e$, then for the entire selection $U$ the displayed formulas hold with $(x,e)=(z,v)$ and with $\lambda,\sigma$ the products of all the local values. Indeed both child subtrees have path sum $v-e$ at a parent of occupancy $e$, giving the claim by induction. There are at most $2s$ possible phase pairs because $\lambda\in\mu_s$ and $\sigma\in\{1,-1\}$. This keeps the sign as well as the root of unity, including in positive characteristic.

### Counting and the odd cardinality

The polynomial $P_d(v;Z)$ counts the selections by **half** their size. The root contributes $w_e Z^e$ and the independent children each contribute $P_{d-1}(v-e;Z)$. In particular $F_d(v)=P_d(v;1)$. At two levels the central count is $1+4\cdot4^2+1=66$. At three levels the central count is $20^2+4\cdot66^2+20^2=18{,}224$.

We need a set $T$ of size $s/2+1$. Use a selection $U$ of size $s/2$ and adjoin **only** $i$. Every $T$ then avoids $-i,1,-1$. Appending this same point multiplies each of the three locator values by a fixed nonzero factor. One phase class therefore gives at least the stated coefficient bound with all three $L_T(0),L_T(1),L_T(-1)$ fixed.

For a uniform lower bound, force the top occupancy to be two and give both children path sum $d-1$. Each child has $N'=2^{d-1}-1$ nodes. Write $a_j=[Z^j]P_{d-1}(d-1;Z)$. Complementation exchanges half-sizes $j$ and $2N'-j$ and preserves these path sums. To reach total half-size $s/4$ the two children must contribute $2N'$ between them, so the count is

$$
 \sum_{j=0}^{2N'}a_ja_{2N'-j}=\sum_j a_j^2
 \ \ge\ \frac{C_{d-1}^2}{2N'+1}.
$$

This is a subfamily with global path sum $d+1$. Dividing by $2s$ proves the first count.

### Turning the three values into one closed ball

Fix one set $T_0$ in the phase class. Define $Q_T=(L_{T_0}-L_T)/Y$. Equal constants give divisibility and monicity cancels the leading term. Thus $\deg Q_T\le s/2-1$. The two shared values at $\pm1$ make $Q_T$ vanish at both points.

On $\mu_n$ write $y=X^h$ and let $H$ vanish at exactly $h-1$ chosen sites over $-i$, with degree $h-1$. Use $H=1$ at $h=1$. Set

$$
 P_T(X)=H(X)Q_T(X^h),\qquad
 w(X)=
 \begin{cases}
  0 & y\in\{1,-1\},\\
  H(X)L_{T_0}(y)/y & \text{otherwise}.
 \end{cases}
$$

Every $P_T$ has degree at most $h-1+h(s/2-1)=k-1$. On the ordinary fibres the discrepancy is $H(X)L_T(y)/y$. Thus the agreement comprises exactly the $|T|$ complete fibres, the two complete fibres above $\pm1$, and the $h-1$ chosen points over $-i$. Its size is $(s/2+1)h+2h+h-1=k+4h-1$. Distinct sets give different agreement sets. Dilating the input transports the construction to any coset, and repeating the scalar centre and each word in every row preserves both agreement and distinctness.

An alternate use of the same table fixes the three values for sets of size $s/2+3$, using $[Z^{s/4+1}]P_d(v;Z)$ before adjoining $i$. Divide the locator difference by $D(Y)=Y(Y^2-1)$, obtaining degree at most $s/2-1$ again. Take $H$ over $-i$ as before, and on the ordinary fibres replace the centre denominator $y$ by $D(y)$. The set fibres and the common roots alone give $k+4h-1$ agreements. The count in the finite example below uses the first construction.

## The entropy coefficient

Each $F_d$ is symmetric about $d$ and unimodal. Squaring entries preserves both properties and the recurrence convolves with $(1,4,1)$. In detail the difference between adjacent entries through the centre is nonnegative by monotonicity of the previous squared row, except possibly for the last step. At the last step, writing $A,B,C$ for its central entry and first two flanking entries, the difference is $3(A-B)+(B-C)\ge0$. Consequently

$$
 4C_{d-1}^2\le C_d\le6C_{d-1}^2.
$$

The increasing sequence $b_d=2^{-d}\log_2 C_d$ has a finite limit $c$, with

$$
 b_d+2/2^d\le c\le b_d+(\log_2 6)/2^d .
$$

The integer $C_{19}$ has bit length $1{,}063{,}804$. Substituting the two bounding powers of two and $\log_2 6<3$ proves the interval in the introduction. The finite lower bound gives $\log_2 L\ge c\,2^d-O(d)$ for the exhibited list size $L$. Since $\eta=(4-1/h)/s$ and $s=4\cdot2^d$, taking $d,h\to\infty$ proves the claim. For example, one may take $h=2^d$ and at each length any prime admitting an element of order $n$. Arbitrarily large such primes exist since any odd prime dividing $2^{2^r}+1$ has order of $2$ equal to $2^{r+1}$.

## What is optimal in characteristic zero?

Here is a matching upper bound restricted to this locator statistic. Work over $\mathbb C$ and allow **all** subsets $T$ of $\mu_s\setminus\{1,-1\}$, with no size constraint. The maximum number giving any one pair $(|L_T(1)|,|L_T(-1)|)$ is exactly

$$
 2C_d+2F_d(d-1).
$$

It follows that the maximum size of a class of $(s/2+1)$-sets with fixed values at $0,1,-1$ has logarithm $c\,2^d+O(d)$ in characteristic zero, by combining this upper bound with the construction above. The conclusion for exact values transports through a complex embedding of the cyclotomic subfield. Finite fields can have extra multiplicative relations. This argument gives no upper bound for arbitrary centres.

**Recovering the path sums.** Use the original inverse-pair tree, whose top pair is $\{i,-i\}$ and whose remaining sibling pairs are the four-root blocks above. The occupancy of each inverse pair lies in $\{0,1,2\}$. The identity $|1-x^2|=|1-x||1+x|$ expands $|L_T(1)|$ into primitive chord lengths raised to the sums of the occupancies along the paths to the odd leaves. These lengths are multiplicatively independent by the [dyadic primitive chord theorem](../../../ArkLib/Research/ProximityGap/Frontier/DyadicPrimitiveChords.lean) ([written proof](quarter-dyadic-parity.md)). Hence the first norm fixes every path sum. The second norm fixes the path sums after exchanging each two siblings, since negation fixes the top pair and swaps every other pair with its sibling.

For two selections in the same norm fibre let $x_p$ be their occupancy difference at inverse pair $p$. Let $p'$ be its sibling, taking the top as its own sibling. Every path sum of $x_p-x_{p'}$ vanishes. Average over the leaves below any node. The contributions strictly below that node sum to zero by sibling cancellation, so the path down to the node also has sum zero. Subtracting the corresponding sum down to its parent shows $x_p=x_{p'}$. Thus the imbalance $\delta$ between the two sibling occupancies at each four-root block is fixed across the fibre.

**Removing imbalances for an upper bound.** For a given block write its occupancies as $(e+\delta,e)$. The number of local selections is $\binom2{e+\delta}\binom2e$. Once all imbalances are fixed, one prescribes for each path in the four-root tree the sum of its $e$ entries plus the top occupancy $r$ of $\{i,-i\}$. Indeed every such path comes from an inverse-pair path, and its difference from that original sum is a known sum of imbalances. The factor for the top pair is $\binom2r$.

At a block with $\delta\ne0$ the sum of the local multiplicities over possible $e$ is at most four. Choose the $e_*$ admitting the largest number of choices at all other sites, including their orientations. Replacing the block by $(1,1)$ gives four choices, and adding $1-e_*$ to every path target passing through that block preserves all those exterior choices. This bounds the old count by a balanced-block count with new targets. Repeating at all imbalanced blocks can only increase the upper estimate. The targets are allowed to vary in this maximization.

**Maximizing the balanced count.** For a $j$-level tree with balanced blocks, let $H_j(V)$ count selections realizing an arbitrary vector of path sums $V$ without the top pair. With $r_j=2^{j-1}$ leaves,

$$
 H_j(V)\le\prod_{\ell=1}^{r_j} F_j(V_\ell)^{1/r_j}.
$$

At $j=1$ this is equality. At higher levels condition on the root occupancy $e$, multiply the two inductive bounds for the child vectors shifted by $-e$, and sum with weights $w_e$. Hölder's inequality over the $r_j$ leaves bounds this by the geometric mean of $\sum_e w_e F_{j-1}(V_\ell-e)^2=F_j(V_\ell)$, proving the inequality.

Restoring the top pair, sum over $r=0,1,2$ with weights $\binom2r$ and apply Hölder once more. The result is at most the largest entry of $F_d(v)+2F_d(v-1)+F_d(v-2)$, attained at $v=d+1$ by symmetry and unimodality. This gives the claimed maximum. It is attained by balanced blocks with every full path sum equal to $d+1$. All those selections have the same two norms because swapping siblings leaves their occupancies unchanged.

## The exact polynomial factor for this restricted family

Let $A_s$ be the largest number of $(s/2+1)$-subsets of $\mu_s\setminus\{1,-1\}$ with a common triple $(L_T(0),L_T(1),L_T(-1))$. In characteristic zero the sharper estimate is

$$
 A_s=\Theta\left(\frac{2^{c s/4}}{s^{3/2}}\right).
$$

The **lower** estimate holds over every field containing the roots and even with $i$ required and $-i$ excluded, so it also improves the explicit list construction. The finite inequalities above remain useful because this asymptotic statement suppresses constants. The tail estimate for $b_d$ gives $C_d=\Theta(2^{c s/4})$.

### Lower estimate via the second moment of the half-size

For a $j$-level balanced tree let $N_j=2^j-1$. For each selection with path sum $j+t$, write $X$ for its half-size minus $N_j$. Define $R_j(t),M_j(t),S_j(t)$ to be the sums of $1,X,X^2$ respectively over these selections, **each divided by $C_j$**. In particular $R_j(0)=1$ and $M_j(0)=0$ by complementation. The zero-level tree has $X=0$.

Write $R,M,S$ for the preceding row and let $\alpha=e-1$ at the root. In the following sums over $\alpha=-1,0,1$ put $w=w_{\alpha+1}$ and evaluate all preceding entries at $t-\alpha$. Since $X=\alpha+X_{\rm left}+X_{\rm right}$, the recurrences with $D=C_j/C_{j-1}^2=4+2R(1)^2$ are

$$
\begin{aligned}
 D R_j(t)&=\sum_\alpha w R^2,\\
 D M_j(t)&=\sum_\alpha w(2RM+\alpha R^2),\\
 D S_j(t)&=\sum_\alpha w(2RS+2M^2+4\alpha RM+\alpha^2R^2).
\end{aligned}
$$

Uniformly in $j$, $R_j(1)\le2/5$ and $R_j(2)\le1/20$. Indeed, writing $x=R(1)$, the new first flank is at most $(1+4x^2+1/400)/(4+2x^2)$, increasing through $x=2/5$ and still below $2/5$ there. The new second flank is at most $((2/5)^2+5/400)/4<1/20$ by unimodality. Symmetry gives the negative flanks.

For $t\ne0$ the sum of the coefficients $2wR/D$ **excluding** $t-\alpha=0$ is at most $33/40$. At $|t|=1$ the bound is $(8\cdot 2/5+2/20)/4$, and farther out it is at most $(2\cdot 2/5+10/20)/4$. Thus $|M_j(t)|\le6$ by induction since $6\cdot33/40+1<6$. In the second moment recurrence the terms other than $2RS$, summed with weights and divided by $D$, have absolute value at most $(6/4)(2\cdot6^2+4\cdot6+1)<146$.

It follows by induction that

$$
 S_j(t)\le 546N_j R_j(t)+1000\,\mathbf1_{t\ne0}.
$$

Indeed the part proportional to $R$ contributes $2\cdot546N_{j-1}R_j(t)$. For $t\ne0$ the remaining terms cost at most $825+146<1000$. At $t=0$ the two off-centre coefficients sum to at most $4R(1)/D\le2/5$, giving $400+146=546$ as required.

In the earlier two-child count with the top occupancy fixed to two, at least half the child selections now lie in $O(\sqrt{s})$ consecutive half-sizes by Chebyshev's inequality applied to $S_{d-1}(0)$. Cauchy–Schwarz on this shorter interval gives $\sum_j a_j^2=\Omega(C_{d-1}^2/\sqrt{s})$. Dividing by $2s$ proves the asserted lower bound.

### Upper estimate via cardinalities and orientations

Continue in characteristic zero. Fix a norm fibre and its imbalances and path targets as above. First, imposing any one cardinality costs a factor $O(1/\sqrt{s})$ relative to the upper bound $O(C_d)$. Here is a uniform argument even for nonconstant targets.

For $d\ge2$ split off the $r=2^{d-2}$ disjoint bottom two-level trees. Fix all choices above them, including the top inverse pair. Each remaining block has three fixed imbalances and two residual path sums. With zero imbalances and sums $(2,2)$ its counting polynomial in the **ordinary** size is $Z^4+64Z^6+Z^8$. Call these blocks central. All other blocks have at most 36 choices. To see this, for prescribed imbalance $\delta$ put $b_\delta(e)=\binom2{e+\delta}\binom2e$, with invalid indices giving zero. The count is

$$
 \sum_e b_{\delta_0}(e)b_{\delta_1}(u-e)b_{\delta_2}(v-e).
$$

If a child is imbalanced, its weight is at most two and the other two factors have sum of products at most 18 by Cauchy–Schwarz. If only the parent is imbalanced, it has at most two consecutive choices of weight at most two, and each child's two consecutive entries have squared sum at most 17. This gives at most 34. For zero imbalances and $(u,v)\ne(2,2)$ the earlier Hölder bound gives at most $\sqrt{66\cdot20}<37$.

There are at most $4\cdot6^{r-1}$ upper selections since the total weight at a node of given imbalance is at most six. Those leaving fewer than $r/4$ central blocks give at most

$$
 4\cdot6^{r-1}66^{r/4}36^{3r/4}
$$

choices in all. This is exponentially smaller than $C_d$ because $6^4\cdot66\cdot36^3<256^4$ while $C_d\ge4^{2^d-1}=256^r/4$.

For every other upper selection, normalize the size polynomial by its value at one. On $Z=\exp(i\theta)$ a central factor has modulus $1-(4/66)\sin^2\theta$, and every other normalized factor has modulus at most one. Thus any coefficient has absolute value bounded by the average of $\exp(-r\sin^2\theta/66)$ on a period, which is $O(r^{-1/2})$ by $\sin\theta\ge2\theta/\pi$ on $[0,\pi/2]$ and symmetry. Summing against the unnormalized populations and applying the norm-fibre maximum gives $O(C_d/\sqrt{s})$.

Finally fix all inverse-pair occupancies. Let $p$ count the singleton pairs. Within the $2^p$ possible orientations, any two with the same two exact values at $1,-1$ differ in at least four bits. Flipping a chosen point $z$ to its inverse multiplies these values by $-z^{-1}$ and $z^{-1}$ respectively. Thus the number of flips must be even, and two flips would require mutually inverse points from different pairs. Puncturing one bit gives binary minimum distance at least three, so disjoint radius-one balls imply at most $2^{p-1}/p$ orientations when $p\ge1$. This supplies another factor $O(1/s)$ when $p\ge N/8$, where $N=2^d-1$.

For fewer singleton pairs, at most $N/8$ four-root nodes contain any singleton. At fixed imbalance each such node permits at most four selections with a singleton and each other node at most two. Including the top pair, the total is at most

$$
 4\sum_{j\le N/8}\binom Nj4^j 2^{N-j}
 \ \le\ 4\cdot8^{N/8}(2+4/8)^N.
$$

The last inequality weights the binomial expansion by $(1/8)^j$. Since $8^{1/8}(2+4/8)<4$, these selections are exponentially negligible. This completes the restricted upper estimate.

## An improvement at a finite field size

At $s=256$, $d=6$, $v=6$ the coefficient $[Z^{64}]P_6(6;Z)$ is
$50{,}251{,}813{,}285{,}194{,}757{,}064{,}044{,}684{,}985{,}929{,}247{,}802$.
Take $p=4753\cdot2^{232}+1$. The direct modular check $3^{(p-1)/2}\equiv-1\bmod p$ proves primality. Indeed for every prime divisor $r$ the order of $3$ modulo $r$ is divisible by $2^{232}$, forcing $r>\sqrt p$. The field supports $n=2^{30}$.

| Quantity | Exact value |
|---|---:|
| Largest reserved product class on the coarser quotient of order 128 | 90,680,420,711,626,756,050,821,069,655,843,939 |
| $B=\lfloor p/2^{128}\rfloor$ | 96,402,292,846,156,389,525,021,285,362,434,048 |
| Guaranteed list on the order-256 quotient after dividing by 512 | 98,148,072,822,646,009,890,712,275,363,143,063 |

Both constructions target the same agreement count. The first entry counts all 65-subsets of the nonzero residues modulo 128 of a given sum, maximized over that sum. This is the [reserved product construction](surveys/2026-11-28-structured-profile.md). The last entry clears the budget. At length $2^{30}$ the first failure is therefore **at most $124\cdot 2^{22}+1=520{,}093{,}697$ errors**, improving the [uniform bound for fields below $2^{255}$](sponsor-regime-ceilings.md) on this particular prime. The new count also proves failure by $125$ errors at length 256 over this prime. The numerical comparison leaves the [two named primes and BLS12-381 intervals](full-prize-review.md) unchanged.

To reproduce the arithmetic run

~~~sh
python3 scripts/probes/sponsor_ceilings/simultaneous_poles.py
~~~

It computes the coefficient, the exact coarser census, the primality check and the entropy interval. It checks the moment estimates through six levels, enumerates the two-level size polynomials and exhausts the formal norm signatures at orders eight and sixteen. At quotient order 32 it enumerates the central and next path sums, verifies both signs and the constant coefficient for each selection, then constructs 78 distinct words with exactly 39 agreements on 64 sites in each of three fields. Those checks illustrate the general argument. The large-field list count uses the integer recurrence.
