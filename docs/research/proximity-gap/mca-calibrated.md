# How much can another parameter save in the two-pole transfer?

This written result treats calibrated patches. It rules out mixing complete phases and shows that sites giving a free hit to every label for a fixed mask cannot lower the total incidence requirement. It does not prove a new uniform MCA failure threshold.

At length $n=2^{30}=256m$, dimension $k=128m$, $m=2^{22}$, let $p$ be any prime in $[2^{254},2^{256})$ supporting the smooth domain. Normalize to the subgroup and use $Y=X^m$ with quotient generator $z$ of order 256. For an integer label budget $2^{126}\le B<2^{128}$ and desired gain 21, the following are a necessary lower bound and a sufficient lower bound, respectively, on the sum $P$ of the two derivative-palette sizes for the family defined below.

| Budget | Necessary $P$ | Sufficient $P$ |
|---|---:|---:|
| Full arithmetic cap $2^{128}-1$ | 1703722406706740315611569108025344 | 1703728905916739082469030919208966 |
| Actual budget at $65497\cdot2^{240}+1$ | 1702708533814565589166426725285889 | 1702715029156931452704988374564051 |

The first row is a conservative arithmetic target. Use $B=\lfloor p/2^{128}\rfloor$ for the actual field. The relative gap at the cap is below $4\cdot10^{-6}$. The sufficient side is the ordinary disjoint-shift argument. The necessary side even permits both rows on the ordinary sites to vary jointly, arbitrary values on the poles and individual choices of hit sets there.

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/McaCalibrated.lean)
proves the polynomial quotient comparison and the incidence deduction
from the stated bounds. The calibration, lattice estimates and derivative
multiplicity argument remain written steps.

## Patches and the calibration hypothesis

Call the fibres at $Y=1,-1$ the poles and that at $z^{32}$ the padding fibre. The other 253 fibres are ordinary. Use the inverse-pair tree with root 64 and children $b=j/2,c=128-j/2$ at even $j$. Take all masks $T$ of 131 roots among the pairs $\{z^j,z^{-j}\}$, $1\le j\le127$, satisfying the following conditions.

* The root is a singleton, both children at each fork have equal occupancy, and each path sum is seven.
* $z^{32}\notin T$. Put $Z$ equal to any $m-1$ points over $z^{32}$ and $H$ their monic locator.
* Writing $d_j=+1,-1$ for the two singleton choices and zero otherwise, fix one admissible phase $(J\bmod512,K\bmod4)$ with $J=\sum j d_j$ and $K=\sum d_j$. Admissibility means that $J$ is even and $K$ odd. Every mask satisfies these parities since the odd-indexed nodes are paired siblings and the only unpaired node is the singleton root. The calibration below realizes all 512 such phases.

Let $D(Y)=Y(Y^2-1)$, $L_T$ the monic locator of $T$ and $R=L_A$ for a reference mask. By the path and phase identity in [the derivative construction](mca-pole-derivative.md), all three values of $L_T$ at $0,1,-1$ are fixed. Conversely within these occupancy conditions these three values determine the phase. To see this, first take $w=\exp(\pi\mathrm i/256)$ and quotient generator $w^2$ over the complex numbers. The two nonzero anchor values have fixed magnitude factors and phase factors $(-1)^{131} w^J$ and $(-\mathrm i)^K w^J$, respectively at $-1$ and $1$. Here $\mathrm i=w^{128}$. Clear denominators when taking ratios for two masks. The resulting integral polynomial identities in $w$ hold modulo $X^{256}+1$, irreducible by translation and Eisenstein at two. Since $2^{30}\mid p-1$, the chosen $z$ has a square root $w_p$ of order 512 in the field. Specialize $w\mapsto w_p$. Both anchor values remain nonzero and $w_p^{128}$ has order four. Equality gives first $J$ modulo 512, then $K$ modulo four. Put
$$
 f_T=(R-L_T)/D,\qquad q_T(X)=H(X) f_T(X^m),\qquad
 P=|\{f_T(1)\}|+|\{f_T(-1)\}|.
$$

A patch is $Z$ together with all fibres over $T$. A calibrated pair of rows is one whose two components each admit degree-below-$k$ representatives on the patches of the calibration masks below. This holds if every patch admits two distinct scalar folds there, and is automatic for the ordinary derivative-transfer center. Only the designated masks need this assumption. All further folds are unrestricted. For the bad labels we require the support to consist of one patch and at least $g$ sites on the two pole fibres, with no simultaneous explanation on that support. No assumption on any finite-field coincidences is made.

## Calibration and a forced degree comparison

Here is the anchor construction of [the anchor comparison](mca-characteristic.md), §2, used over every such prime. Start with singletons. At each of 100 and 108 empty both children and double all four grandchildren. Prescribe $-32$ and signs $1,-2,-3,4,-5,6,\ldots,-23,24$. The 90 other signs can complete any admissible phase. Call this mask $A$. Separately flip $1,2,3,4$ or $1,2,5,6$ for two more masks. The three pairwise intersections each have 127 ordinary fibres and are different. Next flip $1,2,j,j+1$ from $A$ for odd $7\le j\le23$. This covers both signs on 1 through 24. Flip each free singleton separately correcting phase on those 24 indices. Finally replace each of the two modifications in turn by a modification at 116, taking both common signs on the newly released empty pair, keeping $-32$ and correcting on the seed. All additional masks introduce at most two new fibres each and together they cover all 253 ordinary fibres. The replay checks the attainable phase states, path sizes and released indices.

For any component of the pair, the differences of its three anchor representatives are multiples of the corresponding $q_I-q_J$. Both vanish on $127m+(m-1)=k-1$ common points, and $q_I-q_J$ is nonzero of degree at most $k-1$. Since the three intersection sets differ, two such differences are independent, so the three scalar multiples coincide. Thus on the anchors the representatives are $F+v q_T$ for a common polynomial pair $F$ of degree below $k$ and a common constant vector $v$. Each successive patch has at least 128 already covered ordinary fibres, so interpolation forces the same formula there. Consequently the rows are $F$ on $Z$ and
$$
                  F+vH R(Y)/D(Y)
$$
on every ordinary fibre.

Write $\ell=(1,\lambda)$ for a label. Suppose **any** polynomial $Q$ of degree below $k$ represents that fold on 131 full ordinary fibres $T'$, even without a calibration or phase assumption on $T'$. Then
$$
           \ell(v) H R(Y)-D(Y)(Q-\ell(F))
$$
is divisible by $L_{T'}(Y)$. Its quotient has degree below $m$ in $X$. The term involving $Q-\ell(F)$ has degree below $131m$, and both locators are monic in $Y$. Hence the leading $m$ coefficients determine that quotient to be exactly $\ell(v)H$. For $\ell(v)\ne0$, coprimality of $H$ and $D(Y)$ forces all three values of $L_{T'}$ to match $R$. In the tree family this forbids switching phase. It also forces the approximant to be $\ell(F)+\ell(v)q_{T'}$. If $v\ne0$ there is at most one exceptional scalar. The degree comparison applies directly even if the two rows were selected using many parameters.

If $v=0$ every fold is forced to equal $\ell(F)$. A bad label needs at least one pole site where the two received rows differ from $F$ and their difference is killed by $\ell$. There are at most $2m$ such labels. Below assume $v\ne0$. We count the possible exceptional scalar at the same time as the other labels.

### Changing the pair of poles or the multiplier

Two such calibrated families cannot even use different opposite pole pairs or multiplier zeros for the same rows, unless both ordinary centers are global polynomial pairs. Indeed rotate each quotient chart back to the original $Y$, making its denominator $D_j=Y(Y^2-a_j^2)$, locator $R_j$ monic and multiplier $H_j$ monic, absorbing constants in $v_j$. The two rational centers agree on at least $250m$ sites, since each chart omits just three fibres. Clearing both denominators gives degree at most $135m-1$, so they agree identically. If one $v_j$ is nonzero its center has genuine poles at $Y=\pm a_j$, forcing the other vector to be nonzero and the same denominator. Compare the top $m$ coefficients after clearing this common denominator. They give $v_1 H_1=v_2 H_2$, hence the two vectors and multipliers agree separately by monicity. Now $R_1,R_2$ have the same three values modulo the common denominator, since $H_1$ is coprime to it. Thus a change of chart supplies no independent second parameter. This comparison does not claim that different path targets with the same three field values are impossible.

## A uniform upper bound on a derivative fibre

We bound the number of masks with any one prescribed value at one pole by
$$
                  A_0=517872369698230728791.                  \tag{1}
$$
At the positive pole, fixing the evaluation fixes $\sum d_j C_j$ for $C_j=(1+z^j)/(1-z^j)$ by logarithmic differentiation. At the negative pole use $d^*_{128-j}=d_j$, which exchanges siblings and preserves the root. More precisely, writing $S(d)=\sum d_j C_j$, termwise differentiation gives
$$
 2L'_T(1)/L_T(1)=131+S(d),\qquad 2L'_T(-1)/L_T(-1)=-131+S(d^*).
$$
For the second identity replace each root $a$ by $-a^{-1}$ and use $1/(1+a^{-1})=1-1/(1+a)$. Since $D'(1)=D'(-1)=2$ and $L_T(\pm1)$ are fixed and nonzero, each evaluation $f_T(\pm1)$ is a fixed affine function of the corresponding sum with nonzero slope. The exclusion moves to 96, in the same top block. Under this exchange $J^*=128K-J$ and $K^*=K$, so $J^*\equiv J\pmod4$.

Fix all occupancies and, for each odd sibling pair $b,c$, the sum $d_b+d_c$. We show that a prescribed derivative determines **all remaining signs**. For two such sign choices set $e_j=(d_j-d'_j)/2$ in $\{-1,0,1\}$. For odd siblings $e_b=-e_c$, so their contribution to the half-difference is $2e_b C_{2b}$. Take $Z_0=w^4$ of order 128, reducing to $z^2$ by the same specialization as above, and set
$$
 c_i=(1+Z_0^i)/(1-Z_0^i),\qquad 1\le i\le63.
$$
Our half-difference is the reduction of $\alpha=\sum_i a_i c_i$, where $a_i=e_{2i}+2e_i$ for odd $i$, and $a_i=e_{2i}$ for even $i$. Thus $|a_i|\le3$ on odd indices and at most one elsewhere.

Use the integral power basis modulo $Z_0^{64}+1$. For $h=\mathrm{ord}(Z_0^i)$, $c_i=\sum_{t=1}^{h/2-1} Z_0^{it}$. Let $G$ be the Gram matrix of the 63 coefficient rows. The verifier checks by exact positive leading minors that its odd-index principal submatrix is positive definite and so is $\mathrm{diag}(180,260,180,260,\ldots,180)-G$. In particular the squared coefficient norm of $\alpha$ is less than or equal to
$$
             32\cdot9\cdot180+31\cdot260=59900 .
$$
The multiplication matrix of $\alpha$ has signed cyclic shifts of its coefficients as columns. Hadamard gives $|\mathrm{Norm}(\alpha)|\le59900^{32}<2^{508}$. Yet a zero in the field also gives a zero at the inverse root since every $c_i$ changes sign. The two distinct zeros give nullity at least two in the split algebra modulo $p$, so $p^2$ divides the determinant. Hence $\alpha=0$ already over the complex numbers.

Now expand each even $c_i$ into its two children with coefficients $1/2,-1/2$ until reaching odd indices, which are independent by the Gram test. Any nonzero coefficient on an even node is $\pm1$. Choose a shallowest such node and a descendant leaf. Multiplying the leaf equation by the number of leaves below the node makes that node contribute $\pm1$ while all deeper nodes contribute even integers. This is impossible. Only odd indices remain and independence forces each $e_{2i}+2e_i=0$, so both digits vanish separately. This proves uniqueness.

### Charging the two phase parities separately

For a singleton sibling block $b,c=128-b$, its contribution to $J$ modulo four is $b(d_b-d_c)$. This vanishes for even $b$ and for equal signs. It is two for odd $b$ with opposite signs. The root, empty blocks and double blocks all contribute zero. Therefore $J\bmod4$ fixes the parity of the number $a$ of odd singleton blocks with opposite signs. This parity can be read from the stored occupancies and odd-pair sums, since opposite signs give the stored sum zero in a singleton block.

Weight each such opposite block by $t$. The three possible sums at a singleton leaf block then have total weight $2+t$. At every other block the weight is one. Starting from one empty configuration at residual path zero, choose common child occupancy $u=0,1,2$, reduce each remaining path target by $u$, add $2u$ to size, and convolve the child counts with these weights. Forbid occupancy two at the top block. Take six levels, path six and size 130 below the singleton root. For the resulting generating polynomial $W(t)$ the replay gives
$$
 W(1)=1035744739312612976151,\qquad W(-1)=83848481431.
$$
Thus $J\equiv0$ allows at most $(W(1)+W(-1))/2=517872369698230728791$ records, and $J\equiv2$ allows at most $(W(1)-W(-1))/2=517872369614382247360$. The uniqueness argument gives (1) for either pole, even without limiting the number of empty blocks.

## A phase-preserving comparison of the two palettes

Write $P_+,P_-$ for the two summands of $P$. We claim
$$
              P_-\le500P_+,\qquad P_+\le500P_- .                 \tag{2}
$$
The comparison uses all masks in the specified phase. Define an involution on masks as follows. List the singleton sibling blocks with equal signs, omitting the top block $(32,96)$. If the list length is odd, omit its first block in increasing order of the smaller index. Reverse both signs in every remaining block. The list used to define the transformation is invariant under the flips, so applying the rule twice recovers the original mask. It preserves the exclusion and all occupancies. Reversing an equal-sign block changes $J$ by $\pm256$ and $K$ by $\pm4$. There are an even number of flips, so the original phase is preserved.

Let $d'$ be the new signs. At sibling indices the baseline signs $-d^*$ agree with $d$ on opposite signs and on nonsingletons, and reverse both equal signs. Therefore
$$
  \sum_j d'_j C_j=-\sum_j d^*_j C_j+\eta .
$$
There are at most 500 possible corrections $\eta$. The root contributes $2d_{64}C_{64}$ with two choices. The omitted top block contributes zero or $-2(C_{32}+C_{96})$, since the exclusion forces a negative sign at 32 if singly occupied. The optional omitted block contributes zero or $\pm2(C_b+C_{128-b})$ for one of 62 other indices $b$. This gives $2\cdot2\cdot(1+2\cdot62)=500$. The transformation is onto and the two pole evaluations are fixed affine functions of their respective sums with nonzero slopes, proving (2).

## Counting hits which are free for all labels

At a pole $y$ and a site $x$ over it, write $w_x$ for the received pair there minus $F(x)$. A hit needs
$$
                  \ell(w_x-H(x)v f_T(y))=0.
$$
Separate the $r_y$ sites over $y$ for which $w_x$ lies in the span of $v$. At any other site each value $f_T(y)$ can give at most one label, and the exceptional scalar with $\ell(v)=0$ cannot hit. At a site in the span, the exceptional scalar can hit, but every other hit requires $w_x=H(x)v f_T(y)$. This fixes a unique pole value since $H(x)v\ne0$. Such a hit is free in the sense that the equation holds identically in the scalar for that mask.

Choose one marked support per bad label. Each nonexceptional bad label needs a site outside the span, because otherwise $F+v q_T$ gives a joint explanation on the support. At a fixed site in the span count the nonexceptional labels by those additional sites. At most $m$ labels are supplied by the same pole, with one prescribed value, and at most $m A_0$ by the other pole, by (1). Including the exceptional scalar there are at most $T_0=1+m(A_0+1)$ labels using this site. The total incidence bound for more than $B$ labels is therefore
$$
 g(B+1)\le \sum_{y=\pm1}((m-r_y)P_y+r_y T_0)
 \le m\sum_{y=\pm1}\max(P_y,T_0).
$$
If either $P_y\le T_0$, equation (2) makes the last expression at most $501mT_0=4564364044571922870194858718476107776<2^{126}\le B$, a contradiction for any $g\ge1$. Thus both $P_y>T_0$, and a site in the span only decreases the upper bound. In particular
$$
               P\ge \left\lceil g(B+1)/m\right\rceil .
$$

Conversely, for $g=21$, $P>\lfloor B/\lfloor m/g\rfloor\rfloor$ suffices by the two-pole disjoint-shift construction in [the derivative construction](mca-pole-derivative.md), keeping only the required number of values. For $g=21$ use $r=\lfloor m/21\rfloor=199728$ shifts at each pole, leaving 16 unused sites per pole. The verifier checks $(2r-1)\left(\lfloor B/r\rfloor+1\right)^2<2^{254}$ at the full cap, so the translates can be chosen greedily throughout the range. The missing uniform step is to prove enough distinct derivative values, or find a family avoiding this calibration and patch geometry.

Run `python3 -B scripts/probes/probe_mca_calibrated.py` from the repository root. The script uses only integer arithmetic and no project dependencies. This is a written proof with an exact replay.
