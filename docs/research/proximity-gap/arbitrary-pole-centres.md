# Arbitrary received words for simple pole locators

At the BLS scalar prime the **first overflow is 524,287,870 errors** in the union of the three models below, optimizing over one model and one fixed presentation at a time. Every received symbol is free. In particular a center may sacrifice ordinary support hits to gain agreements elsewhere. This is a written proof with an [arithmetic verifier](../../../scripts/probes/probe_arbitrary_pole_centres.py). The unrestricted list threshold remains open.

Normalize the smooth grid to $\mu_n$, and put
$$
 h=2^{22},\quad n=256h,\quad k=128h,\quad
 B=\lfloor p_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485.
$$
Write $Y=X^h$, $D(Y)=Y(Y-1)$ and fix $F,H,R$ with $\deg F<k$, $H\ne0$, $\deg R\le s$. Count distinct messages
$$
 f_T=F+H\frac{R(Y)-L_T(Y)}{D(Y)},\qquad L_T(Y)=\prod_{a\in T}(Y-a),
 \qquad D\mid R-L_T .
$$
Here $T$ has $s$ distinct elements of $\mu_{256}$. Ordinary roots exclude $1,-1$. For a generator $\zeta$ use the [inverse-pair tree](pole-palette.md#the-locator-constraints) on nodes $1\le j\le127$, with occupancy $x_j=|T\cap\{\zeta^j,\zeta^{-j}\}|$. Its root is 64 and the children of $2j$ are $j,128-j$. A constant target $a$ means that all root-to-leaf sums are $a$.

| Size | Degree constraint | Allowed supports in one presentation |
|---:|---|---|
| 129 | $\deg H<2h$ | Ordinary, one fixed constant target |
| 130 | $\deg H<h$ | Ordinary, one fixed constant target |
| 130 | $\deg H<h$ | All simple supports excluding 1 when $R$ is an ordinary size-130 locator of target seven |

At $131h+131=549453955$ hits the count in each case is at most
$$
 154092469502010095427022271992516993020<B.
$$
At $131h+130$ hits the [pole palette construction](pole-palette.md#exact-counting) exceeds $B$ in the last model. The verifier rechecks the 15,981-vector count and $\lfloor h/(2\cdot15981)\rfloor=131$. The argument also applies to these presentations over extensions by packing a positive finite number of rows using a transcendental, keeping the same scalar locators and budget. Scalar examples embed by zero padding. The [earlier result for a prescribed ordinary center](quotient-escape.md#residuals-and-profile-rigidity) also allows repeated residual roots. Here the upper bound concerns simple locators and does not pool different presentations.

## Ordinary values away from the support

For $s=129,130,131$, a fixed constant target, ordinary $y$ and $v\ne0$, at most
$$
 U=107\cdot10^{29}
$$
ordinary supports have $L_T(y)=v$. At size 129 and target five we can use $U_5=3\cdot10^{30}$. The same bounds hold for $L_T'(y)=v$ among supports **containing** $y$. These estimates do not require prescribed values at zero and one.

Let $A_j$ be column $j$ of the [chord matrix](../../../scripts/probes/probe_mu128_unit_ellipsoid.py) at order 256, and $P$ its columns 1 through 127. The rows of $P$ record the paths. The [BLS profile exclusion](quotient-escape.md#residuals-and-profile-rigidity) says that a nonzero integral vector $u$ in the odd chord logarithm kernel modulo $(p-1)/256$ satisfies $u^\top(PP^\top)^{-1}u>135$. Relabel by an odd power to write $y=\zeta^r$, $r=2^q$, $0\le q\le6$. Such relabelling permutes the tree and its leaves, preserving the exclusion by the corresponding row and column permutations.

Fix an occupancy mask. At each singleton node there are two orientations. A flip at $j$ contributes up to sign
$$
 B_r(j)=A_{r-j}-A_{r+j}
$$
with indices modulo 256, by factoring $y$ out of each chord. In the derivative case delete the fixed factor $Y-y$ before evaluation, since $L_T'(y)$ is the product of the remaining chords. Keep only independent columns for which neither index is 0 or 128. Freeze all other bits. For two assignments with equal nonzero value and differing in $d$ kept bits, the profile difference $u$ is nonzero and lies in the logarithm kernel. The shifted indicator difference has squared norm $2d$. Folding indices into inverse pairs increases this by at most a factor two, and $P^\top(PP^\top)^{-1}P$ is an orthogonal projection. Hence $135<4d$, giving distance at least 34. On $l\le63$ kept bits, $t$ such assignments satisfy $34t(t-1)/2\le lt^2/4$ by counting unequal pairs in each bit. Thus $t\le\lfloor68/(68-l)\rfloor$.

### Choosing the independent columns

Let $m$ count sibling pairs with at least one singleton, plus the root if singleton. Let $b$ count pairs with two singletons. Start with one available singleton per pair and the singleton root, leaving $b$ other bits. There are at most 64 selected bits.

For level $j$ (the two-adic valuation of a node) take the first $64/2^j$ coordinates of a column and subtract the reversed second half from the first half. The verifier checks the following facts modulo 101, with column equalities checked over the integers.

* For $j<q$ the contrasts agree on siblings, have full rank on one representative per pair of level $j$, and kill higher levels.
* For $q<6$ contrast $q$ has full rank on one representative per higher-level pair and the root, again agreeing on siblings. It kills level $q$.

Thus a relation can involve only level $q$. For $1\le q\le5$ freeze the selected bit of the special pair $r,128-r$ if present. Complete the other pairs at this level to one choice each, including dummy choices at pairs without a singleton. For each choice pattern the verifier computes the rank deficiency on the first $32/2^q$ coordinates modulo 101. This upper bounds the actual loss, also for any subset of the columns. The counts are

| $256/2^q$ | Deficiency 0 | Deficiency 1 | Deficiency 2 |
|---:|---:|---:|---:|
| 128 | 29296 | 3424 | 48 |
| 64 | 124 | 4 | 0 |
| 32 | 8 | 0 | 0 |
| 16 | 2 | 0 | 0 |
| 8 | 1 | 0 | 0 |

Choose uniformly when both or neither siblings are available. At a fixed size, target, $m,b$, independent swaps of the two sibling subtrees preserve the mask set and act transitively on the completed choices. Therefore averaging over masks and choices gives the uniform frequencies in this table. Each choice already gives an upper bound on its own mask.

At $q=0$ sibling leaves have equal occupancy. Use the smaller representative of each singleton pair. These columns outside the special pair have full rank by the direct test. In the special pair a singleton at 1 is forced to avoid $y$, and its sibling bit is among the $b$ frozen bits. At $q=6$ the singleton root is likewise forced if present. For the derivative case the forced orientation instead includes $y$. Double occupancy at its node fixes both choices, and an incompatible mask contributes zero. In either boundary case the active bits number at most 63, with at most $b$ other free bits.

For loss $j=1+\text{deficiency}$ in the table, or $j=0$ in the boundary cases, the bound per mask is consequently
$$
 2^{b+j}\left\lfloor\frac{68}{68-\min(63,\max(0,m-j))}\right\rfloor .
$$
The verifier sums this by joining equal-target subtrees. It tracks size, target, root occupancy and the number of chosen sibling pairs, doubling the weight at each double-singleton pair. The root singleton is counted last. Packing the pair count in base $2^{160}$ is exact since the [mask bound](quotient-escape.md#pole-and-opposite-values) $M=10206486516250019296066673$ gives $M2^{63}<2^{160}$, also on shorter trees by extending with zero levels. It checks the boundary total and each frequency-weighted average against $U$ or $U_5$.

## From changed symbols to population bounds

First use ordinary supports only. At a site with $H(x)\ne0$ over ordinary $y=x^h$ call the symbol changed if it differs from $F(x)+H(x)R(y)/D(y)$. Write $t_y$ for the number changed and $D_c=\sum_y t_y$. Each changed symbol fixes a nonzero $L_T(y)$ for its hits. Let $e_T$ count these hits and $a_T,p_T$ the hits over $-1,1$ respectively with nonzero multiplier. The unchanged ordinary hits and all multiplier zeros give at most $131h-1-\sum_{y\in T}t_y$ hits in either size. Thus
$$
 132+\sum_{y\in T}t_y\le a_T+p_T+e_T,\qquad
 \sum_T e_T\le D_cU,\qquad \sum_T p_T\le C_0=64Mh .
$$
Indeed a pole hit fixes $L_T'(1)$, with at most 64 orientations per mask by the [pole derivative exclusion](quotient-escape.md#pole-and-opposite-values).

An opposite hit fixes the label $L_T(-1)$. Since $L_T(0),L_T(1)$ are fixed, [opposite separation](bls-opposite-separation.md#which-units-must-collide) gives a unique sibling-difference vector per label. Each vector gives at most two labels since negating the roots swaps siblings and the altered path sums are determined. For a vector of population $w$ before the two fixed values, one label has population at most
$$
 w/512+C\epsilon,\qquad C=159868837758,\qquad \epsilon=827888100757795642.
$$
Here $C$ bounds masks per vector over the tested sizes and targets. The [Fourier bound](quotient-escape.md#pole-and-opposite-values) applies unchanged to any subset of the orientation bits, since a fixed orientation contributes only a phase. These arguments use the common path sums, independent of the parity of the support size.

Charge a label $\min(1,a_T/132)$, common to its members. The charges sum to at most $h/132$. Put $J=\lceil h/132\rceil$. The total population is bounded by the sum of the largest $J$ label populations plus
$$
 I(D_c,U)=(D_cU+C_0)/132 .
$$
This follows by summing the uncovered fractions. The verifier uses the [exact histogram](pole-palette.md#exact-counting) through cost five, where cost is the sum of absolute sibling differences, and [upper bounds on the omitted vectors](pole-palette.md#why-the-radius-cutoff-suffices). It duplicates each population for the two signs, filling any remaining slots at the tail bound. Divide the resulting sum by 512, round down and add $JC\epsilon$ to bound the integer sum of the top labels. Write $U_1$ for the analogous bound on a single label using the maximum over all costs.

### Heavy fibers

Call $y$ heavy if $t_y\ge R_0=32768$. Messages meeting a specified heavy fiber, or any of a collection of them, cost in total at most
$$
 (hU_1+D_cU+C_0)/R_0 .
$$
This uses the extra debit on the left of the hit inequality. For the remaining messages use the top-label bound and $I(D_c,U)$.

* At least 46 heavy fibers allow $D_c\le254h$. Among messages avoiding 46 of them each free orientation leaves an unselected ordinary root outside the forbidden set. Thus there are at most $254-s-46$ free bits per mask. Use $JC(2^{254-s-46-9}+\epsilon)$ for the top labels.
* With at most 45 heavy fibers use $D_c\le45h+209R_0$. The unrestricted top labels plus $I(D_c,U)$ suffice except at size 130 and target seven.
* In that remaining case with no heavy fiber, use $D_c\le254R_0$. With one to 45 heavy fibers, select one heavy fiber. Charge those meeting it as above and bound the labels avoiding it by the following calculation.

Set $\tau=1897217860294651519686881360923731712$. With $w'_d$ the population for vector $d$ avoiding one prescribed root, the sum of the top labels is at most
$$
 \frac{J\tau+2\sum_d(w'_d-\tau)_+}{512}+JC\epsilon .
$$
Forbidding a root only decreases populations. The unrestricted tail beyond cost five is below $\tau$, and the verifier checks that the unrestricted excess through cost three already equals that through cost five. It therefore suffices to recompute through cost three. At the forbidden node replace the orientation weights $(1,2,1)$ by $(1,1,0)$ and propagate along its ancestors. Swapping sibling subtrees just permutes vectors and reverses signs of differences, so one node per depth suffices. The maximum doubled excess over the seven depths is $2052091486024250987208707401593346956920$.

## Including the opposite root

In the third model the profile exclusion forces target seven on ordinary supports. A support containing $-1$ adds the pole factor $2=(1-\zeta^{64})(1-\zeta^{-64})$. Increase its ordinary root-node occupancy by two. The effective mask differs from the all-ones mask by squared norm at most $126+9=135$, so [profile rigidity](quotient-escape.md#residuals-and-profile-rigidity) forces effective target seven. Deleting $-1$ leaves size 129 and target five.

Let $a_0$ count nonzero-multiplier opposite sites assigned label zero. An additional message needs at least $132+h-a_0$ pole or changed ordinary hits. The fixed extra factor changes neither the derivative count nor the ordinary-value cap $U_5$, since it is nonzero at ordinary points. Add at most
$$
 (D_cU_5+C_0)/(132+h-a_0).
$$
With at least 46 heavy fibers use denominator 132. Otherwise, if $a_0\ge h/2$, also use denominator 132 but allow only $\lceil h/(2\cdot132)\rceil$ labels for ordinary supports. If $a_0<h/2$, use denominator $h/2$ for the additional messages. The verifier uses $45h+209R_0$ in their numerator even when there are no heavy fibers. The largest resulting integer bound has margin **2,718,119,948,561,001,799,882,534,384,531,465** below $B$.

## Size 131 variants

For simple ordinary supports of size 131 with one constant target, a fixed root sum or inverse-root sum also gives fewer than $B$ choices. Within one mask, the difference of two root sums is a linear combination of $u_j=\zeta^j-\zeta^{-j}$ for $1\le j\le64$. Since $u_{128-j}=u_j$, coefficients have magnitude at most two except at 64 where the bound is one. The verifier excludes nonzero kernel vectors of squared norm at most $63\cdot4+1=253$. Thus the sum determines the net choice in each sibling pair and the root choice, leaving at most $2^b$ orientations. Their total is bounded by the loss-zero mask sum above. Inversion preserves the mask.

Consequently the bound applies when a monic degree-131 reference and the original denominator require the degree-130 coefficient of $R-L_T$ to vanish to fit the message degree. A second pole at zero fixes the inverse-root sum by the logarithmic derivative. A second pole at one fixes the derivative there, and a pole at $-1$ fixes an opposite label. Both single-value counts are below budget. An extra ordinary pole at $y$ with nonzero prescribed $L_T(y)$ uses $U$. A common zero at the extra pole also admits a bound, as follows.

### A common ordinary root at the extra pole

Take a fixed ordinary $b$ and denominator $Y(Y-1)(Y-b)$, with $\deg R\le131$ and $\deg H<h$. Suppose $R(b)=0$, so divisibility forces $b\in T$. Keep the constant target constraint on the original size-131 supports. Cancel $Y-b$ in the message. The remaining locator has 130 ordinary roots, and its value at $b$ is $L_T'(b)\ne0$. Use the rational center after cancellation to define changed sites. Away from $b$ a changed hit fixes a nonzero $L_T(y)$, and over $b$ it fixes $L_T'(b)$. Both cost at most $U$ per site. The opposite and pole labels still fix $L_T(-1)$ and $L_T'(1)$, respectively, by the original divisibility conditions. Use the original size-131 histogram and mask bounds. This avoids any assumption that the remaining 130 roots have constant path sums.

The hit inequality now has the debit $\sum_{y\in T\setminus\{b\}}t_y$. Count heavy fibers only away from $b$. At least 46 of them give the many-heavy bound with $s=131$, since every forbidden root is different from $b$. Otherwise use $D_c\le46h+208R_0$, allowing the whole fiber over $b$. The verifier checks both totals below $B$.

## Reproduction

Run from the repository root with assertions enabled.

    uv run --with python-flint --with fpylll --with cysignals python -B scripts/probes/probe_arbitrary_pole_centres.py

The verifier takes the [existing BLS lattice exclusions](quotient-escape.md#verification) as inputs. For the new root-sum check it uses the [integral kernel basis](../../../scripts/probes/probe_mu128_unit_ellipsoid.py), [checked basis reduction and Gram enclosures](../../../scripts/probes/probe_mu256_joint_transfer.py), then searches the resulting outer ellipsoid over integers. In reverse order the error allowed in the scaled center is the sum of absolute coefficients already fixed, since each off-diagonal rounding error is below one. Subtract only the rounded-down diagonal weight times the squared distance remaining after this allowance. The inverse Gram bounds supply coordinate caps. By symmetry the last nonzero coefficient can be positive. The replay visited 254,886 nodes with no nonzero leaf. The count can vary with basis reduction.
