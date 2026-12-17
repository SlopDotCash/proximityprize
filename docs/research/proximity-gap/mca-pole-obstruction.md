# A sponsor prime rules out merging opposite values and using the last pole site

At $p=65497\cdot2^{240}+1$ the largest gain of the **131-root external-evaluation transfer specified below** is exactly **20 sites**, even allowing arbitrary received symbols at both poles. Thus field coincidences and cyclic symmetries in this model cannot give a uniform half-rate first-failure ceiling below 520,093,677. This is a written restriction on a construction, not a lower bound for unrestricted MCA. It does not apply to the two-pole derivative method, in which one polynomial can supply many labels.

## The transfer being bounded

Write $m=2^{22}$, $Y=X^m$, $n=256m$, and $k=128m$. Normalize the coset to a subgroup. Use all size-131 masks with one quarter target vector and one phase as in [the exact slot count](mca-quarter-slots.md). Put $D(Y)=Y(Y-1)$ and $f_T=(R-L_T)/D$, with $R$ a fixed reference locator in that family. A fixed monic $H$ of degree $m-1$ has $m-1$ distinct roots above $Y=1$. Fix $z$ outside the order-256 quotient, **allowing zero**. Count distinct labels $-f_T(z)$ with approximant
$$
H(X)\frac{f_T(X^m)-f_T(z)}{X^m-z}.
$$
On ordinary fibres use the received rows $H R(Y)/(D(Y)(Y-z))$ and $H/(Y-z)$. At both poles allow arbitrary values for both rows. The ordinary hits are precisely the $131m$ sites above $T$. Grant all $m-1$ zeros of $H$. Another 21 hits would require at least 20 on the opposite fibre $Y=-1$, and when there are exactly 20 the last site over $Y=1$ must hit.

At either pole $y$, a nonzero-$H$ hit is equivalent to
$$
 f_T(y)=a_x+b_x f_T(z)
$$
for fixed site-dependent coefficients, by multiplying the fold equation by $(y-z)/H(x)$. This allows even more flexibility than the original constant palettes.

## Why the opposite slots cannot merge

Use the existing squared-length floor 25,611 for the 31-coordinate opposite lattice at this prime, reported in [the lattice verification](quotient-escape.md) under Verification. The input is independent of support size. To spell out its use, put $c_j=(1+\zeta^j)/(1-\zeta^j)$. Since $c_{-j}=-c_j$, $c_{128-j}=-1/c_j$ and $c_{64}$ is a fourth root of unity, equal opposite values together with equal positive values imply
$$
\prod_{j=1}^{63}c_j^{d_j-d'_j}\in\mu_{256},
\qquad d_j=x_j-x_{128-j}.
$$
The odd differences are zero by sibling path equality. The remaining 31 exponents have squared length at most $31\cdot16=496$. The cited certificate for the logs of these even-index units modulo $\mu_{256}$ forces equal patterns. A generator change permutes the 31 indices up to signs and reciprocals. Within the same pattern and phase the two signs give opposite nonzero values of $L_T(-1)$, so their affine images $f_T(-1)$ are distinct, by the cyclotomic identity in the slot count. Thus each $f_T(-1)$ fixes one slot. This also rules out a nontrivial cyclic identity valid in every sponsor field.

Choose one witnessing mask for each distinct label. At an opposite site with $b_x=0$, just one slot can hit. A site with $b_x\ne0$ serves at most one label **per slot**, and there are at most $2\cdot 5^{31}$ slots. Discard at most $2m\cdot5^{31}$ labels hitting any such nonconstant opposite site. For the remaining labels write $c$ for the number of constant opposite sites of their slot. The sum of $c$ over distinct slots is at most $m$.

## A varying last-site target still loses many orientations

Fix a complete occupancy vector and the desired phase and sign. Let $s$ be the number of singletons. Inverting one singleton at index $a$ changes the phase and sign by $(128-a,1)$ modulo $(256,2)$. On **any subset** of indices with $u$ free orientations, the number with a prescribed group sum is
$$
2^u/512\ \pm E,\qquad E=827888100757795642 .
$$
Indeed Fourier inversion bounds the error by the nontrivial character sum of $\prod_{j=1}^{127}\max(1,|1+(-1)^t\exp(2\pi\mathrm i kj/256)|)$ divided by 512. The verifier uses the outward-rounded half-angle calculation of `quotient-escape.md`.

I claim that imposing the last-site equation $f_T(1)=a_x+b_x f_T(z)$ leaves at most
$$
\frac{123}{128}\frac{2^s}{512}+96E. \tag{1}
$$
For $s\le75$ this follows by the error estimate alone. For $s\ge76$ select six disjoint blocks of four singletons as follows. Each consists of two different pairs of indices with equal integer sum. Call it active if one pair is entirely inverted and the other entirely uninverted. Exchanging which pair is inverted preserves both phase and sign.

For a block let $P$ be the common product of the two pairs of positive field roots and let $A,B$ be their sums. We have $A\ne B$ by unique factorization and $P\ne1$ since the index sum is between 3 and 253. Write $D_A=1-A+P$ and similarly for $B$. Comparing inversion of the first pair with inversion of the second, the changes in $L'_T/L_T$ at one and zero are
$$
\Delta_1=-2(1-P)(A-B)/(D_A D_B),\qquad
\Delta_0=(P^{-1}-1)(A-B).
$$
These follow by summing the simple fractions $1/(y-\zeta^j)$. In particular both increments are nonzero. Choose the six blocks with **distinct** ratios $\Delta_1/\Delta_0=-2P/(D_A D_B)$. Before the last choice at least 56 singletons remain. Since $\binom{56}{2}>6\cdot251$, some sum has at least seven pairs, necessarily disjoint. Fixing the first pair and varying the second gives at least six distinct ratios because the pair sums in the field are distinct. At most five ratios have been used. This constructs the blocks greedily.

When at least two blocks are active, fix all the other choices and exchange these two independently. At most three of the resulting four masks satisfy the last-site equation. Indeed $f_T(1)$ is affine with nonzero slope in $L'_T(1)/L_T(1)$, and its changes are nonzero and additive. If $z=0$, the same statement holds for $f_T(0)$ using the logarithmic derivative at zero. All four hits would require the same ratio for the two blocks. If $z\ne0$, $f_T(z)$ is affine with nonzero slope in the nonzero product $L_T(z)$. On these four masks that product takes values $v,rv,sv,rsv$. If either multiplier is one, the left side changes on an edge with unchanged right side. Otherwise the mixed difference $v(r-1)(s-1)$ is nonzero while the left mixed difference vanishes. A constant right side is also impossible. Taking the first two active blocks partitions the eligible orientations into such four-element sets.

For $h$ active blocks,
$\mathbf1_{h\ge2}\ge\binom h2-2\binom h3$.
For any specified $j$ blocks, the active event has $2^j$ local orientations, leaving $s-4j$ free. Its population at the required group sum differs from $8^{-j}2^s/512$ by at most $2^j E$. Losing one quarter of the lower bound from this inclusion-exclusion gives the saving
$$
\frac14\left(\binom62/64-2\binom63/512\right)=5/128.
$$
Including the initial Fourier error gives $1+\binom62+4\binom63=96$ error units, proving (1).

## Total budget

At a fixed pattern there are at most $A_0=118747042876$ occupancy vectors. The verifier reuses the quarter recurrence with all three multiplicities set to one. For each half and target pair maximize each coefficient over costs of one parity. A pattern has fixed half-cost parity because each pair sum has the parity of its difference. At the top maximize over both parities, both target pairs and the signed root difference, still extracting size 131. This is an upper bound regardless of compatibility between coefficients.

For each slot with $c=20$ assign weight $\lambda=123/128$. For $c\ge21$ assign one. Discard slots with $c<20$. Equation (1) and the ordinary Fourier estimate bound each retained population by
$\lambda w_s/512+96 A_0 E$, with $w_s$ the unrestricted pattern mass from the slot count. Since $\lambda\le123c/(128\cdot20)$, summing over both signs gives
$$
\sum\lambda w_s\le C-S\tau+\frac{123m}{128\cdot20}\tau
$$
using the constants and positive-part inequality of [the slot count](mca-quarter-slots.md). Therefore the total labels are at most
$$
2m\cdot5^{31}+\lfloor m/20\rfloor\,96 A_0 E+
\left\lfloor\frac{C-S\tau+123m\tau/(128\cdot20)}{512}\right\rfloor.
$$
The exact replay gives **335076784586555631187387318235020847719** labels at most, below the budget **340079867343455605185861918074928627712**. The slot construction attains gain 20 using the ordinary constant assignments. The restriction on labels is independent of nonjointness, so also applies when copying the transfer across any positive width with arbitrary exceptional symbols, by first-coordinate projection.

Run `python3 -B scripts/probes/probe_mca_quarter_slots.py` and `python3 -B scripts/probes/probe_mca_pole_obstruction.py` from the repository root. The second replay checks the occupancy and Fourier bounds, block arithmetic, prime and label comparison. It uses the existing 31-coordinate separation result as a written input, whose separate verifier is `scripts/probes/fourth_order_lists/quotient_escape.py`. Neither replay is an end-to-end Lean proof.

The [two Lean lemmas](../../../ArkLib/Research/ProximityGap/Frontier/McaPoleExchange.lean) verify the additive and multiplicative exchange exclusions. The lattice and population counts remain separate.
