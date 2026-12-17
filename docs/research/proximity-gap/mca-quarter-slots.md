# Exact sign cost of the 131-root pole transfer with four independent path targets

At the full half-rate MCA budget the minimum for the counting test below is **207,737 individual sign slots**. This saves one slot relative to doubling 103,869 patterns. The maximum guaranteed number of additional agreements remains 20. A 21st agreement has room for only 199,728 slots. This is a written obstruction and a small constructive refinement, with an exact Python verifier. It does not lower the uniform first-failure ceiling of 520,093,677.

## Scope

Use the normalized order-256 quotient from [the pole construction](mca-pole.md), with fibre size $m=2^{22}$. A mask $T$ picks 131 distinct exponents in $1,\ldots,255$ excluding 128. The inverse pair indexed by $j$ contains $j,256-j$. Its occupancy $x_j$ has multiplicities $W=(1,2,1)$. The tree has root 64 and children $j/2,128-j/2$ at every even index. On the four subtrees rooted two levels below the root, allow **independent arbitrary integer targets** in $0,\ldots,14$. Each target specifies the occupancy total of every full root-to-leaf path in its quarter, including the first two levels. Fix this vector once.

A pattern $s$ records all ordered left-minus-right occupancy differences. A slot is $(s,e)$ for either parity $e$ of the number of selected exponents greater than 128. Choose a single phase $b=\frac12\sum_{i\in T}i\pmod{256}$ and arbitrary slots. The sum is even because summing the path totals weights internal occupancies by even numbers, counts odd-index occupancies once and gives 16 times the sum of the four targets. Distinct slots are charged separately even if their field values coincide. There is no restriction on pattern cost. The test asks for at least $2^{128}+256$ masks. In fact 207,736 slots fail even to reach $2^{128}-1$.

To see why the slots suffice, write $L_T(Y)=\prod_{i\in T}(Y-\zeta^i)$. For $\zeta=\exp(2\pi i/256)$, the positive magnitudes $u_j=|1-\zeta^j|$ satisfy $u_j=u_{j/2}u_{128-j/2}$ at every fork. Thus the path targets fix the positive-anchor magnitude. Negation exchanges siblings while preserving the root pair, so the pattern fixes the changes in path totals and hence the negative-anchor magnitude. In the factors $1-\zeta^a$ and $-1-\zeta^a$, extract $-2\mathrm i\exp(\pi\mathrm i a/256)$ and $-2\exp(\pi\mathrm i a/256)$ respectively, leaving the sine and cosine at $\pi a/256$. Only the cosine may be negative, with sign counted by $e$. Hence fixed $b$ fixes $L_T(0),L_T(1)$ and each slot fixes $L_T(-1)$. The equalities specialize to every element of order 256 by divisibility of the integral polynomial differences by $X^{128}+1$, irreducible by Eisenstein after translation by one. No converse is needed.

## A bound for every phase

Let $w_s$ count all masks of pattern $s$ before either phase restriction. Put
$$
\tau=592024764603655293827104550654328832,\qquad S=207736.
$$
For every quarter vector the verifier proves
$$
S\tau+2\sum_s(w_s-\tau)_+\le
C=174224081937298547096149948462764817541384.
$$
Indeed $C$ is twice the mass of the 103,868 heaviest constant-seven patterns. A selection of $s_0$ slots has sum of its corresponding $w_s$ (with repetitions) at most $C+(s_0-S)\tau$.

As in [the signed Fourier count](marked-child-fourier.md), take the unnormalized Fourier transform of each pattern histogram on $\mathbb Z/256\times\mathbb Z/2$. Summing absolute values over all patterns and all nontrivial characters costs at most
$$
E=46485208623413763453662333682629630.
$$
For a fixed occupancy vector, switching the orientation of a singleton increments $(b,e)$ by $(128-j,1)$. At frequency $(k,t)$ let $r$ be the distance of $k(128-j)+128t$ to $256\mathbb Z$. The resulting two-term magnitude is $2\cos(\pi r/256)\le 2(1-r^2/128^2)$ by the chord bound on sine on $[0,\pi/4]$. Empty and double occupancies have weight one. Triangle inequality allows summing these products over all occupancy vectors, dropping size 131. In each quarter multiply the two child entries at the same residual height and sum over the node occupancy with its weight. Above the quarters take the maximum of each child table independently and multiply by the sum of the node weights. This covers every target vector and every prefix occupancy. The verifier uses denominator $(128^2)^{127}$ and rounds the total up once.

By Fourier inversion a single phase and any $s_0$ slots have at most
$$
\left\lfloor\frac{C+(s_0-S)\tau+2E}{512}\right\rfloor
$$
masks, since a pattern occurs in at most two slots. For $s_0=S$ this is 340281591616632410007181358959828482032. For $s_0=\lfloor m/21\rfloor$ it is 331021954282753363927166801847250620144. These bounds permit the slots to be selected after the phase.

## Sharpness

Constant target seven and total absolute difference at most four give 103,777 patterns above $\tau$ and 256 equal to $\tau$. Choose all the former and 91 of the latter with both signs. Their total ordinary mass is $C/2$. From one further pattern of weight $\tau$, keep the larger of its two signs separately for each phase. Summing over phases gives at least $(C+\tau)/2$, so some phase has at least $(C+\tau)/512>2^{128}+256$ masks in $S+1$ slots. Indeed $C+\tau-512(2^{128}+256)=102098542657458195976562250147473672$.

The usual pole transfer uses $f_T=(R-L_T)/(Y(Y-1))$ of degree at most 128, an external evaluation to separate the labels, and $m-1$ common zeros over one. The negative fibre assigns 20 sites per slot. The transfer can use the actual palette of 207,737 entries directly, or pad it to $2N$ with $N=103869$. The count above meets the hypotheses of the transfer in [the pole construction](mca-pole.md) for every $q<2^{256}$ admitting the grid, on every coset and at every positive width. There are $m-20(S+1)=39564$ unused sites in that fibre. Coincidences between slots in a specific field, targets varying within a quarter, derivative labels and other constructions remain outside this obstruction.

## Checking the positive-part sum

Run `python3 -B scripts/probes/probe_mca_quarter_slots.py` from the repository root. No project files or external packages are read.

For a subtree with $d$ edges down to the leaves, store counts by prefix total $r$ including the node itself and by selected size strictly below it. Only $0\le r\le 2(7-d)$ is needed. At $d=1$ both leaves must have occupancy $a=\mathrm{target}-r$, contributing $W_a^2$ at size $2a$ if feasible. At higher forks fix difference $j$ and sum over $a-b=j$. Multiply child entries at $r+a,r+b$, add $a+b$ to the sum of their sizes and weight by $W_a W_b$. At the root also sum over root occupancy $r$ with weight $W_r$ and extract size 131. When both target subtrees coincide, simultaneous child exchange and sign reversal of the fork difference preserves this table. Use a factor two except for zero difference and equal child costs, in which case the ordered child pair is enumerated directly.

Cost means the sum of absolute differences. A half has 15 variable forks and 16 forced zero differences. Its cost-$u$ pattern count is at most the coefficient of $X^u$ in $(1+2X+2X^2)^{15}$. Thus the root cases $-2\le j\le2$, $0\le u,v\le30$ are exhaustive. With fixed total cost, maximizing each coefficient independently over possible fork differences and child cost splits gives an upper bound by nonnegativity. Where convenient the code maximizes over exact tables instead, giving a tighter bound. The same reasoning permits maxima over all targets or costs. A case whose upper score is at most $\tau$ contributes zero excess.

First bound three arbitrary quarters by their coefficientwise maxima and allow the fourth target to range from 0 through 14. Sibling exchanges in the rooted tree act transitively on quarters and preserve the mass distribution, so only targets 3 through 12 can occur in a vector with nonzero excess. Up to exchanges this leaves 1,540 profiles. For each profile bound the positive part in every remaining root case by the excess of its upper score times the two cost multiplicities. If their sum is too large, replace the largest contributions with exact sums, subdividing each half by its own fork data and pruning again before enumerating the remaining exact tables. Stop only when the upper bound is at most $C$. The largest reported upper bound apart from constant seven is 173977707860913281064925120695921415302432. The construction check independently sums the exact tables through cost four.
