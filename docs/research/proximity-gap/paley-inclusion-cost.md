# A variational estimate for the Paley cut tail

This written estimate applies to **unequal** sides, to arbitrarily small positive probabilities, and to events of probability zero. It records an explicit change of threshold. It assumes no continuity of the minimum and no lower bound on the number of extremizers.

Use an odd field of order $q$, $P(x,y)=\chi(x-y)$, and the real weighted cut $C$ from [the seed argument](paley-seed-catalogue.md). Fix $0<\epsilon\le1/4$, and set
$$
 q^\epsilon\le M,N\le 2q^{1/4},\qquad
 d=q^{-\epsilon/200},\quad \tau=d^2,\quad \xi=q^{-\epsilon/300}.
$$
Let $A,B$ be uniform disjoint sets of cardinalities $M,N$ and put $R=-\log\Pr[C(A,B)\ge d]$. All logarithms are natural.

For $a>0$ define $J(a)$ by minimizing over label inclusion probabilities $u_x,v_x\ge0$ and signs $f_x,g_x\in\{-1,1\}$.
$$
 \begin{split}
 J(a)&=\min (\Phi_M(u)+\Phi_N(v)),\qquad
 \Phi_M(u)=\sum_x u_x\log^+(qu_x/M),\\
 u_x+v_x&\le1,\qquad \sum u_x\le M,\qquad \sum v_x\le N,\\
 &\sum_{x,y} u_xv_y f_xg_y P(x,y)\ge a d MN.                       \tag{1}
 \end{split}
$$
Here $\log^+ t=\max(0,\log t)$ for $t>0$, with zero summands at zero. Use $+\infty$ for an infeasible minimum or for $R$ at probability zero. A finite minimum is attained by compactness.

**Theorem.** Uniformly in these sizes as $q\to\infty$,
$$
 (1-O_\epsilon(1/\log q)) J(1-\xi)
 \ \le\ R\ \le\
 (1+O_\epsilon(1/\log q)) J(1+\xi).                               \tag{2}
$$

The variables in (1) are independent of the sample. The constraint $u_x+v_x\le1$ is essential for directly sampling a disjoint pair, even though the two marginal distributions can overlap. The required uniform power saving remains open for this optimization.

## Small response supports

For $\|w\|_1\le1,\|w\|_2\le n^{-1/2}$, the moment estimate (4) in [the sharp-tail proof](paley-sharp-tail.md) with $r=\lceil1/\epsilon\rceil$ gives
$$
 |\{x:|\sum_y w_yP(x,y)|\ge\tau\}|\le q^{11/20}\qquad(n\ge q^\epsilon).
$$
It holds in both directions. For an integral cut use the signed seeds from the cited catalogue at error $\tau$. A seed of $\lceil8\tau^{-2}\log(2q)\rceil$ labels gives a threshold set at $2\tau$ containing all true responses of magnitude at least $3\tau$, and contained in the displayed set. The total log number of pairs of thresholds is $O(\tau^{-2}\log^2 q)$.

For a pair of sets satisfying the event, choose maximizing signs and restrict the rows to such a threshold set for the response to the column signs divided by $N$. Next restrict the columns using the response to the retained row signs divided by $M$. The signed sum on the remaining $s,t$ labels is at least $(d-6\tau)MN$, so $s\ge dM/2$, $t\ge dN/2$. The same two restrictions on a feasible pair in (1) can be made with the true threshold $\tau$, using $w_y=v_yg_y/N$ and then the restricted $u_xf_x/M$. Indeed $\sum v_y^2\le N$ and $\sum u_x^2\le M$. The sum then drops by at most $2\tau MN$, the constraints remain valid with $a$ reduced by $2\tau/d$, and the cost cannot increase.

For distributions supported on at most $q^{11/20}$ labels and masses $s=\sum u_x\ge dM/3$, $t=\sum v_y\ge dN/3$, each cost is bounded below by $0.4$ times its mass times $\log q$. Indeed, writing $\mu=u/s$, Shannon entropy gives
$$
 \Phi_M(u)=s(\log(qs/M)-H(\mu))+E,\qquad
                 0\le E\le M q^{-9/20}/e .                         \tag{3}
$$
Each dropped negative term has magnitude at most $M/(eq)$. Use $H(\mu)\le(11/20)\log q$.

## Counting ordered witnesses gives the left inequality

Assume the event is possible. For each fixed pair of seed sets and lengths $s,t$, let $W$ count ordered disjoint signed tuples with the preceding surviving sum. Each coordinate includes its sign. The event probability is at most the sum over such records of
$$
                    \binom Ms\binom Nt W/(q)_{s+t}.                 \tag{4}
$$
These are position choices inside a uniform ordered draw. The log number of records, excluding the tuples themselves, is $O(\tau^{-2}\log^2 q)=o(d\min(M,N))$.

Fix a record with $W>0$ and draw its tuples uniformly. Write $X_i,Y_j$ for their signed coordinates. They are exchangeable within each side. Put $k=\lceil q^{\epsilon/8}\rceil$. For large $q$, $k<t$ and
$$
 \sum_{j=0}^{k-1} I(X_1;Y_{j+1}\mid Y_1,\dots,Y_j)\le\log(2q).
$$
Fix a minimizing $j$, and let $Z=(Y_1,\dots,Y_j)$. By the relative entropy calculation in §2 of the sharp-tail proof, the expected total variation between the remaining conditional pair law and the product of its conditional marginals is at most $\sqrt{\log(2q)/k}$. Thus the distance is at most $q^{-\epsilon/32}$ except on histories of vanishing probability. Also, except with probability at most $(2q)^{-k}$, the number of tuples in the conditional fibre is at least $W(2q)^{-2k}$, since there are at most $(2q)^k$ histories. Choose a history satisfying both properties.

Write $\mu,\nu$ for the conditional laws of the unsigned labels of $X_1,Y_{j+1}$ and set $u=s\mu$, $v=(t-j)\nu$. By conditional exchangeability these are the probabilities that each label occurs in the corresponding remaining tuple. Hence $u_x+v_x\le1$ by disjointness. The product of the signed marginals gives the bilinear form of $u,v$ with conditional expected signs in $[-1,1]$. Rounding both vectors to signs by maximizing coordinatewise can only increase the sum. Each tuple lost at most $sj$ upon dropping its first $j$ columns, so this signed product witnesses at least
$$
 (d-6\tau)MN-sj-2stq^{-\epsilon/32}\ge(1-\xi)dMN.
$$
Here $6\tau/d=o(\xi)$, $k/N=o(d\xi)$ and $q^{-\epsilon/32}=o(d\xi)$. In particular the masses satisfy (3).

The conditional fibre is uniform, so subadditivity gives
$$
 \log W\le 2k\log(2q)+sH(\mu)+(t-j)H(\nu)+(s+t)\log 2.
$$
Combining with $\log\binom Ms\le s(1+\log(M/s))$ and $\log(q)_{s+t}=(s+t)\log q+o(1)$ in (4) yields an upper bound on its logarithm of
$$
 -\Phi_M(u)-\Phi_N(v)+O(s+t+k\log q).
$$
Replacing $t$ by $t-j$ in the binomial bound and falling factorial costs at most $O(k\log q)$ by the mean value theorem. Formula (3) absorbs the error as a relative $O_\epsilon(1/\log q)$ loss. The same holds for the record count since $J(1-\xi)\gg d\min(M,N)\log q$ by restriction and (3). This proves the left inequality.

## Sampling independently across labels gives the right inequality

Start with a minimizer for $J(1+\xi)$ if finite. Use the true threshold restrictions and scale both resulting probability vectors by $1-\xi/16$. The objective is nonincreasing. Denote the resulting vectors again by $u,v$ with masses $s,t$. For large $q$ the signed sum is at least $(1+\xi/2)dMN$ since $\tau/d=o(\xi)$. Thus both masses exceed the lower bounds in (3), and $s\le(1-\xi/16)M$, $t\le(1-\xi/16)N$.

At each label independently choose row, column or unused with probabilities $u_x,v_x,1-u_x-v_x$. Because $P(x,x)=0$, the signed sum on the selected sets has expectation equal to the bilinear sum in (1) at the scaled vectors. Its variance is $O(MN(M+N))$. To see this, disjoint index pairs have zero covariance. For terms with the same row the joint probability sums to at most $st^2$, and likewise $s^2t$ for a common column, with identical pairs costing at most $st$. Terms with a row equal to the other column cannot occur simultaneously. For the products of marginal probabilities the common-row and common-column sums have the same upper bounds and the mixed overlaps cost at most $2st\sum_x u_xv_x\le2st\min(s,t)$.

By Chebyshev the signed sum therefore reaches $dMN$ with probability $1-o(1)$, since $\xi^2d^2\min(M,N)\to\infty$. The realized lengths $s',t'$ are within $\xi/32$ in relative error of their means with probability $1-o(1)$ by the same inequality. In particular they fit inside $M,N$.

Write $\mathcal H$ for the sum of the entropies of the three-state choices. The negative logarithm of the realized sampling probability is a sum of independent variables with mean $\mathcal H$ and variance $O((s+t)\log^2 q)$. For a selected-state probability $x\ge q^{-3}$ use $x\log^2(1/x)\le9x\log^2 q$, and below $q^{-3}$ sum the bound $9q^{-3}\log^2 q$ over at most $2q$ terms. For the unused state use $x\log^2(1/x)\ll1-x$. Another Chebyshev estimate gives information at least $\mathcal H-(s+t)$ with probability $1-o(1)$. Consequently at least $\tfrac12\exp(\mathcal H-s-t)$ distinct pairs satisfy all the requirements.

For each such pair require that these be the exact labels of $A,B$ in the union of the two probability supports. This makes the events for different pairs disjoint, even when their lengths differ. After requiring inclusion, the remaining sample avoids this union with probability at least $1-O((M+N)q^{-9/20})=1-o(1)$. Thus the probability for each pair is at least
$$
 (1-o(1))\frac{(M)_{s'}(N)_{t'}}{(q)_{s'+t'}}
 \ge \exp\big(-s\log(q/M)-t\log(q/N)-O(s+t)\big).
$$
We used $(M)_i\ge(M/e)^i$, from the average log of the largest $i$ integers through $M$, and $\xi\log q=o(1)$. Pad by zero weights to retain the event. Finally $\mathcal H\ge-\sum u_x\log u_x-\sum v_y\log v_y$. Combining the count and the probability bounds gives
$$
 R\le\Phi_M(u)+\Phi_N(v)+O(s+t)
   \le (1+O_\epsilon(1/\log q))J(1+\xi)
$$
by (3), as claimed.

## The exact benchmark for the missing power

For prime $q$, the full Paley conjecture from [the rare-tail criterion](paley-rare-tail.md) is equivalent to the following condition. For every $0<\epsilon\le1/4$, with $M=N=\lceil q^\epsilon\rceil$, there is $\eta>0$ such that $J(1)\ge q^\eta M\sqrt d$ for all sufficiently large primes.

Indeed $J(1)\le J(1+\xi)$, and the rare-tail criterion plus the right inequality in (2) only gives necessity directly for $J(1+\xi)$. To handle $J(1)$ itself, restrict any feasible pair at true responses as above. Then $st\ge (1-o(1))dM^2$ and both $s,t\ge dM/2$. Under the conjecture the normalized weighted mean is $O(q^{-\kappa})$ for some $\kappa>0$. To justify this, each law $u/s$ is a convex combination of uniform sets of size $\lfloor s\rfloor$ by the atom bound in §4 of the sharp-tail proof. The same holds for $v/t$. Uniform signed cuts on these sets save a power by separating the signs and splitting overlaps by independent red-blue coloring. Tiny pieces, say below $q^{\epsilon/3}$ on one side, cost a power trivially since both original sizes exceed $q^{\epsilon/2}$. Thus $st\gg q^\kappa dM^2$ and (3) gives the required cost lower bound. Conversely, any failure of Paley yields disjoint rectangles of absolute bias $\rho=q^{-o(1)}$ on polynomial sides. As in the rare-tail criterion, for sufficiently small fixed $\epsilon$ take uniform $\lceil M\sqrt{d/\rho}\rceil$-subsets preserving this bias. Their indicators are feasible at $a=1$ with cost $q^{o(1)} M\sqrt d$. No continuity of $J$ has been used.

## What a bounded leading constant forces

The following consequences give a two-sided description by ordinary set sizes and cut bias, up to a narrow boundary in the available sizes. Here $M=N=L=\lceil q^\epsilon\rceil$, $s_0=L\sqrt d$, $b=\epsilon-\epsilon/400$ and $c=1-\epsilon/400$. For a size $i$ write $\alpha_i=\log_q i$. Assume a sequence with $R/(s_0\log q)$ bounded. Then there exist two ordinary sets $U,V$ of sizes $i,j$ with
$$
 b-o(1)\le \alpha_i,\alpha_j\le1/2+o(1),\qquad
 \rho=C(U,V)\gg1,\qquad
 2\sqrt{\frac{(c-\alpha_i)(c-\alpha_j)}{\rho}}
          \le \frac{R}{s_0\log q}+o(1).                           \tag{5}
$$
The sets can overlap. Conversely, given such sets of positive bias bounded away from zero and sizes with $i/s_0,j/s_0\to\infty$, the opposite inequality holds up to $o(1)$. Thus one may use rectangular witnesses of different sizes even for a balanced tail. The extra growth in the converse is explicit. It permits the optimal split of the two masses without exceeding the label capacities.

**Extraction.** Take a minimizer for $J(1-\xi)$, apply the first true-response restriction, and use (2) and (3). The sum of masses is $O(s_0)$ and their product at least $(1-o(1))s_0^2$, so each is comparable to $s_0$. Repeat the true-response restriction, now dividing by the current masses before the round and using threshold $1/\log q$. The loss is at most twice the product divided by $\log q$, and (4) of the sharp-tail proof with $r=\lceil3/\epsilon\rceil$ bounds the new support sizes by $q^{1/2+o(1)}$. The cost cannot increase. Call the final masses $s,t$.

Sort the positive row law $\mu=u/s$ in decreasing order. With a terminal zero appended, give the prefix of length $i$ probability $w_i=i(\mu_i-\mu_{i+1})$. The mixture of the uniform prefix laws is exactly $\mu$. The expected log size obeys
$$
 H(\mu)-\log\left(\sum_{i=1}^q\frac1i\right)
       \le \sum_i w_i\log i\le H(\mu).
$$
Indeed comparison with the probability law proportional to $1/i$ gives $H(\mu)\le\sum\mu_i\log i+\log\sum 1/i$ by nonnegativity of relative entropy. Each label in a prefix has index at most the prefix length. The upper bound follows by concavity. Prefixes shorter than $s_0/\log q$ have probability $O(1/\log q)$ since $\max\mu_i\le1/s$.

Use an independent column mixture. The expected cut of the two prefixes is at least $(1-o(1))s_0^2/(st)$ by keeping the signs from (1). Discard the short prefixes, losing $o(1)$. On the other hand,
$$
 \mathbb E(c-\alpha_i)\le\Phi_M(u)/(s\log q)+o(1)
$$
by (3) and $s\asymp s_0$, and similarly for columns. All the size costs are positive and bounded away from zero. Independence lets us multiply their expectations. Comparing the expectation of the cut with this product gives some pair outside the discarded range with
$$
 \frac{C(U,V)}{(c-\alpha_i)(c-\alpha_j)}
 \ge (1-o(1))\frac{(s_0\log q)^2}{\Phi_M(u)\Phi_N(v)}.
$$
By AM–GM and (2) this proves (5).

**Converse.** Use the constant row and column inclusion probabilities $s/i,t/j$ on the sets with
$$
 s=(1+\xi)s_0\sqrt{\frac{c-\alpha_j}{\rho(c-\alpha_i)}},
 \qquad
 t=(1+\xi)s_0\sqrt{\frac{c-\alpha_i}{\rho(c-\alpha_j)}}.
$$
They are $o(1)$, so even on overlaps their sum is at most one. Both masses are $O(s_0)=o(L)$, and with maximizing signs the bilinear sum is $(1+\xi)^2s_0^2$. This is feasible for $J(1+\xi)$. Substitution in the right side of (2) proves the converse. All vanishing errors above are uniform with fixed $\epsilon$, a fixed bound on the rate in the extraction, and in the converse a fixed positive lower bound for $\rho$, the stated upper size exponents and sufficiently large $i/s_0,j/s_0$.

For example, if the rate is at most $\lambda+\Delta+o(1)$ for fixed $\Delta\ge0$ and $\lambda=2c-1$, then (5) forces
$$
 \rho\ge \frac{\lambda^2}{(\lambda+\Delta)^2}-o(1),\qquad
 \min(\alpha_i,\alpha_j)\ge\frac12-\Delta-\frac{\Delta^2}{2\lambda}-o(1).
$$
This quantifies the transition away from the near-perfect case, where near-perfect signs can be removed as in the sharp-tail proof. It does not address unbounded rates by the constant-bias argument. The variational estimate (2) itself still holds there.

## Exact finite replay

Run `python3 -B scripts/probes/probe_paley_inclusion_cost.py`. The replay checks 359 three-state means and variance bounds, 718 prefix decompositions and entropy inequalities, 448 conditional fibres of ordered signed witnesses, and 1,092 exact exclusive-padding probabilities. It uses integer products and rational arithmetic. These checks address the finite identities, with no claim to formalize the asymptotic proof.
