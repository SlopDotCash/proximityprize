# A joint bound for a split character sum and Paley energy on its roots

Can a complete character sum measure what happens on its zero rows? Those rows have no contribution to the sum itself. Yet they appear in the budget for **half** the corresponding signed sum. Dividing by two in the prime field gives an ordinary small integer off the roots and a residue near half the prime at the roots. Off the roots, parity recovers the product of all the signs. This lets us bound the complete product and the energy of the original sum on the roots simultaneously.

## Statement

For an odd prime $p$ put $I=\mathbb F_p\cup\{\infty\}$ and take the [symmetric projective matrix](paley-integral-rs.md#an-orthogonal-integer-basis) $C$. For an even number $k\ge4$ of distinct columns $X\subset I$ let $J=-X$ be their zero rows, with $-\infty=\infty$. Define
$$
 \begin{aligned}
 \Phi &=\sum_{t\in I}\prod_{u\in X}C(t,u),\qquad
 U_t=\sum_{u\in X}w_u C(t,u),\quad w_u\in\{1,-1\},\\
 E(w)&=\sum_{t\in J}U_t^2,\qquad
 \Delta=\max_w E(w)-k(k-1).
 \end{aligned}
$$
Here $\Delta\ge0$ since the mean energy under independent signs is $k(k-1)$. Then
$$
 \boxed{\qquad \Phi^2+\frac{(k-2)(k-3)}{k}\Delta
                   \ \le\ (k-2)^2(p+1-k).\qquad}                         \tag{1}
$$
In particular $|\Phi|\le(k-2)\sqrt{p+1-k}$. For $X$ containing infinity, $\Phi$ is the ordinary character sum of a monic split squarefree polynomial of degree $k-1$. Otherwise it is one plus the character sum for degree $k$. Thus the inequality gives a refinement of the usual square-root bound $(k-2)\sqrt p$ in this prime-field split case. The proof below uses the [periodic staircase](paley-periodic-staircase.md), without a character estimate as input. The [existing general-degree Lean estimate](../../../ArkLib/Research/ProximityGap/Frontier/HyperellipticStepanov.lean) also applies to polynomials with nonsplit factors and extension fields and has a different constant.

**Sharp joint example.** At $p=17$ take $X=(\infty,0,1,2,5,14)$ in this order. The twelve exterior products are all positive. For the submatrix on $J\times X$, the column Gram matrix is $5\,\mathrm{Id}+4P$ where $P$ exchanges $(\infty,1),(0,2),(5,14)$. Thus $\max E=54$ by taking all positive signs, and $\Delta=24$. Equation (1) becomes $144+2\cdot24=16\cdot12$. This excludes any uniform increase of the coefficient by replacing $k-3$ with $k-c$ for a constant $c<3$.

## A family of odd thresholds

Let $m$ be positive and odd with $m\le p-k+2$, and put $r=(m+1)/2$. For $t\notin J$ write
$$
 s_t=(-1)^{r+U_t/2}=(-1)^{r+k/2}\left(\prod_{u\in X} w_u\right)\prod_{u\in X}C(t,u).
$$
The second equality counts the number of negative terms. We prove
$$
 E(w)+\sum_{t\notin J}\big(U_t^2-(m+s_t)^2\big)_+
       +2m(-1)^{r+k/2}\left(\prod w_u\right)\Phi
       \ \le\ (k-2)(p+m^2)+k .                                         \tag{2}
$$

Let $x$ be the centered lift of $U/2\bmod p$, an extended Reed–Solomon word since $2$ is invertible. If $k=p+1$ then $m=1$, $E=pk$ by orthogonality and (2) is equality. Otherwise $k\le p-1$. Off $J$ we have $x_t=U_t/2$ as integers. On $J$, $U_t$ is odd and $|U_t|\le k-1$, so
$$
         |x_t|=(p-|U_t|)/2\ge(p-k+1)/2\ge r-1 .
$$
This supplies the nonvanishing condition in (3) of the [periodic theorem](paley-periodic-staircase.md#statement). The local charge there is $(R_t^2-x_t^2)_+$, where $R_t$ is the largest integer at most $r$ of the same parity as $x_t$. That charge vanishes on $J$, even at equality $|x_t|=r-1$. Off $J$, $2R_t=m+s_t$. Thus four times the total charge satisfies
$$
           \sum_{t\notin J}\big((m+s_t)^2-U_t^2\big)_+
                          \le(p-1)(m^2-1).
$$
For $m=1$ each summand is zero directly by parity, so the use of the periodic theorem requires only its stated range $r\ge2$. Now use $z_+=z+(-z)_+$, $\sum_{t\notin J}U_t^2=pk-E(w)$ and $\sum_{t\notin J}s_t=(-1)^{r+k/2}(\prod w_u)\Phi$. Expanding gives (2).

Dropping the nonnegative tail gives a quadratic inequality which also holds for **negative** odd $m$ with $|m|\le p-k+2$. Replacing $m$ by $-m$ changes the parity of $r$, leaving $m(-1)^r$ unchanged.

## Why both neighboring thresholds matter

Put $T=|\Phi|$, $b=k-2$, $\lambda=T/b$, and choose a maximizing assignment of signs. The two consecutive odd integers enclosing $\lambda$ can be taken in $[-(p-k+2),p-k+2]$. Indeed $0\le T\le p+1-k$ and $p+1-k$ is even. One may take $2\lfloor(\lambda+1)/2\rfloor-1$ and the next odd integer. The two signs $(-1)^{r+k/2}$ are opposite. Choose the threshold $m_0$ for which $(-1)^{r+k/2}(\prod w_u)\Phi=T$, choosing either when $T=0$. Let $m_1$ be the other threshold and set $a=|bm_0-T|$. Then $0\le a\le2b$ and $|bm_1-T|=2b-a$.

At $m_1$ flip one of the maximizing signs uniformly at random. The product changes sign. At each root row the signed sum changes from $U$ to $U-2w_u C(t,u)$. Summing its new square over all $k$ flips gives $(k-4)U^2+4(k-1)$ because one column vanishes. Hence the average energy after a flip is $k(k-1)+(1-4/k)\Delta$. Complete the squares in (2) at $m_0$ and in its flip average at $m_1$. The two bounds are
$$
 \begin{aligned}
 T^2+b\Delta &\le b^2(p-k)+a^2,\\
 T^2+b(1-4/k)\Delta &\le b^2(p-k)+(2b-a)^2.
 \end{aligned}
$$
If $a\le b$, the first suffices for (1). Otherwise take one quarter of the first and three quarters of the second. The threshold error becomes
$$
                \frac{a^2+3(2b-a)^2}{4}=b^2+(a-b)(a-2b)\le b^2 .
$$
This proves (1).

## Verification and scope

The [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/PaleyBranchEnergy.lean) checks the expansion of the charge into (2), the single-flip identity and the optimization of the two inequalities. The module takes the corresponding input inequalities as hypotheses. The periodic multiplicity argument and its application to the character values are written proofs. The [integer verifier](../../../scripts/probes/probe_paley_branch_energy.py) checks the sharp example, 403,816 signings on 1,901 choices of sites and 1,109,120 inequalities including the tail.

~~~sh
python3.12 -B scripts/probes/probe_paley_branch_energy.py
~~~

The energy of every signing on the roots is at most $k(k-1)^2$ even for an arbitrary sign matrix with these zeros. If $k^2=o(p)$, the entire energy term in (1) is $o(k^2p)$. The joint estimate limits this energy most strongly when the complete product approaches its maximum. The [Paley discrepancy criterion](paley-integral-rs.md#a-formulation-with-no-character-sums) needs a saving even when the product sum is small.
