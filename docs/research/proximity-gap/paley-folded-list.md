# Paley row sums as exact scalar Reed–Solomon lists

The [one-sided reduction](paley-one-sided.md) asks for a single row below a threshold inside each small set. The [grand list work](punctured-product-lists.md) counts lists at $k+1$ agreements by the locators of their supports. These fit together if the received polynomial varies on a line of degree $k+1$. The coefficient of $X^k$ selects the sum of the roots. A gap between two bands of evaluation sites then makes a single replacement the only way to meet that constraint.

This realizes an entire Paley row, with all its labels, in a **scalar** list at exactly $k+1$ hits. Every listed message also supplies a support on which the folded word has a polynomial explanation while the two input words have no joint explanation. A power saving for the resulting family of lists remains open.

## The line and its list

Let $p$ be an odd prime and $n,u$ positive integers such that $(13n+12)u<p$. Set $k=4u$, $c=12u$. Start with any $D\subseteq[1,2u]$, where the intervals here consist of integers. Pad $D$ to a set $R$ of size $k$ by taking the first $k-|D|$ integers starting at $2u+1$. Thus $R\subseteq[1,6u]$. Put $s_R=\sum_{z\in R}z$.

For each $n$-set $W\subseteq[1,u]$ use the grid
$$
        G_W=R\cup\{0\}\cup(c+W).
$$
All labels are distinct residues. The code consists of evaluations of polynomials of degree below $k$. The received word is the evaluation of
$$
 P_x(X)=X^{k+1}-(s_R+c-x)X^k,\qquad x\in[1,u].
$$
This is one fixed pair $P_0,X^k$ folded with scalar $x$. At least $k+1$ hits means Hamming distance at most $n$ on this grid.

**Exact list.** The messages with at least $k+1$ hits are in bijection with
$$
                         \{y\in W:x+y\in D\}.                         \tag{1}
$$
For each such $y$ the message and its full agreement set are
$$
 T_{x,y}=(R\setminus\{x+y\})\cup\{0,c+y\},\qquad
 f_{x,y}=P_x-\prod_{z\in T_{x,y}}(X-z).
$$

**Proof.** The polynomial $P_x-f$ is monic of degree $k+1$. It cannot have more than $k+1$ roots, and on attaining that many it is the product of the corresponding linear factors. Its degree-$k$ coefficient forces
$$
                         \sum_{z\in T} z=s_R+c-x\pmod p.
$$
Conversely this condition suffices, since subtracting the product cancels both top coefficients. Evaluation on the grid is injective for degree below $k$.

Let $S=R\setminus T$, $J=\{y\in W:c+y\in T\}$ and $b=\mathbf1_{0\in T}$. Then $|S|+1=|J|+b$ and
$$
           \sum_{s\in S}s+c=\sum_{y\in J}(c+y)+x\pmod p.              \tag{2}
$$
Both sides lie below $p$ because $|S|\le|J|\le n$. Thus (2) is an integer equality. If $J$ is empty the left side is at least $c>x$. If $|J|\ge2$, the right side is greater than $12u|J|$, whereas the left side is at most $6u|J|+12u\le12u|J|$. Hence $J=\{y\}$. We must have $S=\{x+y\}$ and $b=1$. Since $x+y\le2u$, padding supplies no solutions. Each $y$ in (1) gives the displayed support and distinct $y$ give different supports. This proves the list formula.

On any such support no polynomial of degree below $k$ agrees with $X^k$ at all $k+1$ sites. Hence a joint explanation of $P_0,X^k$ there is impossible. This is a witness for the support version of the MCA event. Counting bad **scalars** alone loses the multiplicity in (1).

## Consequence for the conjecture

Take $D$ to be the nonzero squares in $[1,2u]$ modulo $p$. With $L_W(x)$ the list size,
$$
                   2L_W(x)-n=\sum_{y\in W}\chi(x+y).                  \tag{3}
$$
For arbitrarily small fixed $0<\beta<1/4$ set $n=\lceil p^\beta\rceil$, $u=2\lfloor p/(64n)\rfloor$. For all large primes the size conditions above hold. The unrestricted quadratic Paley discrepancy conjecture is equivalent to the following statement for arbitrarily small such $\beta$ and some $\gamma=\gamma(\beta)>0$:
$$
          \forall W\subseteq[1,u],\ |W|=n,\quad
          \exists x\in W,\quad L_W(x)\le \tfrac n2(1+p^{-\gamma}).     \tag{4}
$$
Indeed (4) and (3) give the [one-sided test](paley-one-sided.md) with $N=u/2$ and no excluded extensions. Its discrepancy error is $O(p^{-\gamma}+1/n+n/\sqrt p+n^2/M)$ at minimum set size $M$. For any desired $\epsilon>0$ take $2\beta<\epsilon$. The converse follows by averaging over $W$ and applying discrepancy to $W,-W$.

The [root product bound](paley-root-products.md) allows the test to discard high-multiplicity product values by a prime-field incidence estimate.

The [transversal version](paley-transversal-lists.md) allows one marker in each of a prescribed collection of intervals and only requires a small probability of success, uniformly over the available subdomains.

## Which part of the prize argument is missing?

An individual list of size $\ell>0$ in this construction has exactly $k-1$ common agreement sites for each pair of distinct members. Indeed two different markers remove two distinct roots and both include zero. If $p_z$ is the fraction of its messages agreeing at $z$, then
$$
             \sum_z p_z=k+1,\qquad
             \sum_z p_z^2=k-1+\frac{2}{\ell}.
$$
Thus the pairwise bound in the [hit-frequency argument](hit-miss-contact.md) is attained, for every choice of the initial set $D$. Taking $D=[1,2u]$ supplies a comparison family with every list size equal to $n$. The two top coefficients, root counting and pairwise agreement inequalities are all exact there too. A proof of (4) has to distinguish quadratic residues from such general choices of roots.

There is a fixed-grid version at rate $1/2$ using interleaving. Use the $8u$ sites
$$
             \{0\}\cup[1,7u-1]\cup(c+[1,u]).
$$
Keep $P_x$ as the first received component. For each inactive site outside $G_W$ add a component equal to one there and zero elsewhere, independent of $x$. Any $k+1$ joint hits containing that site would force its component polynomial to vanish on the other $k$ sites, an impossibility. On $k+1$ active hits all extra component polynomials must be zero. This preserves the exact list count and the direction obstruction. These grids are injective. The [maximum at $k+1$ hits on dyadic cosets](punctured-product-lists.md) concerns a different domain and a maximum over centers. It gives no bound of the size in (4) for the prescribed centers.

## Verification

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFoldedList.lean) checks the support criterion, the integer deduction from (2), the classification for a specified support split into retained roots, selected markers and an optional zero, and impossibility of a degree-below-$k$ direction. With this parametrization of supports, `list_count` counts distinct polynomials and `paley_row` proves (3) when membership in $R$ on $[1,2u]$ agrees with being a square. The choice of the padded set, the identification of grid subsets with these parameters, the interleaved version and the asymptotic transfer are written deductions.

The [finite verifier](../../../scripts/probes/probe_paley_folded_list.py) enumerates every nonempty $W\subseteq[1,u]$ at $(p,u)=(79,2),(157,3),(257,4),(389,5)$. It considers 164,545 possible supports, constructs the polynomials for all 352 listed messages in the selected challenge range and checks agreement sets, pair intersections and 242 row counts.
