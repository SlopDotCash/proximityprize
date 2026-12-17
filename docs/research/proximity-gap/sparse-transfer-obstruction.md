# A sharp obstruction to improving the transfer by collision and shell counts

This is a construction of **evaluation tables**, without an assertion that their rows are polynomials. It isolates a limitation of the [counting argument](puncture-transfer.md). It neither refutes same-budget transfer for Reed–Solomon codes nor gives an MCA witness. The scalar labels below are the values used by projective evaluation. The construction works over actual 256-bit primes as well as the BLS scalar field. See the [constant checks](../../../scripts/probes/probe_sparse_transfer.py) for the numerical inequalities.

## Statement

Let \(n=2^{30}\), \(P=2^{128}\), \(P^2/4\le q<P^2\) a prime power, \(B=\lfloor q/P\rfloor\), \(B+1\le R\le B+2^{27}\). Let \(D\) be any \(n\) finite abscissas over \(\mathbb F_q\). Write \(k=\rho n\) with \(\rho\in\{1/2,1/4,1/8,1/16\}\), \(d=k-1\). Choose any integer
\[
 k<t\le n(\sqrt\rho-1/500).
\]
Write \(Rt=bn+r\), \(0\le r<n\), and put
\[
 J=(n-r)\binom b2+r\binom{b+1}2,\quad
 N=q+1-n,\quad C=d\binom R2-J,\qquad g=\lfloor C/N\rfloor.
\]
There exist \(R\) rows of field values, each indexed by all \(q+1\) projective abscissas, and a center on \(D\), satisfying the following simultaneously.

1. Each row has exactly \(t\) hits, and each physical column has \(b\) or \(b+1\) hits. Apart from the center block, physical values are all distinct.
2. Each pair of rows coincides at exactly \(d\) projective points. Every external projective column, including infinity, loses exactly \(g\) or \(g+1\) distinct labels, solely by disjoint pairs. At least one loses exactly \(g\). Every physical column loses more. Thus the largest projective evaluation image has size **exactly** \(R-g\). Here \(g\ge10750\).
3. Every nonzero coefficient vector supported on at most 256 rows yields a linear combination with at most \(d\) projective zeros. Unless the coefficients select a single row with coefficient one, that combination has strictly fewer than \(t-1\) hits to the center. The zero combination can also be required to have fewer than \(t-1\) hits.

In particular the family of combinations supported on up to 128 rows has pairwise agreement at most \(d\), exactly \(R\) words at threshold \(t\), and an empty adjacent shell. The same is true of the individual row pencils collectively. Low-order linearity, projective root counts, variance of occupancy, same-center shell counts, and the simultaneous availability of every evaluation point do not suffice to force even **one** additional image label. For instance with \(R=B+1\), every projective image is below budget. Deleting a site before multiplying by a common root cannot enlarge this original list since the adjacent shell is empty.

## Balanced physical hits

At each of the \(n\) physical columns independently choose a uniform subset of rows of size \(b\) or \(b+1\), with the larger size prescribed at \(r\) columns. Write \(p=t/n\). A row has mean hit count \(t\). A fixed pair has expected overlap at most \(np^2\). Indeed summing the probabilities gives
\[
 n\frac{(Rp)^2-Rp+\theta(1-\theta)}{R(R-1)},\qquad \theta=r/n.
\]
The variance correction \(\theta(1-\theta)\le1/4\) is at most \(Rp(1-p)\) in this range.

Set \(D_0=327680\). For a sum of independent indicators a one-sided deviation by \(D_0\) has probability at most \(\exp(-2D_0^2/n)=\exp(-200)\). For completeness, the centered log moment generating function has value and first derivative zero at zero and second derivative at most \(1/4\), being the variance of a tilted indicator. Summing and applying Markov at \(\pm4D_0/n\) proves the bound. The number of row tails and pair upper tails is below \(2^{258}\), so some assignment obeys every bound.

Transfer hits from rows above \(t\) to rows below \(t\), always in a column occupied by the former but not the latter. Such a column exists by the strict ordering of their counts. Each row changes at most \(D_0\) entries, so each resulting pair overlap \(a_{ij}\) satisfies
\[
 a_{ij}\le np^2+3D_0\le d-86000.
\]
Here the smallest gap occurs at \(\sqrt\rho=1/4\) and follows from \(n(1/1000-1/500^2)-3D_0-1>86000\).

## External matchings with exact loss

On the rows form a loopless multigraph containing \(d-a_{ij}\) copies of pair \(ij\). Its edge count is exactly \(C\), since the column degrees were prescribed. Greedily assign one of \(N\) colors to each edge, avoiding the colors of incident edges. This works because \(2Rd<N\). If two color classes differ by at least two in size, their union has an alternating path with one extra edge in the larger color. Interchanging the colors there decreases the sum of squares of class sizes. Iterating gives matchings of sizes \(g\) and \(g+1\).

The following estimates will be useful. We have \(R<2^{129}\), \(R^2<2q\) since \((B+2^{27})^2\le B(B+2^{28}+2^{54})<2BP\), and \(N>q/2\). Thus \(G=g+1\le2^{30}\). Also \(C\ge86000\binom R2>2^{266}\) and \(C/N\ge86000 B(B+1)/(2q)\ge86000B/(2P)\ge10750\), using \(q<(B+1)P\).

We can require that two colors never share two distinct underlying pairs. Suppose color A contains an edge e with a peer f and the same pair of underlying edges occurs together in another color. Exchange e with an edge h of a color Z subject to the following exclusions, where all incidence and co-occurrence tests are before the exchange.

* Exclude A. Exclude every Z containing a vertex of e or an underlying pair that ever occurs with e. These exclusions cost at most \(G+2RdG+d^2G^2\) edge copies as choices of h. Indeed e has at most \(dG\) underlying peers, each in at most \(d\) colors.
* Exclude h incident to any vertex of A or ever paired in a color with any edge of A. This costs at most \(2GRd+d^2G^2\) copies.

The total is below \(2^{191}<C\), so a choice exists. The colors stay matchings with the same sizes. All newly created co-occurrences are fresh and distinct, since h and e never occur together after this switch in A or Z and neither was in the other's color. The sum over unordered pairs of underlying edges of the binomial coefficient of their co-occurrence count taken two at a time strictly decreases. Iterate to termination.

Assign the resulting matchings bijectively to the \(N\) external columns. Each matched pair gets a common value and other rows are singletons. Each physical column uses its prescribed hit block and the remaining singletons. All blocks within a column will have distinct values. The physical loss is at least \(b-1>G\). This proves the exact image assertion independently of how the values are chosen.

## Low-order linear tests and the adjacent shell

For each column independently choose a uniform injection from its blocks into the field. At a physical column the center receives the value of the hit block. Consider coefficients on \(s\le256\) rows, and test their combination either against zero on the projective line or against the center on the physical domain. At each column combine the coefficients inside each block, subtracting one from the center block in the latter test. If all resulting coefficients vanish, the equality is forced. Otherwise expose the values of all but one block of nonzero coefficient. The probability of the remaining linear equation is at most \(1/(q-R)\).

For two or more active rows a physical equality is forced only if all active rows hit, since every nonhit is a singleton. This costs at most \(d-86000\) columns. A projective zero in an external column can be forced only if the matching pairs all active rows internally. For \(s\ge3\) there are at most \((s-1)(s-3)\) such columns when \(s\) is even, and none for odd \(s\). Indeed specify the partner of the first active row and then the partner of the first remaining row. The two prescribed pairs occur together in at most one color. A two-row zero-sum combination has exactly \(d\) zeros by construction and no accidental ones. A two-row combination with nonzero coefficient sum has no forced projective zeros. One active row has no forced zeros and has no forced hits except when it is the original row. The zero combination has no forced hits.

For any fixed test the probability of at least \(M=20000\) accidental equalities is at most
\[
 \binom{q+1}M(q-R)^{-M}\le 2^M/M!.
\]
There are at most \(2\cdot256(Rq)^{256}\) tests, counting the zero vector by padding coefficient lists. The union bound is below one since \(M!>2^{130000}\) by the last 10000 factors. Finally \(255\cdot253+20000<86000\), proving all requirements.

## Scope and quantitative consequences

At the first still-possible safe agreement counts from the four smooth endpoints, the exact losses for \(R=B+1\) are below. The upper control is an integer for evaluating the formula, with no primality claim.

| Rate | t | BLS scalar field | upper control \(q=2^{256}-1\) |
|---|---:|---:|---:|
| 1/2 | 553648132 | 56921738 | 125698045 |
| 1/4 | 281018368 | 44126960 | 97443839 |
| 1/8 | 146800640 | 25845526 | 57073663 |
| 1/16 | 73400320 | 14058860 | 31045631 |

For each entry the loss stays exactly the same upon replacing \(R\) by \(B+g\) or \(B+g+1\). Thus in these cases the direct projective transfer criterion using all physical shared hits is sharp for these abstract tests right up to the last possible list member. Conversely, for actual RS lists the usual collision upper bound gives same-point list safety at allowance **g** for each applicable field, because \(B+g+1\) rows force at least \(B+1\) labels. In particular the BLS unpunctured quarter-rate allowance here is one smaller than the simpler multiplier estimate with \(c=97443840\).

The construction leaves out the single global condition that values lie on degree-bounded polynomials with prescribed abscissas. It does not guarantee Vandermonde checks, closure of the whole linear span under the degree bound, a full MDS coset distribution, or identities involving the actual abscissas. Those are genuine additional inputs that could defeat this obstruction. No claim concerns all possible received pairs for MCA.

## Additional tests involving the abscissas

Even some polynomially weighted row relations can be imposed on the same tables. For every \(0\le l\le31\), take homogeneous binary forms \(A_i\) of degree \(l\), at most eight of them nonzero. Evaluate at the representatives \((x,1)\) and \((1,0)\) of projective points. Simultaneously require the following.

* Unless all forms are zero, \(\sum A_i f_i\) has at most \(d+l\) projective zeros.
* For every nonzero homogeneous form \(H\) of the same degree, \(\sum A_i f_i=H y\) has fewer than \(t-1\) physical solutions, except when it simply selects an original row with multiplier \(H\). This test counts even the solutions at zeros of \(H\).

Indeed at most \(8l\) columns lose an active coefficient. On the remaining columns the previous forced-count argument applies to supports of three or more rows. For two rows the only new issue is a projective zero on a matched pair. If \(A_1+A_2\ne0\) this occurs forcibly at at most \(l\) points in addition to the exceptional columns. If the sum is identically zero, the expression is a multiple of the pair difference, giving at most \(d+l\) zeros directly. For one row the center equality can be forced on the hit block at at most \(l\) points unless \(A_1=H\). With zero rows and nonzero \(H\), only the zeros of \(H\) can force the center equality.

There are at most \(2\cdot32 R^8 q^{9\cdot32}\) additional tests by padding the eight slots and including a possible denominator. The same accidental-equality estimate covers these simultaneously with the constant tests. This strengthens the obstruction to tests with low-degree multipliers and rational combinations of small pencils. It still does not impose the full interpolation identities of Reed–Solomon codewords.
