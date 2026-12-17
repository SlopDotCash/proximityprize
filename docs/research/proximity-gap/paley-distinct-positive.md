# A one-sided test on distinct rows

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDistinctPositive.lean)
proves both finite implications below. The uniform power saving is open.

For row and column sets $A,B$ of sizes $m,n$, write $K(a,t)=\chi(a-t)$
and $S=\sum_{A\times B}K$. For integral $T$ let $Q(T)$ count ordered
quadruples of pairwise distinct rows for which
$$
 C(a,b,c,d)=\sum_{t\in B}K(a,t)K(b,t)K(c,t)K(d,t)>T.
$$
All terms use the original columns, including any zeros. Only positive
correlations are tested when $T\ge0$.

* `paley_forward` proves that for $1\le k\le m^2$, if
  $kQ(\lfloor n/k\rfloor)\le m^4$ then $k S^4\le34(mn)^4$.
* `paley_converse` proves that for $k\ge1$, if the count inequality fails,
  some $U\subseteq A,V\subseteq B$ of sizes at least $m/2,n/2$ satisfy
  $6k^2|S(U,V)|>mn$.

Thus a single threshold with $k=\lfloor p^\eta\rfloor$ for any sufficiently
small fixed $\eta>0$ at each given size exponent $\epsilon>0$ suffices. Conversely,
a discrepancy saving $p^{-\delta}$ for size exponent $\epsilon/2$ would give
the count bound for size exponent $\epsilon$ once $6k^2\le p^\delta$ and
$p^{\epsilon/2}\ge2$. This asymptotic interpretation follows on paper.

## Finite estimates

The [four-row transfer](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFourRowTransfer.lean)
squares each correlation. The [quartic trace moment](../../../ArkLib/Research/ProximityGap/Frontier/PaleyQuarticTraceMoment.lean)
uses the complete shift set. Here `signed` sums the unsquared correlations
over the prescribed rectangle. For a fixed column let $W$ be its sum and
$N$ the number of nonzeros. Successively erasing sampled labels gives the
ordered fourth moment
$$
 D=W^4-(6N-8)W^2+3N^2-6N.
$$
For $N\ge1$,
$2D+30N^2-W^4=(W^2-6N+8)^2+84N-64\ge0$.
The empty support case is immediate. Two applications of Cauchy–Schwarz
and the bound $C\le n$ on exceptional tuples give `forward` for $T\ge0$,
$$
 S^4\le n^3[2(Tm^4+(n-T)Q(T))+30nm^2].
$$
The repeat cost after normalization is $30/m^2$.

For `converse`, suppose every half-size-or-larger cut has absolute sum
at most $H$. Fix $a,b,c$ and select precisely those remaining rows $d$
passing the test. On this selected set every dense column cut costs at
most $2H$ by taking a row complement if necessary. The ternary weight
$K(a,t)K(b,t)K(c,t)$ is the difference of two indicators. Replacing
small indicators by one minus their complements costs at most three
dense tests, since two constant terms cancel. Each selected row contributes
at least $T+1$. Summing over triples gives
$(T+1)Q(T)\le6m^3H$. No distributional assumption is made on the selected rows.

A missing arithmetic estimate must control how often the same sparse $B$
gives positive bias on these split quartics. Cancellation after completing
the columns can coexist with large bias on $B$.

## What completing one variable gives

[The budget calculation](../../../ArkLib/Research/ProximityGap/Frontier/PaleyDistinctBudget.lean)
uses an odd prime. Fix a triple, and let $S$ be any set of successful
fourth rows of size $s$. Its total response against the triple sign is
at least $(T+1)s$. Squaring, applying Cauchy–Schwarz on the original
columns, then adding all remaining squares gives
$(T+1)^2s^2\le n(ps-s^2)$ by the exact second moment. Hence
$$
 ((T+1)^2+n)Q(T)\le m^3np.
$$
This is unconditional. For $m(n+1)\le p$ even the crude substitute
$Q=m^4$ satisfies this numerical inequality at every $0\le T<n$.
The completion therefore cannot address the sparse range by itself.
