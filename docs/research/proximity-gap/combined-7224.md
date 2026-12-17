# Half-rate list safety at 722,400,000 agreements

For every injective grid of length $n=2^{30}$ over a prime field
of size $p\ge P_{\rm BLS}$, every received word and every positive
interleaving width, dimension $k=2^{29}$ gives at most
$\lfloor p/2^{128}\rfloor$ list elements through **351,341,824 errors**.
The first failure is at least **351,341,825**, an improvement of
100,000 over the [previous bound](combined-7225.md). This is a
written proof with arithmetic certificates. The exact threshold
and the corresponding end-to-end Lean proof remain open.

## Why consider more degrees?

The reduction at 722 million agreements forces a large population
on a single equation. Requiring another 400,000 agreements narrows
its possible degrees. The previous argument used 500,000 more,
so some extra cases now survive. The useful quantity in these
cases is how much of the total degree can occur in a coefficient
of full derivative weight. For example, at weight twelve the
coarse degree test still permits degree 22, but the grade bound
prevents the coefficient from retaining all 22 degrees.
At weight eight a different grade gives a better local rank
comparison at degree 23. Neither use of grading requires that all
the degree maxima occur in the same monomial.

Suppose the list exceeds its budget and put $A=722400000$.
The [residual argument](residual-synthesis.md) and
[degree and grade tests](primary-7224.md) give one primitive
irreducible fourth-order equation with at least
$$
 R=146759943553630590310599705471681762236
$$
distinct regular trajectories in the packed scalar list.
Its last degree $q$, derivative weight $w$ and total jet degree
$d$ form one of the 55 triples in the table. The bounds include
the exceptional trajectories in each regular comparison.

| $q$ | $w$ | $d$ | Argument | Regular population at most |
|---:|---:|---|---|---:|
| 1 | 8 | 21–35 | [Graded orders and coefficient estimates](eight-7224.md) | 159747787120856455041561540159146681 |
| 1 | 9 | 24 | [Moments and signed sections](signed-7224.md) | 7757159263955670273527207422825267248 |
| 1 | 9 | 25–33 | Affine orders below | 91206750957855077202252978487910400 |
| 1 | 10 | 22–25 | [Moments and signed sections](signed-7224.md) | 3483333523781768938314996249002120584 |
| 2 | 10 | 22–25 | [Moments and signed sections](signed-7224.md) | 6966667047563537876629992498004241117 |
| 1 | 10 | 26–30 | Affine orders below | 110224504993219313308713841701068800 |
| 2 | 10 | 26–30 | Affine orders below | 220449009986438626617427683402137600 |
| 1, 2 | 11 | 22–26 | [Grade and retained degree](higher-7224.md) | 2652512529845211356183108136625766452 |
| 1, 2 | 12 | 22 | [Grade and retained degree](higher-7224.md) | 2843267528633303010229784037129453612 |

## Affine orders at weights nine and ten

Write $D=k-1$, $\gamma=A-D+4$ and $\Delta=dD-w+e$ for the
discounted degree, $e\ge0$. Use the [signed comparison](repriced-half.md#signed-tests)
with $(m,W,v,c)=(140000,120492,188109,24727)$.
For each row set $b=m+\rho j$ and prescribe order $b-\rho g$
at a site of forward contact $g$. Primitivity gives $0\le g\le d+w$.
On any $A$ marked hits of a regular trajectory the sum of contacts
is at most $\Delta+\gamma$, so the required global cutoff is
$Ab-\rho(\Delta+\gamma)$.

Write $Z,T,U$ for the count, degree sum and weight sum on the support
$(W,v,c)$ and $R_0$ for its [local rank](triangular-contact.md#formula).
Use primes for the multiplier support $(W-w,v-d,c-q)$. The last
cap subtracts the actual degree in the last slot. The
[rank equality](triangular-contact.md#optional-equality-proof)
is needed for the subtracted rank, both here and in the signed
sections for the remaining cases. Put $z=Z-Z'$ and
$$
\begin{aligned}
 L &= (Ab-\rho(dD-w+\gamma))z-D(T-T')+U-U'+(dD-w)Z',\\
 M &= n\max_{0\le g\le d+w}
 \bigl(R_0(b-\rho g)-R_0'(b-(\rho+1)g)\bigr).
\end{aligned}
$$
The signed surplus is at least $L-M+e(Z'-\rho z)$.
The [affine verifier](../../../scripts/probes/fourth_order_lists/affine_7224.py)
checks $b>(\rho+1)(d+w)$ and $Z'>\rho z>0$ and evaluates the
maximum over integer contacts. The last column is
$\lfloor(L-M)/((b-\rho)z)\rfloor$.

| $q$ | $w$ | $d$ | $j$ | $\rho$ | Maximizing $g$ | Floor |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 9 | 25 | 19 | 2149 | 18 | 59883 |
| 1 | 9 | 26 | 20 | 2098 | 19 | 262106 |
| 1 | 9 | 27 | 21 | 2050 | 20 | 422271 |
| 1 | 9 | 28 | 21 | 1989 | 21 | 575630 |
| 1 | 9 | 29 | 22 | 1999 | 21 | 743354 |
| 1 | 9 | 30 | 22 | 1942 | 22 | 909940 |
| 1 | 9 | 31 | 23 | 1899 | 23 | 1072819 |
| 1 | 9 | 32 | 24 | 1858 | 25 | 1197347 |
| 1 | 9 | 33 | 24 | 1855 | 24 | 1372449 |
| 1 | 10 | 26 | 20 | 1983 | 19 | 9700 |
| 1 | 10 | 27 | 21 | 1939 | 20 | 183989 |
| 1 | 10 | 28 | 22 | 1898 | 21 | 322580 |
| 1 | 10 | 29 | 22 | 1894 | 21 | 470688 |
| 1 | 10 | 30 | 23 | 1854 | 22 | 636110 |
| 2 | 10 | 26 | 20 | 1979 | 19 | 11452 |
| 2 | 10 | 27 | 21 | 1936 | 20 | 183902 |
| 2 | 10 | 28 | 22 | 1894 | 22 | 323009 |
| 2 | 10 | 29 | 22 | 1891 | 21 | 470099 |
| 2 | 10 | 30 | 23 | 1851 | 22 | 635799 |

Thus one proper section suffices irrespective of $e$.
Use the [regular graph estimate](nine-ranges.md#regular-population)
with filtration $(d,w+1)$. The drift $\mathcal P H$ and the
positive last partials fit level one. For $q=2$ the only added
fraction $C_2\mathcal P H/S$ has level one, with
$S=H_{Y_4}$ and $C_2=H_{Y_4Y_4}$. The
[fraction recurrence](separant-ladder.md) increases levels by
at most two, and the graph degree multiplier is $q$ for $q\le2$.
All levels in the input fit below $k-2600$, $6A\ge n$ and
$10(A-k)\ge n$. The [dimension-three cut](differential-cuts.md#the-count)
therefore charges at most
$$
 \left\lceil q(k+80)^3\Phi(d,w+1;d,w;188109,120492)\right\rceil
$$
regular solutions, below the characteristic in every row.

Since the entire population is on one equation, take the maximum
over the cases. It falls short of $R$ by
$139002784289674920037072498048856494988$, a contradiction.

## Reproduction

The [combined checker](../../../scripts/probes/fourth_order_lists/combined_7224.py)
checks disjointness and exact coverage of the primary degree set,
population bounds and radius conversion. The second command also
replays the residual census and all five calculations for this
cutoff. Earlier lemmas used in the census have separate checks.

    python3 -B scripts/probes/fourth_order_lists/combined_7224.py
    python3 -B scripts/probes/fourth_order_lists/combined_7224.py --full
