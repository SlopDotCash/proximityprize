# Counting shared circuits in mutual correlated agreement

Two explicit prime fields give the following **simultaneous thresholds**
on every smooth coset of 128 sites, at every positive width and tolerance
\(2^{-128}\). The table gives the first failing number of errors. For
each field, mutual correlated agreement (MCA) is safe through radius
one at rates \(1/4,1/8,1/16\).

| Field size | List \(1/2\) | List \(1/4\) | List \(1/8\) | List \(1/16\) | MCA \(1/2\) |
|---|---:|---:|---:|---:|---:|
| \(17237\cdot2^{227}+1\) | 63 | 97 | 113 | 121 | 62 |
| \(8943\cdot2^{233}+1\) | 64 | 97 | 113 | 121 | 63 |

The first row holds whenever \(B=\lfloor q/2^{128}\rfloor\) lies in
the first interval below, the second whenever it lies in the second.
Here \(q\) can also be an extension field order admitting the grid.
\[
\begin{aligned}
\text{First minimum}\quad &10819780320207331603745287061929999\\
\text{First maximum}\quad &175865058349821587478617952204192862\\[3pt]
\text{Second minimum}\quad &362721682846507024174649526421147778\\
\text{Second maximum}\quad &23582666872052266206656578733667004799
\end{aligned}
\]
The two example fields were chosen to test the improvement. Both have
budgets strictly below the respective earlier detecting-circuit bounds.
They are separate from the designated billion-site prime fields.

## A counting bound for every injective grid

Let the dimension be \(k\), the length \(n\) and the required number
of hits \(t>k\). Put \(e=n-t\) and \(N=\binom n{k+1}\). A circuit here
means a set of \(k+1\) evaluation sites. Choose one witness set
\(S_z\) for each bad scalar \(z\) of a pair of received words \(u,v\).
On \(S_z\), a codeword \(f_z\) fits \(u+zv\), and no pair of codewords
fits both rows. Thus \(v\) cannot fit on \(S_z\), since subtracting
\(z\) times such a fit from \(f_z\) would fit \(u\). Let \(M\) be the
number of selected scalars. Then
\[
 M\left[\binom t{k+1}+e\binom{t-1}k\right]\le(e+1)N. \tag{1}
\]

**Proof.** Call a circuit detecting if \(v\) has no fit there. A
detecting circuit belongs to at most one witness. Otherwise
\((f_z-f_w)/(z-w)\) would give the missing fit.

Suppose instead a codeword \(b\) fits \(v\) on a circuit \(U\).
For every \(z\) whose witness contains \(U\), choose \(x_z\in S_z\)
where \(b\) and \(v\) disagree. If \(x_z\in S_w\) for a different
such \(w\), the divided difference above agrees with \(b\) on \(U\).
Uniqueness from \(k\) sites makes it equal to \(b\) everywhere.
It would also agree with \(v\) at \(x_z\), a contradiction. Fix one
of the witnesses through \(U\). Each other witness needs a different
point outside that witness. There are at most \(e\) such points.
Thus a fitting circuit belongs to at most \(e+1\) witnesses.

Charge \(e+1\) for each occurrence of a detecting circuit and one
for each occurrence of a fitting circuit. Every circuit pays at most
\(e+1\). Each witness contains at least \(\binom t{k+1}\) circuits,
of which at least \(\binom{t-1}k\) detect the direction by the
[existing density lemma](../../../ArkLib/Research/ProximityGap/Frontier/CircuitDensity.lean).
For completeness fix \(x\) in the witness. For each \(k\)-subset
\(T\) avoiding \(x\), use \(T\cup\{x\}\) if it detects. Otherwise
extend \(T\) by a site where the fit on \(T\cup\{x\}\) fails. Two
different subsets giving the same circuit this way would have fits
coinciding on their \(k-1\) common sites and \(x\). The resulting
common fit would work on the whole circuit, a contradiction. This
proves the density claim and summing the charges proves (1).

Write \(U(n,k,t)\) for the floor of the upper bound in (1).
Before taking the floor the earlier denominator \(\binom{t-1}k\)
has gained \(\binom{t-1}{k+1}/(e+1)\). This gain is strictly
positive as soon as \(t\ge k+2\). The argument does not use smoothness
or any lower bound on the characteristic. Interleaved MCA agrees
with its scalar value by the
[interleaving theorem](../../../ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean).

## Integer bounds at each set of k sites

At 67 hits a second count will improve (1). First enlarge every
witness to the full hit set of its chosen word \(f_z\). It is still
a witness. For a \(k\)-set \(K\), write \(r\) for the number of
selected witnesses containing \(K\). For \(r>0\), charge each such
witness \(\lfloor c/r\rfloor\), with \(c\) a positive integer.

For any such witness call an outside site \(x\in S_z\setminus K\)
private when \(K\cup\{x\}\) detects the direction. Its other sites
are common to all \(r\) witnesses. Indeed, on \(K\) interpolate both
rows to codewords \(g,h\). Every fold through \(K\) must be \(g+zh\).
At any nonprivate hit, \(h(x)=v(x)\) forces \(g(x)=u(x)\) too. At
a private hit the label is unique.

If \(S_z\) has exactly \(t\) hits and \(d\) are private, all the
other witnesses through \(K\) also need at least \(d\) private hits.
These must be disjoint outside \(S_z\). Consequently
\[
   1\le d\le t-k,\qquad r\le 1+\lfloor e/d\rfloor .
\]
Choose nonnegative integers \(a,b\) satisfying the two conditions
\[
\begin{aligned}
 (a+bd)(1+\lfloor e/d\rfloor)&\le c\qquad(1\le d\le t-k),\\
 L=a\binom tk+b(k+1)\binom{t-1}k&\le (a+b)\binom{t+1}k .
\end{aligned}
\]
The charge to a size-\(t\) witness is at least \(a+bd\) per \(K\).
Each detecting circuit contributes to \(d\) at each of the \(k+1\)
choices of the omitted site. The density lemma therefore gives total
charge at least \(L\). Larger witnesses pay at least \(a+b\) per
\(K\) by the bound \(r\le e+1\), hence at least \(L\) as well. This
proves the second bound
\[
                       M L\le c\binom nk . \tag{2}
\]

For \(n=128,k=64,t=67\) use \((a,b,c)=(1,41,2604)\).
Private counts 1, 2 and 3 permit at most 62, 31 and 21 witnesses,
respectively. The corresponding charges 42, 83 and 124 meet the
capacity test. Bound (2) yields the first lower budget in the table.
At 66 hits use (1). Both improvements matter to these two primes.
The first budget is below even the improved 67-hit bound from (1).

It is necessary to check the middle price. Over the seven-element
field take \(n=7,k=2,t=5\), with pairs \((u,v)\) equal to \((0,0)\)
on three sites, \((0,1)\) on two and \((-1,1)\) on two. Scalars 0
and 1 give the zero word on five sites each. A pair of the three
common sites has \(r=d=2\). Prices \((0,2,6)\) pass at \(d=1,3\)
but charge eight units against capacity six here. The verifier
retains this rejection as a control.

## Proving strict failure one step later

At \(k+1\) agreements select \(B+1\) circuits when \(B<N\).
Take \(v(x)=x^k\). The unique scalar making the fold fit a selected
circuit is the negative of the top interpolation coefficient of \(u\)
there. Distinct circuits give different linear functionals because all
their interpolation weights are nonzero. Thus if \(\binom{B+1}2<q\),
some \(u\) separates the scalars by the union bound. Each scalar is
bad since \(v\) cannot fit any circuit. At \(B\ge N\) all radii are
safe by the total circuit bound. For \(n\le128\) and \(0<B<N\),
\(B<N<2^{128}\) gives the needed separation at the prize tolerance.

At \(m=k+2\) agreements on the smooth grid, write \(Z_S\) for the
monic vanisher of an \(m\)-subset. For a family of \(A\) different
subsets with common \(a=Z_S(0)\), the messages
\[
 f_S=(X^m+a-Z_S)/X
\]
are distinct, have degree at most \(k\), and agree with
\(y(x)=(x^m+a)/x\) on their respective subsets. If
\(q>n+k\binom A2\), choose \(b\) outside the grid where all the
\(f_S(b)\) are distinct. The rows \(y(x)/(x-b),1/(x-b)\) give the
bad scalar \(-f_S(b)\) on \(S\). The message is the divided difference
\((f_S(X)-f_S(b))/(X-b)\). The second row cannot fit, by multiplying
by \(X-b\) and counting roots. It suffices to use \(A=B+1\) members
of any larger family.

For the first interval in the table, \(128B<\binom{128}{66}\) and
all products lie in a single coset of size 128. Hence the required
family exists. The collision bound holds even at the smallest field
size in this interval with the largest required family. Applying (2)
at 67 hits proves safety through 61 errors. In the second interval
apply (1) at 66 hits and the circuit construction at 65 hits.
At each lower rate the total number of circuits is within budget.

For the list calculation let \(J(n,t,0)=1\) and
\(J(n,t,k)=\lfloor nJ(n-1,t-1,k-1)/t\rfloor\). Count one point at
a time in a family of \(t\)-sets intersecting in fewer than \(k\)
points. The same [recursive packing bound](../../../ArkLib/Research/ProximityGap/Frontier/RecursiveListPacking.lean)
on complements at 66 and 65 hits gives
\[
\begin{aligned}
J(128,62,60)&=9868820182642025073833338786683990,\\
J(128,63,62)&=351980102567944271741142966174134400 .
\end{aligned}
\]
The next steps fail by the product construction at 65 hits with
dimension 64, then by the exact interpolation list \(\binom{128}{64}\)
at 64 hits, respectively. For the lower rates, the entire
\(\binom{128}k\) list at \(k\) hits is affordable. At \(k-1\) hits a
line of \(q\) messages exceeds the budget. These statements also
hold for interleavings, using column supports for the upper bounds
and repeated rows for the lower examples.

## Further exact MCA intervals

One can increase the product lower bound over the simple pigeonhole.
For dyadic \(n\) put \(g=\gcd(n,m)\). The largest number of \(m\)-sets
with the same product on a smooth grid is
\[
 A=\frac1n\sum_{d\mid g}\varphi(d)\binom{n/d}{m/d}.
\]
Indeed scale to the subgroup and label sites by exponents modulo \(n\).
For a complex additive character of order \(d\), the generating
polynomial for the sums of exponents is \((1-(-X)^d)^{n/d}\). Its
degree-\(m\) coefficient vanishes unless \(d\mid g\), when its sign is
\((-1)^{m+m/d}\). If \(g>1\), selecting residue \(g/2\) multiplies
only the order-\(g\) terms by minus one. Those are exactly the negative
terms. For \(g=1\) select residue zero. In both cases every term of the
inverse transform has the same sign, attaining the triangle bound.

Each row below gives two inclusive budget intervals at tolerance
\(2^{-128}\), with the exact first failing count in the column heading.
The left endpoints use (1) and (2). The right endpoints are \(A-1\)
and \(N-1\). Outside the intervals no classification is inferred from
these two tests alone.

| \(n\) | \(k\) | First failure \(n-k-2\) | First failure \(n-k-1\) |
|---|---:|---:|---:|
| 16 | 8 | 190 to 503 | 1,251 to 11,439 |
| 16 | 4 | 280 to 503 | 858 to 4,367 |
| 16 | 2 | 88 to 115 | 182 to 559 |
| 32 | 16 | 3,451,934 to 14,732,719 | 33,147,815 to 565,722,719 |
| 32 | 8 | 617,073 to 2,016,143 | 3,101,550 to 28,048,799 |
| 32 | 4 | 13,221 to 28,335 | 39,979 to 201,375 |
| 32 | 2 | 807 to 1,127 | 1,634 to 4,959 |

The [four-site line bound](affine-four-core-defect.md) extends the
last entry of the left column down to 672. The [full-plane argument](affine-plane-defect.md) extends the last
entry of the right column down to 1,413 for every smooth 32-site domain.
The table retains the values from the shared-circuit calculation alone.

The [integer verifier](../../../scripts/probes/probe_shared_circuit_price.py)
also prints the length-64 and length-128 intervals for each rate.
It verifies each product count by subset-sum dynamic programming,
checks the separation inequalities and tests the charges on all
15,625 pairs modulo affine words on the five-site prime field. It also
tests the integer charges on 526 choices of witnesses on ten sites in
the eleven-element field. The stronger character calculation for \(A\) is a written argument.
The length-128 simultaneous result uses only the pigeonhole bound.

## Reproduction and proof boundary

Run the following from the repository root.

~~~sh
python3 -B scripts/probes/probe_shared_circuit_price.py
python3 -B scripts/probes/probe_shared_circuit_price.py \
  --budget 10925246698066995096799336575533056
./scripts/lake-locked.sh build \
  ArkLib.Research.ProximityGap.Frontier.SharedCircuitPrimes
~~~

The [weighted count](../../../ArkLib/Research/ProximityGap/Frontier/SharedCircuitPrice.lean)
applies directly to the scalar MCA event. The
[adjacent steps](../../../ArkLib/Research/ProximityGap/Frontier/SharedCircuitThreshold.lean)
use the repository's product-list transfer and endpoint theorems.
The [interval proofs](../../../ArkLib/Research/ProximityGap/Frontier/SharedCircuitWindows.lean)
give exact real-radius predicates at every positive width. The
[prime examples](../../../ArkLib/Research/ProximityGap/Frontier/SharedCircuitPrimes.lean)
use Lucas certificates and explicit order-128 roots. They supply
both prize contracts on the two indicated grids. The general numerical
thresholds at arbitrary lengths and fields remain open.
