# An optimal universal Taylor chart for the signed local loss

In the [two-chart determinant](mca-local-charts.md) the free chart
occasionally gives a stronger bound. With **exact ranks** this is
impossible. The full divided Taylor chart minimizes the local
quotient dimension among all tests valid for arbitrary hits.
This includes combinations of three or more such charts. The
conclusion is local, with the spaces and the cutoff fixed.

## Statement

Fix a site $y$, put $T=X-y$ and work over $A=\mathbb F_p[T]/(T^q)$
for $q>0$. Let $U$ be an $A$-span of polynomials in the label $Z$ and
divided jets $Y_0,\ldots,Y_3$, each of total degree less than $p$ in
these five variables. Let $M\subseteq U$ be any subspace to be
subtracted. In the signed determinant this is the image of $fU'$.
Suppose $k\ge5$ and the received value $L(Z)$ is affine.
A linear test $\chi$ on $U$ is universal here if every element in
its kernel vanishes modulo $T^q$ on all labels and all jets of
polynomials of degree less than $k$ hitting $L$ at $y$.

Let $\psi$ substitute
$$
 Y_0=L(Z)+Tv-T^2w+T^3 C-T^4 E,\qquad (Y_1,Y_2,Y_3)=(v,w,C)
$$
into $A[Z,v,w,C,E]$. Then
$$
 \dim_{\mathbb F_p}\psi(U)-\dim_{\mathbb F_p}\psi(M)
 \le \dim_{\mathbb F_p}\chi(U)-\dim_{\mathbb F_p}\chi(M).
$$

## Proof

The full chart is universal by Taylor expansion at $X$ evaluated at
$y$. To prove the converse kernel inclusion, test each element of
$\ker\chi$ on the quartics
$$
 P=L(z)+a_1T+a_2T^2+a_3T^3+a_4T^4.
$$
Their values in the chart have
$$
 v=a_1+2a_2T+3a_3T^2+4a_4T^3,\qquad
 w=a_2+3a_3T+6a_4T^2,\qquad C=a_3+4a_4T,\qquad E=a_4.
$$
After this substitution every coefficient of $T^j$ for $j<q$ is a
polynomial of total degree less than $p$ in $z,a_1,a_2,a_3,a_4$.
It vanishes on all of $\mathbb F_p^5$, so successive univariate root
bounds give the zero polynomial. The displayed substitution is
unitriangular over $A$, giving $\ker\chi\subseteq\ker\psi$.
Thus $\chi(u)\mapsto\psi(u)$ is well-defined and surjective and
maps $\chi(M)$ onto $\psi(M)$. Taking quotients proves the claim.
[Lean checks this rank comparison](../../../ArkLib/Research/ProximityGap/Frontier/McaChartLoss.lean)
given the kernel inclusion. The quartic argument supplying that
inclusion and the application to the full determinant are written
proofs.

## Consequences

For $M=fU'$ the full-chart loss is exactly
$R_U(q)-R_{U'}(q-g)$, where $g$ is the full chart order of $f$.
Indeed orders add before reduction modulo $T^q$.
The smaller rank is zero when $q\le g$. This proves that neither
taking a minimum over universal tests nor taking a nonnegative
weighted average of their losses at the same cutoff beats this
quantity. Even for tests with different cutoffs one may replace each
test by the exact full chart at its own cutoff before averaging the
complete inequalities.

In particular the exact ranks at index four in the cited proof
already attain this minimum. At index three the full-chart estimate
uses separate outer and inner **bounds** and sometimes replaces $g$
by a larger multiplicity. The free-chart improvement is compatible
with the theorem. A test valid only on solutions of the assigned
differential equation need not be universal. It might subtract more
than $fU'$ by using additional relations among those solutions.
The theorem does not rule out this approach, different spaces, or a
sharper computation of the full ranks.

## Improving the first failure floor

At $n=2^{30}$, half rate and tolerance $2^{-128}$, the first failure
is at least **342,491,325** on every injective grid over a prime field
of size at least the BLS12-381 scalar prime and every positive width.
This written improvement of 19,500 uses the two original charts.
It changes the spaces for the index-four comparison and two
ordinary rounds.

Use [the two-chart proof](mca-local-charts.md) with $A=731250500$.
Raise the Middle height to $1200000$. For Last use
$(m,H,V,W,L)=(7500,100000000,10215,4178,1042)$.
Keep every corner and exit cap. For index four use $m=19750$
at $d=6$ and $20000$ elsewhere. For $d=5$ change the slope to
725 and use caps
$$
 (H,V,W,L,U)=(10^9,27250,9650,2290,5200).
$$
Here $U$ bounds $j+2\ell$. Its maximum in the surviving equation
is exactly two because $i+2j+3\ell\le4$ and $Y_3$ occurs.
Deduct $(h,5,4,1,2)$ for the multiplier space. The
[exact capped ranks](mca-pooled-degrees.md#2-the-primary-equation-and-successive-divisions)
apply on both sides. Keep all other index-four parameters.

At index three freeze $C_*$ at its old value with $731270000$
in the numerator. The only condition for this credit is
$2C_*(r-1)\le n$ with $C_*>0$. In the local comparisons only
$G=BA(m+\theta o)$ changes, including the degree-zero case.
Here $\theta\le24$ because the 24 multiplier levels each have at
most as many columns as the outer level zero, while the quotient
dimension is at least the size of level zero. Also $o\le5$.
Thus the normalized margins decrease by at most
$19500(4000+24\cdot5)/4000=20085$, less than the old floor 54065.

The [integer verifier](../../../scripts/probes/probe_mca_universal_chart.py)
uses the same division deductions. To accelerate the population count
when $H\ge V\ge W$, fix $\ell$ and put $u=W-3\ell$, $x=i+j$.
Sum over $0\le x\le u$ the expression
$$
 (1+\min(x,u-x))(V-x-\ell+1)(2H+2-V-x-\ell)/2.
$$
There are $1+\min(x,u-x)$ choices of $j$, then one sums
$H+1-t$ over $x+\ell\le t\le V$. On either side of $\lfloor u/2\rfloor$
the summand has total degree at most three in $x,\ell$.
On each parity of $\ell$ the endpoints are affine, so the sum is a
polynomial of degree at most four in $\ell$. This justifies exact
summation by forward differences on each parity.

The ordinary net dimensions, in order, are
$2096189733036058$, $7420644543919056$, $549033217969420867$,
$503623311394909083294073$, $62991925480652008984350493314$.
The normalized index-four floors in order of increasing degree are
$27514,99508,47026,2638,9120,15881$.
For the index-four section use the common upper direction
$(10^9+749\cdot2290,40990,11990)$.
The prefix cost is $52580684575853646751370080432771493549$.
The three possible final charges in the original order are
$72182432291056540745220180089769171380$,
$4715847963543631998985571758321440000$ and
$80087370918416832130112614962853842696$.
The prefix plus the largest is
$132668055494270478881482695395625336245$, below the BLS budget.
Thus $342491324$ errors are safe. The exact crossing remains open.

~~~sh
python3 -B scripts/probes/probe_mca_universal_chart.py
~~~
