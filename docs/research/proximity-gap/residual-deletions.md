# Reducing the remaining half-rate product by quotient tests

At **722,000,000 agreements** the following necessary condition holds
for an over-budget list. Use any injective grid of length $n=2^{30}$
in a prime field of size $p\ge P_{\rm BLS}$, $k=2^{29}$, positive
interleaving width, arbitrary received word and budget
$\lfloor p/2^{128}\rfloor$. Write $D=k-1$, $A=722000000$ and
$\gamma=A-D+4$.

After [scalar packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
and the cuts below, at least
**147943544294557356431549117711157079761** distinct messages
must remain. They solve a squarefree product of irreducible
fourth-order equations, each involving $Y_4$ over $K=F(X)$ with $F$
the packed coefficient field. Each remaining message solves exactly
one constituent regularly and has four independent Taylor tail
differentials there. For the **whole remaining product**, the
following table lists the only possible total jet degrees $d$ by
derivative weight $w$ and last degree $q$.

| $w$ | $q=1$ | $q=2$ | $q=3$ |
|---:|---:|---:|---:|
| 7 | 24–52 | | |
| 8 | 16–50 | 9–50 | |
| 9 | 10–48 | 6–48 | |
| 10 | 7–46 | 6–46 | |
| 11 | 6–43 | 5–43 | |
| 12 | 8–40 | 8–40 | 8–40 |
| 13 | 10–37 | 10–37 | 10–37 |
| 14 | 14–34 | 14–34 | 14–34 |
| 15 | 18–29 | 18–29 | 18–29 |

In particular one irreducible factor must carry at least
**49628589819141706397185405246385403246** regular solutions.
The table concerns a subproduct obtained by deletion. It imposes
no lower bound on the degree of a single constituent in a split
product. This is a written reduction with exact arithmetic checks.
The remaining cases are open.

## Initial population

Use [eliminant population](eliminant-population.md) with the
[compressed eliminant](compressed-eliminant.md), or any fixed nonzero
lower-order equation within the smaller caps $(113031,45073)$.
An over-budget list forces $w_0>0$ there, since otherwise the outside
charge alone covers the list. Charge at most
$$
 6151643327401299997273036815744444725
$$
for the outside, singular, removable and lower-order populations
together. For the remaining product use primitive representatives
and omit any factor carrying no remaining message. Its weight $j$
lies in $4,\ldots,20$ and its degree is at most $d_j$ from that
note. The same bounds apply to every nonempty subproduct.
The independent tail differentials follow from the individual
contact excesses there and [saturated contact](saturated-contact.md).

At each comparison remove one factor whenever a proper section on
that factor contains all its remaining messages. Restart with the
product of the other factors. In particular no message left on the
smaller product needs to satisfy a previous auxiliary. All products
encountered are regular at their remaining messages. Differentiating
a product along the last slot at such a point multiplies the
nonzero separant of its unique vanishing constituent by a nonzero
scalar in $K$.

## Large total degree

Use a further free-contact support $(m,W,v,c,C)$ with order $m$,
weight cap $W$, total degree cap $v$, last degree cap $c$ and
grade cap $C$ for grade $3t+2x$ with total jet degree $t$ and
positive-slot degree $x$. Take
$$
 (m,W,v,c,C)=(96000,70700,129200,14200,453000).
$$
For any support use $Z,P,U$ for the count, total degree sum and
weight sum and $R$ for the [free-chart rank](triangular-contact.md#formula)
as a function of order. Set
$$
 S=mAZ-DP+U-nR(m).
$$
The [critical product argument](critical-product.md#individual-and-simultaneous-thresholds)
applies independently to this support. For each constituent $H$
use the maximizing cofactor there as a proper section if the threshold
$\tau_H$ exceeds $\gamma$. This removes all its regular solutions by
the separant bound. If all constituents are critical, their product
satisfies $S\le\gamma\sum_{i\ge1}Z_i$, with $Z_i$ the count after
subtracting $i$ times the actual grading vector from the caps.

For each column below the verifier gets the **strict reverse**
inequality with shifts $(w,d,1,\max(3d,5\lceil w/4\rceil))$ in
cap order. Indeed a weight-$w$ term has at least $\lceil w/4\rceil$
positive slots. Counts decrease under larger shifts, so these tests
delete at least one factor whenever the degree meets the threshold.

| $w$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19–20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $d$ | 59 | 57 | 55 | 53 | 51 | 49 | 47 | 44 | 41 | 38 | 35 | 30 | 25 | 19 | 11 | 5 |

The weight-19 test covers weight 20 as well, since both weights require degree at least five.

## Small total degree at high weight

Use the [signed quotient comparison](signed-half.md#one-comparison-for-an-entire-excess-interval).
The table gives the largest total degree tested in each row of
supports, starting at $\lceil w/4\rceil$. The second row continues immediately after the first.
A dash means the corresponding interval is empty.

| $w$ | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Plain through | – | 4 | 7 | 9 | 12 | 15 | 18 | 10 |
| Graded through | 4 | 7 | 9 | 13 | 17 | 24 | – | – |

Use $m=64000$ and no last-degree constraint beyond weight.
The plain support has $v=85000$ and
$W=38000+\min(8500,\operatorname{round}(5300d/w))$, with nearest
even tie breaking. The redundant grade cap $5v$ becomes $5(v-d)$
for multipliers. On the graded support use $v=86000$,
$W=39000+\lfloor4000d/w\rfloor$ and $C=302000$ except that
$C=298000$ at weight eleven and at $(w,d)=(12,7)$. Check each possible
integer product grade
$$
 \max(3d,5\lceil w/4\rceil)\le\mu\le3d+2\min(d,w).
$$
Omit $5d-1$, which is impossible. A degree-$d$ term has grade
$5d$ minus an even number and all lower degrees give at most
$5d-5$. For the multiplier support subtract $d,w,\mu$ from the respective
caps. In both tests the new last cap $\lfloor(W-w)/4\rfloor$
is automatic by weight. In particular the multiplier dimensions
and local ranks used below are exact for every actual $q$.

Write primes for multiplier quantities. For the current product put
$\Delta_*=dD-w+e$ with $e\ge0$, $B=dD-w+\gamma$. On any $A$
marked hits its contact orders have sum at most $B+e$, and each
lies between zero and $d+w$ by primitivity. Use site orders
$b-\alpha i$ at contact $i$. Define
$$
 T_\alpha(i)=n\left[R(b-\alpha i)-R'(b-(\alpha+1)i)\right].
$$
The verifier exhibits integers $b>(\alpha+1)(d+w)$ and
$0<\alpha\le\lambda=\lfloor Z'/(Z-Z')\rfloor$ satisfying
$$
 (bA-\alpha B)(Z-Z')-D(P-P')+U-U'+(B-\gamma)Z'
 >\max_{0\le i\le d+w}T_\alpha(i).
$$
This is the test at zero excess. The left side only increases
weakly with $e$ since the slope is $Z'-\alpha(Z-Z')$.
The [determinant argument](tilted-sixteenth.md#signed-quotient)
thus gives a vanishing polynomial missing some factor. Indeed,
if every such polynomial were divisible by the product, the same
multiplication matrix would describe the full evaluation kernel.
Use the resulting section on a missed factor.

For reproducibility put $g=\lfloor B/A\rfloor$ and
$b=m+z+g\alpha$ throughout, trying $z=\lfloor t\lambda/2\rfloor$
for $t=0,2,1,-1,3$. At each trial set
$$
 \alpha=\lambda-\max\left(0,\left\lfloor
 \frac{T_\lambda(g)-T_\lambda(g+1)}{A(Z-Z')}\right\rfloor\right).
$$
This only selects candidate prices. Success requires checking the
full range of $i$, including both endpoints. There are 663 signed
profiles and 20,838 contact checks for the successful prices.

## Population after all cuts

Every deletion above uses a proper section of caps at most
$(129200,70700)$ on a regular fourth-order factor. Use the
[regular differential cuts](eliminant-population.md) with no
length discount. Over all deleted factors the actual first
directions sum to at most the degree pair of the initial remaining
product. The second directions are bounded by the common caps
even though the equations can differ. Consequently, with the same
notation and level guards as for equation (3) there, the extra
charge is at most
$$
 \max_{4\le j\le20}
 Q_3\,\phi(\max(d_j,j+1),j;129200,70700)
 \ \le\ 854248302679247313960229538420326400.
$$
The signed cuts alone fit $(86000,46500)$, for which the corresponding
ceiling is $565107655898621037598608470888448000$. The cuts use
rational coefficients over $K$, requiring no $X$-height bound.
Adding the first ceiling to the previous charge gives
$7005891630080547311233266354164771125$. Subtraction from
$1+\lfloor P_{\rm BLS}/2^{128}\rfloor$ leaves at least
$147089295991878109117588888172736753361$ messages. Hence the
final product is nonempty.

Finally test every surviving triple, using $w\le3d+q$ and $4q\le w$.
By [isolated partitions](isolated-low.md#surviving-factors) the
remaining population is at most $(k+4)^4 T(d,w,q)$. The maximum
over factor partitions is necessary because the independent
differentials were obtained separately on each constituent. For
$q=1$ also use [Taylor base points](graded-bases.md) at weight
eight and degrees 12 through 14 and weight nine and degrees 8 and 9.
At $(15,8,1)$ use the ordinary [graded volume](graded-volume.md)
estimate. These isolated bounds only require the independent
differentials and their characteristic guards. Retaining the
triples whose rounded ceiling reaches the required population
gives the displayed table.

The table lets us refine both population estimates. Whenever at least
one factor was deleted here, $w_0\ge7+4$ and the preceding charge can
be lowered to $5181988851758978039984195053214857149$ using the
$w_0\ge8$ row of [eliminant population](eliminant-population.md).
Even with all new cuts this is less than the original charge without
deletions. This proves the stated lower bound on the remaining list.

For $q\le2$ one constituent carries at least half that many messages.
For $q=3$ we have $w_0\ge w\ge12$ and $d\ge8$. In the nonempty
deletion case $j\ge16$. Use the common filtration for the *deleted*
factors only, whose aggregate pair has caps $(d_j-8,j-12)$. The
additional charge is at most
$$
 \max_{16\le j\le20}Q_3\,
 \phi(\max(d_j-8,j-11),j-12;129200,70700)
 \le27429312774559197281743734530457600 .
$$
Subtracting this and the $w_0\ge8$ charge from one more than the
minimum budget and dividing by three gives the claimed single-factor
requirement after rounding up.

Run the [exact checker](../../../scripts/probes/fourth_order_lists/residual_deletions.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/residual_deletions.py
