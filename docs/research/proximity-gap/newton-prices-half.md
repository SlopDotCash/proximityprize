# Half rate with two Newton comparisons

For $n=2^{30}$, $k=2^{29}$, every injective grid over a prime field
$p\ge P_{\rm BLS}$, every positive interleaving width and every
received word, at most $\lfloor p/2^{128}\rfloor$ messages have
**723,167,700 agreements** or more. Thus **350,574,124 errors** are
safe and first failure is at least **350,574,125**. This gains 2,300
errors over the [Hermite primary proof](hermite-half.md). This is a
written argument with exact arithmetic checks. The first failure
itself and a full Lean proof remain open.

The main change is to treat the seven difficult linear degrees with
the [Newton polygon argument](newton-half.md). There is no longer a
need to distinguish grades or excess intervals in these seven cases.
Instead, two small auxiliary equations cover the messages on each
factor. Their product fits the existing deletion budget.

## Two comparisons for linear factors

Use the [same packing, conventions and supports](hermite-half.md#increasing-primary-multiplicity)
with $A=723167700$, $D=k-1$, $\gamma=A-D+4=186296793$ and
$\eta_F=132700319$. Mark $A$ hits on each message. Suppose the
remaining product $G$ has last degree one, so is irreducible in
the jet variables over the function field. Let $d,w$ be its total
jet degree and maximum derivative weight. Consider
$$
 (w,d)\in\{8\}\times\{16,17,18\}
       \ \cup\ \{9\}\times\{10,11,12,13\}.
$$
On each selected set of hits the contact sum is at most
$\Delta+\gamma$ by the separant, with $\Delta$ the discounted
degree of $G$. Take
$$
 U=22000000,\qquad Q=455/1000,\qquad e=\Delta+w-dD.
$$
Separate tight words with sum at least $\Delta+\gamma-U$
from all others. The following claim applies for **every** $e$.
After discarding at most fifteen polynomial roots of the selected
coefficient, every distribution on the tight words gives hit
probabilities satisfying $\sum p_a^2>Qn$.

To prove it, take a shortest positive-slot monomial of weight $w$
with nonzero bivariate coefficient $B$, and let $r$ be its length.
Then $3\le r\le w$ and $\deg_Y B\le d-r\le15$. For the translated
terms of $B$ use the [length table](trace-bands.md) for lengths
three through eight, and $(9,5,3,2,2,1,1,1,1)$ at length nine.
For weight nine the [same grouping](linear-hit-moment.md#a-local-estimate-sensitive-to-length)
has 69 positive keys and block indices total degree $t=j+r$ and
weight minus parameter order $9-u$. If the order exceeds
$t+u-L_r(u)$ then every contributing column has weight greater
than $9-L_r(u)$. At zero loss this is impossible. Each positive
loss is checked by eliminating the rows of weight below $9-u$
and the shorter rows of weight nine. All target rows are in their
span, with rational pivots of numerator and denominator below
$2^{200}$ in absolute value. Thus the calculation works in every
sponsor characteristic, including the packed field. The weight-eight
check is the original one.

Apply [the exposed-term and pair bounds](newton-half.md#local-parameters-and-faces)
to these mixed coefficients. Factor $B$ into scalar content and
primitive groups by exact multiplicity over the algebraic closure
of the constant field. Only the estimates on $B$ require this
extension. With $m$ the ordinate degree retained after removing
degree-one groups, use
$$
 E=(d-r-\deg_Y B)D+e-\sum_{d_i=1}\lambda_iE_i .
$$
The two global inequalities used in the dual argument become
$$
 \sum p_a g'_a\ \ge\ (r+m-1)D+A+4-w-U+E,\qquad
 \sum h_a+\sum_{d_i>1}\lambda_iE_i\le E .
$$
Indeed the weighted degree of $B$ is at most $(d-r)D+e$, and
the removed groups spend at most the sum of their evaluation
degree bounds. Use $4-w\ge-5$ uniformly. This accounts for the
single extra unit added to the gap in the verifier. No upper
bound on $E$ is needed because its coefficient cancels.

For $r\le8$ check every retained partition through $18-r$,
and for $r=9$ through $13-r$. Use the original 233 rows with
additional rows for the new partitions, and the common denominator
$\operatorname{lcm}(1,\ldots,15)$ for valuations. The verifier
checks 393 rows and 387349 local states by the
[same nonnegative quadratics](newton-half.md#charges-and-dual-check).
The minimum normalized contradiction floor is **5022524**, at
$r=3$ and parts $(3,3,3,3,3)$. This proves the claim.

Use order and caps $(m_*,W,v,c,C)=(8000,5857,10777,1086,37742)$.
For non-tight words the ordinary full comparison takes allowance
$\gamma-U$. For tight words after discards apply the
[weighted comparison](stronger-linear-half.md#two-preimages-per-positive-tuple)
at allowance $\gamma$ and variance $Q-(A/n)^2$. Its order parameters
are $J=4083194836478$, $L=4096$, with cutoff 5790751558645.
Use a lower bound on degree and grade at each weight. The signed
width inequality applies since $\Delta+w\ge dD$.

| Lower degree | Weight | Lower grade | Ordinary floor | Weighted floor |
|---:|---:|---:|---:|---:|
| 16 | 8 | 48 | 147414 | 115659 |
| 10 | 9 | 30 | 135817 | 101268 |

Each comparison yields a proper equation for its own population.
For an empty population take the constant one. Multiply the two
equations and the at most fifteen factors $Y_0-f(X)$ for discarded
messages. The product vanishes on all target jets, and $G$ divides
none of the factors since it has positive last degree and each
auxiliary cuts properly. By irreducibility the product cuts properly
as well. Its degree and weight are at most $(21569,11714)$, within
the Linear caps. This multiplication takes place after interpolation
over the function field. No rank estimate is needed on the product.
It follows that this is a single Linear deletion, including for
degree sixteen at weight eight.

## Rest of the schedule

Use the [Hermite primary](hermite-half.md#increasing-primary-multiplicity)
at multiplicity 40. The new $L=3574802500455/2$ gives
$(Z-1)L-C_0=5954686211581352689959$ and
$Z-\lfloor C_0/L\rfloor=3331477033$. The cutoff $1787284083594$,
initial caps $(82,46)$, outside caps and cofactor check are unchanged.
Restart after each deletion as in that proof.

* Light at weight at least twelve has floors 162579 and 176517
  for last degree at least two and one respectively. Low contact
  at allowance four has floor 2174570. Middle removes last degree
  one and degree at least 40, floor 495002.
* For last degree two and weight eight retain the
  [ordinate split](split-covariance-half.md). At degree at least
  seventeen change **only** the last cap of Adaptive to 39075 and
  use extra slope $9/26$, with $9D\le26\gamma$. This gives floor
  1155 and does not change its population degree caps. The
  remaining comparisons use the original supports. All 369 local
  states and the split-pair bound pass.
* At last degree two and weights nine through eleven keep the
  [Hermite comparison gap](hermite-half.md#light-and-middle)
  of twenty million. At weights ten and eleven the allowance
  $\gamma-20000000$ gives floor 198025. Otherwise the derivative
  bound gives excess at least 1738928984 above $3D-10$ and the
  full comparison has floor 504. Weight nine gives floor 4502
  at the reduced allowance or else excess at least 4300 million
  above $3D-9$. In this latter case first test degree at least
  twelve. The ordinary comparison from 85 million excess above
  $12D-9$ has floor 555. Below this excess the degree is twelve
  and the joint prices of the Hermite proof give floors 35766
  and 7191.
* With degree now at most eleven, use that proof's joint prices
  for excesses 4300–4800 and 4800–5050 million above $3D-9$.
  Their endpoint floors are $(307241,69734)$ and $(41502,152)$.
  Restore the [upper grade split](degree-prices-half.md) at
  5050 million. For grade at least 20 use the ordinary comparison
  with slope $39/4$, floor 4. At any grade use the full comparison
  from 5200 million with slope 10, floor 6959. In the remaining
  interval the maximum grade is 19 so the degree is at most six.
  Use the joint comparison with $J=5800$, price 1520, bonus 80,
  intercept $m+9\cdot1520$, lower degree three and grade 15,
  slope $39/4$. The endpoint floors are 115989 and 80227.
* With last degree one the ordinary Linear comparisons at
  $(24,7,1,72),(7,10,1,21),(6,11,1,18),(19,8,1,57)$ have floors
  108674, 2678, 197461 and 24819. The alternate support at
  $(14,9,1,42)$ from the Hermite proof gives floor 19387.
  The seven intermediate degrees use the Newton comparisons above.

Finally use [the Hermite population count](hermite-half.md#population),
replacing the former degree-sixteen isolated entry by the Linear
deletion. Thus the remaining isolated degree caps for weights four
through eleven are $39,39,39,23,15,9,6,5$. The maximum isolated
entry is still $(15,8)$. Including the common charge, the two
ceilings are **151517329113240273331977166507967609848** and
**32233720933495734725036246752170076701**. The larger leaves
2577858508718383096844988018933914637 below the minimum budget.
All starting degree and weight caps remain within those of the
Hermite argument, and the 4920 cofactor checks pass.

Run [the exact verifier](../../../scripts/probes/fourth_order_lists/newton_prices_half.py)
with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/newton_prices_half.py
