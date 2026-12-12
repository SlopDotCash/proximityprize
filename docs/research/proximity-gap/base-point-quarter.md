# A base-point correction for the quarter-rate Hankel cut

Let $n=2^{30}, k=2^{28}, D=k-1$ and take any injective grid over a
prime field of order $p\ge P_{\rm BLS}$. At any positive interleaving
width, at most $\lfloor p/2^{128}\rfloor$ words have at least
**474,144,200 agreements** with any given centre. Thus **599,597,624
errors** are safe and the first failure is at least **599,597,625**.
This gains 7,300 errors over [multiplicity 29](twenty-nine-quarter.md).
The result is a written proof with [exact arithmetic checks](../../../scripts/probes/fourth_order_lists/base_point_quarter.py).
The exact crossing remains open.

## Subtracting base points from a determinant count

Consider the retained irreducible quadratic of degrees $(d,w,q)=(17,12,2)$.
Use $A=474144200$, $\gamma=A-D+4$, $U=17500000$ and $L=k+4$.
Choose $A$ hits per regular trajectory. High contact means their forward
orders sum to at least $\Delta+\gamma-U$ in the notation of the
[trace dichotomy](twenty-nine-quarter.md#fifteen-trace-quadratics).
Keep its invariants $I_2,I_3,J_4$, including the cubic denominator of
the last invariant. For invariant index $j=2,3,4$ put
$$
 h=\min(j,3)U,\qquad r=2h,\qquad
 \Lambda=r(r-1+j+32),\qquad \eta=999/1000 .
$$
If any corresponding shifted determinant is nonzero in the function
field, then
$$
 N_{\rm high}\le
 \left(40581-\frac{52200}{6}\eta^4\right)
          \frac{L^3\Lambda}{r-h}.                                      \tag{1}
$$

### Two simultaneous bounds on the cleared determinant

Write $z=Y_4$, $S=H_z$ for the separant of the equation $H$,
$R=\mathcal P H$, $u=R/S$ and $\mathcal V=S\mathcal D$ as in the
[finite Taylor graph](finite-taylor-graph.md#differentiation-and-vanishing).
Use its independent formal words in $\mathcal P,\partial_z$.
Additionally take formal words starting at each $H_{Y_{4-i}}$,
$1\le i\le4$, of initial caps $(d-1,w-4+i)$, adding $(0,1)$ for
each raising operator and subtracting $(1,4)$ for each last partial.
Discard words with impossible suffixes as in the finite graph proof.
The extra words can be assigned independently within these caps and
impose no conditions on the five base equations. Differentiate the
formal expressions before assigning generic polynomials. The
specialization to the actual derivatives respects these identities.

Use the [separant ladder](separant-ladder.md) with pair $(16,9)$.
At the generic base points use the local weights $3,1,1,2$ on
$S,T_0,Q_0,BF_0$ respectively, in the finite graph notation where
$B=H_{zz}$ is a unit and $T_0=\mathcal D S$. In the presentation
with $R=Su$, $\mathcal V$ takes each original polynomial symbol
into $(S)$, including each additional word. Also
$$
 \mathcal V u=F_0,\quad \mathcal V S=ST_0,\quad
 \mathcal V T_0,\mathcal V Q_0\in(S,F_0),\quad
 \mathcal V F_0+(T_0+Q_0)F_0\in(S).
$$
Thus it raises the local weight filtration by at least one.
Independently its ladder level increment is at most one by the
ladder recurrence, also on the additional symbols by their caps.

For $b_i=H_{Y_{4-i}}/S$, the cleared expression $S^i b_i$ fits
level $i$ with nonnegative local weight. Use
$$
 S^{l+1}\mathcal D F=\mathcal V(S^l F)-lT_0(S^l F).
$$
Each invariant has differential weight $j$ so its expression cleared
by $S^j$ fits level $j$ and has nonnegative local weight. Its derivative
of index $t$ cleared by $S^{j+t}$ therefore has weight at least $t$.
Each determinant term has total derivative index $\Lambda-jr$.
Consequently the determinant $Z$ cleared by $S^\Lambda$ fits level
$\Lambda$ and has local weight at least $\Lambda-jr\ge\eta\Lambda$.
The four Taylor tails $c_k,\ldots,c_{k+3}$ cleared individually as
$S^i c_{4+i}$ fit level $L$ and have weights at least
$k-4\ge\eta L$.

### Independent products and simultaneous jets

At the actual targets the [amplified counting argument](amplified-hankel.md#level-and-multiplicity)
gives multiplicity at least $r-h$ for $Z$ by locator recurrence.
Since $U<A-D$, saturation makes the four cleared tails local parameters.
Take a common invertible linear change to $(y_1,y_2,y_3,x)$ with the
initial form of $Z$ nonzero on the $x$-axis at each target. This is
possible for any finite set of targets over the infinite function
field. Let $m_i\ge r-h$ be the order on this axis at target $i$.
Take fixed polynomial separators $e_{iv}$ for $0\le v<m_i$, restricting
on the axis at target $j$ modulo $x^{m_j}$ to $\mathbf1_{i=j}x^v$,
by the Chinese remainder theorem on ordinary jets.

At integer budget $l$ take
$$
 e_{iv}y^\alpha Z^b S^{l-L|\alpha|-\Lambda b},
 \qquad L|\alpha|+\Lambda b\le l .
$$
In a relation extract the least total $y$-degree, fix a multi-index
there and take its smallest $b$. At each target the corresponding
axis coefficient has the common factor $Z(0,x)^b$. After division,
all larger powers vanish modulo $x^{m_j}$. The remaining power of
$S$ is a common unit and the separators isolate the coefficients.
Thus these products are independent and have leading dimension
$(\sum_i m_i)l^4/(24L^3\Lambda)$.

On the generic graph these products have level $l+O(1)$ and weight
at least $\eta l$ because the padding by $S$ adds weight three per
level. On the twelfth-power cover include all $12^5$ free residue
multiples. These add bounded level and preserve the vanishing.
The [generic base count](finite-taylor-graph.md#counting-the-base-points)
uses directions
$$
 (17,12),(16,8),(17,13),(16,9),(32,18),
$$
giving $12^5 J$ simple points with $J=52200$. By
[simultaneous jet interpolation](finite-taylor-graph.md#subtracting-simultaneous-weighted-jets)
the full ladder surjects onto their weighted quotients below
$\eta l$, of length $(\eta l)^4/(6\cdot24)+O(l^3)$ each.
The generic rank of our products is therefore at most the full
covered ladder bound, with normalized degree $40581$, minus these
lengths. Specializing the columns cannot raise rank after clearing
denominators and adjoining bounded multiples of $H$ as in that
argument. The free residue multiples on the actual cover preserve
$12^5$ copies of the independent space. Cancelling this factor and
comparing the leading dimensions gives (1).

## Applying the correction

Here $\Lambda/(r-h)\le12U+70$. The largest derivative index is
$210000030<k$ and the doubled factors in the shifted moment proof
are bounded by $32U+200<p$ for all three possible exponent drops.
The old ladder price at this $U$ would exceed the minimum sponsor
budget. Equation (1) instead costs at most
$129641521618142363351876978059468493309$ after rounding up. If all
three determinants vanish, the [same trace argument](twenty-nine-quarter.md#fifteen-trace-quadratics)
costs at most $106266996156475537982957320303606967112$.
For low contact keep slope $7/10$, valid since
$10(\gamma-U)-7D=3039305$. Including its proper cut and prior
charges the entire branch costs at most
$131525278342386613401909140433530708895$.

## Replaying the schedule

Use the [multiplicity-29 schedule](twenty-nine-quarter.md) at the
new $A$ throughout, with $\gamma=205708749$. Keep the primary and
Early supports, all deletion triples, the other fourteen trace
quadratics, the six linear factors and the leading cubic cases.
The revised parameters are as follows.

* Middle uses $(m,W,v,c,C)=(3200,3119,5655,524,15430)$.
* Late uses $v=1766324$. On its sixteen ordinary comparisons use
  $W=980500$ at $(28,11,2)$, $977800$ at $(24,12,2)$ and $974800$
  elsewhere. Use $980500$ for the aggregate charge. The weight-twelve
  cubic low-contact test uses $974800$, also charged at $980500$.
* The uniform stopped cap is $v=21195897$. Keep all stopped slopes
  and quadratic penalties. The weight-twelve cubic requirement is
  $2D-A-8-7500000=55226702$. In order $(12,3),(13,2),(13,3),(14,2),(14,3)$
  use variances $(140,190,300,130,180)$ in millionths.

The primary margin is $17330889950322964014469$. Minimum margins
for Early, Middle and Late are $405077272843344087$,
$34867147840745487580740$ and $100425224986823264363984368391158235$.
The five normalized weighted margins floor to $1434,15961,27765,18074,60575$.
The smallest stopped margin floors to 348 at $(8,14,3)$.

The verifier checks all 87388 cofactor guards and 646 terminal triples,
including 47 special cases and 22 stopped comparisons. The maximum
rounded population is $153922807023161775188950632587101838071$ at
$(22,12,2)$, below the minimum budget by
$172380598796881239871521939799686414$. Run with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/base_point_quarter.py
