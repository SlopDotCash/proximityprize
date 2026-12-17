# Sharing the exceptional weight at rate one eighth

Fix $n=2^{30}$ and $k=2^{27}$. On every injective grid over a prime
field of size $p\ge P_{\rm BLS}$ as in [compressed contact](compressed-contact.md),
at most $\lfloor p/2^{128}\rfloor$ messages agree with one received
word on at least **312,534,660** sites. This holds for every positive
interleaving width. Thus the first failing error count is **at least
761,207,165**, a gain of 56,716 over the
[discriminant calculation](discriminant-caps.md) at 312,591,376 agreements.

The bound is a computer-assisted written proof. The conditioning is
on a degree of the exceptional product. We maximize over every possible
value of that degree. Two savings matter. When the exceptional factors
use much of the weight budget, the primary equations have less weight
left for counting words outside those factors. For the deleted factors
we retain one extra Taylor coefficient before cutting by the auxiliary
equation.

## Interpolation and the surviving products

Use the scalar packing and notation of
[coupled incidence](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Put $A=312534660$, $D=k-1$ and $B=kn/A$. Over the rational function
field of the packed alphabet, write $(d,w,q)$ for total jet degree,
derivative weight and degree in $Y_4$. The primary support
$(m_4,W_4,v_4,c_4,\ell,b)$ and auxiliary support $(m,W,v,c)$ are
$$
 (4626,5487,10643,867,98,110),\qquad (18840,22274,43870,3143).
$$
The caps $c_4,c$ concern the exponent of $Y_4$. The restricted primary
kernel already suffices. The [local rank computation](compressed-contact.md#which-rank-is-exact)
uses these caps, and every kernel member satisfies the usual degree and
multiplicity bounds.

| Quantity | Primary | Auxiliary |
|---|---:|---:|
| Unrestricted local rank | 6807309332398074706 | 30005854906087411028966 |
| Jet count | 12946239174042688 | 14231470196295425688 |
| Total-degree moment | 83329031665308231994 | 376848499284073493981330 |

The strict primary cutoff $L_4=1428486351420$ satisfies (3) of
coupled incidence with contact margin 2243239. For the auxiliary,
$Dv\le mA$ and the weight moment is 249235742719234003048680.
The surplus $mAZ-DP+U-nR$ is 998783725455892186251920484986.

Use the [ordinary quotient test](coupled-incidence.md#3-quotient-cancellation-with-the-improved-rank)
with allowance $A-D+4$ throughout. The final degree caps start at
weights four and eight respectively.

| Last degree | Allowed degrees through each cap | Final test $(d,w,q)$ |
|---|---|---|
| 1 | 34,32,30,27,24,19,14,7 | $(3,12,1)$ |
| 2 | 21,16,10,3 | $(3,12,2)$ |

Test one above each cap, then the two final triples. The second
final triple also covers $q\ge3$ because $w\ge4q$, $d\ge q$ and
ordinary loss is nonincreasing in all three degrees. The minimum
margin among the fourteen tests is 88776434684690304809488 at
$(11,10,2)$. No refined contact exceptions enter these deletions.

## Weight left for words outside the exceptional product

Let $G$ be the squarefree product of **all** irreducible factors
involving $Y_4$ whose minimum multiplicity in the nonzero primary
kernel members is at least $\ell$. The empty product is one. Set
$$
 d_0=\lfloor v_4/\ell\rfloor=108,\qquad
 w_0=\lfloor W_4/\ell\rfloor=55,\qquad r=w(G)\le w_0.
$$
Since $G^\ell$ divides each member, $d(G)\le d_0$. The weight $r$
is the weight **before** deletion.

For jets away from $G=0$, divide the primary family by the product of
these factors raised to their actual minimum multiplicities. This
common divisor is a unit locally at each such jet. Hence multiplicity
at least $\ell$ holds there for every quotient. No factor involving
$Y_4$ has common multiplicity at least $\ell$ in the quotient family.
Division by a fixed polynomial preserves linear independence over the
rational function field. We use only the geometric part of the
[codimension-two proof](codimension-two-jets.md#compression-on-components-of-high-dimension)
on this family. Its degree caps may be taken to be
$$
                v_4,\qquad W'=\max(4\ell,W_4-\ell r).
$$
Indeed weight is additive on products and the removed weight is at
least $\ell r$. The lower floor on $W'$ keeps the inherited numerical
hypotheses valid. No interpolation at this smaller weight is required.

Write $C_{\rm off}(W')$ for equation (2) of coupled incidence using
$W'$ in place of $W_4$. Put $J=10v_4+bW'$, $\omega=10+4b$,
$D'=\omega+k(b+2J)$ and $\mathcal M=\prod_{i=0}^4(10+ib)$.
The bound for this part is
$$
 C_{\rm outside}(r)=C_{\rm off}(W')-
       \frac{J^3(D'^2+JD'+J^2)}{\mathcal M}(n/A)^3 .
$$
To see why one copy may be removed, the
[small-component count](codimension-two-jets.md#counting-the-sections)
starts with three proper cuts of total lifted degree at most $J^3$.
On the remaining surfaces the ordinary chart and lower-dimensional
strata cost at most $D'^2+JD'+J^2$ per degree before incidence.
The [pinned incidence factors](pinned-incidence.md) are bounded by
$(n/A)^3$. This part never uses the cofactor estimate responsible for
the factor two in the [cross-order calculation](cross-order-lists.md#a-bound-off-the-exceptional-regular-solutions).
That calculation doubled all parts for convenience. We keep both copies
of every other term, using $\ell^3\le108(\ell-3)^2$.

## Singular points on the exceptional product

If $G$ is nonconstant, its separant $S=G_{Y_4}$ is coprime to $G$.
For each factor, reduction modulo that factor leaves its nonzero
last partial times the other factors. The characteristic exceeds the
degrees and every factor involves the last variable. This counts
intersections of distinct factors among the singular points.

Take filtration caps $E_s=d_0-1$ and $F_s=w_0-4$ on five coordinates.
For a nonconstant $S$ the two actual degree pairs of $G,S$ in the
[filtered intersection estimate](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees)
are bounded by $(d_0,w_0),(E_s,F_s)$. After applying (20) with actual
degrees, enlarge them to these bounds. The mixed coefficients are
nonnegative since $1\le F_s\le E_s$ and $3E_s\ge25F_s/12$.
On every component of dimension at most three retain $S$ as the
recurrence equation. It has filtration level one. The
[graded recurrence and descent](graded-primary.md#the-cost-of-solving-a-regular-equation)
cover components where its last partial vanishes, including when the
equation drops to lower order. Thus a uniform charge is
$$
 C_{\rm singular}=
 \Phi_4(E_s,F_s;(d_0,w_0),(E_s,F_s))\sum_{i=0}^3(2B)^i.
$$
If $G=1$ or $S$ is a nonzero constant, that locus is empty and we
still reserve this amount. All remaining words on $G$ are regular.

## Deleting factors on the extended Taylor graph

Fix a final product of degrees $(d,w,q)$, including $(0,0,0)$ for the
empty product. Write $s=d_0-d$ and $t=r-w$. By additivity the deleted
factors have degree sums at most $(s,t)$. If $s<1$ or $t<4$ there
is no deletion. Otherwise put $E=s-1$ and $F=t-3$. Every pair used
here satisfies $1\le F\le E$.

Take one deleted factor $H$ of actual degree pair $(a,b')$. Let $Q$
be its auxiliary equation, coprime to $H$ by the
[deletion induction](telescoping-quotient.md#removing-the-factors-one-at-a-time).
At a transcendental Taylor centre retain $c_0,\ldots,c_5$ and use
$$
 H=0,\qquad H^{[1]}=H_X+\sum_{j=0}^4(j+1)c_{j+1}H_{Y_j}=0.
$$
The coefficient of $c_5$ is $5H_{Y_4}$, coprime to $H$. The graph
on the open set $H_{Y_4}\ne0$ projects isomorphically onto that open
part of $H=0$. The actual tridegrees are $(a,b',0)$ and $(a,b'+1,1)$.
Indeed on a highest-weight part the raising derivation introduces the
next slot above the highest one present, giving a nonzero term.
Apply the same argument on the highest-weight part among terms of
degree $a$ to see preservation of that degree.

The [extended recurrence (24)](coupled-incidence.md#5-the-charts-used-for-final-factors)
works for every last degree here. At offset $h\ge2$ remove the isolated
unknown linear term. Each positive excess $u=i+j-4$ from slot $i$ at
offset $j$ is below $h$ and their sum is at most $h$. A single excess
contributes at most $h-2$ to the denominator exponent. With two or
more, $\sum(u-1)\le h-2$ as well. Clearing and dividing once by the
separant yields
$$
 c_{4+h}=N_h/H_{Y_4}^{h-1},\quad
 \deg N_h\le1+(h-1)(a-1),\quad
 \mathrm{wt}(N_h)\le4+h+(h-1)(b'-4),\quad
 \deg_{c_5}N_h\le h.
$$
The base $h=1$ is the retained $c_5$. The last bound follows from the
sum of excesses since the separant omits $c_5$. Clearing each prefix
of length $j$ to its largest denominator puts affine conditions in
the three caps $(jE,jF,j)$, using $a\le s$ and $b'\le t$.

### Summing the graph degrees

For directions $x=(a,b')$, $y=(c,e)$ define
$$
 M_{E,F}(x,y)=\frac{F^3}{120}
 \left[F(ae+b'c)+(4E-137F/60)b'e\right].
$$
Set $E'=E-1$, $F'=(F-5)_+$ and write $M'=M_{E',F'}$, zero for
$F'=0$. In this chamber equation (22) and the two coprime equations
give the bound on the graph degree
$$
 M_{E,F}(x,x+(0,1))-M'(x,x-(1,4)).
$$
The subtraction takes place in the leading term of one capped
monomial count. In the excluded tail, removing powers of $c_5$
shifts the direction of $H^{[1]}$ by $(1,5)$ and leaves the direction
of $H$ unchanged. The verifier checks the coefficients of $M'$ and
$M_{E,F}-M'$ are nonnegative. In particular it checks
$$
 F^3(240E-137F)\ge (F')^3(240E'-137F')\ge0.
$$
Expanding gives
$$
 (M_{E,F}-M')(x,x)+M_{E,F}(x,(0,1))+M'(x,(1,4)).
$$
All cross terms gained by replacing individual directions by their
sum are nonnegative. Summing the degrees is therefore bounded by
evaluating this expression at $(s,t)$. This is precisely the raw
multiplier $T(s,t)$ in (25), before any discriminant refinement.

Finally $Q$ depends on the first five coordinates alone. It cuts
properly on each graph component meeting the regular open, since
the projection identifies that open with the regular hypersurface
and $H,Q$ are coprime. Proper dimension persists under scalar
extension. The filtration level of $Q$ is at most
$$
 h_* = \max(\lceil v/E\rceil,\lceil W/F\rceil).
$$
Apply the [proper-cut inequality](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees)
to the closures of these components, then restrict to the open.
The retained coordinates give finite fibres. The resulting dimension
is at most three and the total cost is at most $J_{\rm ext}B^3$,
where $J_{\rm ext}=h_*T(s,t)$. This step uses no three-equation
inclusion-exclusion formula.

## Joint maximum and reproduction

Use the [discriminant multiplier](discriminant-caps.md) for an
irreducible quadratic and maximize also over every feasible split
into two linear factors. Use the ordinary linear multiplier at $q=1$
and zero for the empty product. Denote the result by $M_A(d,w,q)$.
The charge is at most
$$
 C_{\rm singular}+\max_{(d,w,q),\ w\le r\le w_0}
 \left[C_{\rm outside}(r)+J_{\rm ext}(d_0-d,r-w)B^3
                     +M_A(d,w,q)B^4\right].
$$
The [verifier](../../../scripts/probes/fourth_order_lists/conditional_eighth.py)
checks 221 terminal cases and 10,840 combinations with initial weight.
It finds the maximum at $(d,w,q,r)=(16,9,2,55)$. Here $(E,F)=(91,43)$,
$h_*=518$ and $M_A=26907645508145/8589934592$.

| Term | Ceiling at the maximum |
|---|---:|
| Outside the exceptional product | 11466293023356211818382608447728645 |
| Deleted factors | 12355138617703258594795205259587898433 |
| Final product | 141622449623104750030056412207728823034 |
| Singular solutions | 100598500209213117966048674154368886 |

Rounding only after summing the exact rational terms gives
$154089653034040577954636048749918818997$. This leaves
$5534587918078474186105776982705488$ below the minimum budget
$154095187621958656428822154526901524485$. Restoring both copies
of the small-component term raises the maximum ceiling to
$159755050803009432564759235237491126703$. At $A-1$ the critical
quotient margin becomes $-169389412374270815191875$. Both controls
concern this choice of certificate. The exact first failure is open.

Run from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/fourth_order_lists/conditional_eighth.py
```
