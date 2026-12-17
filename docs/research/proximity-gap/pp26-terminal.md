# Retaining the last slot within four units of the boundary

For every injective grid of length $2^{30}$ in a prime field of
characteristic at least the BLS scalar prime, every centre and every
positive finite interleaving width, the following are written population
bounds. The second row of each pair records the previous certificate.

| Rate | Agreements at least | List size at most |
|---|---:|---:|
| $1/8$ | 310672158 | 151277744013496098972999561352552196899 |
| [Prior](hermite-eighth.md) | 310672158 | 151619384321865149402462770534465543340 |
| $1/16$ | 204297453 | 152518472111765061025838665423925648400 |
| [Prior](tilted-sixteenth.md) | 204297453 | 152564672333019070050966642745929552394 |

The improvement is a smaller list at the same radius. At tolerance
$2^{-128}$ these counts alone give the same first-failure floors
763069667 and 869444372 as before. The new field cutoffs in the verifier
are arithmetic comparisons of these populations with the budget.
Using a smaller characteristic additionally requires the characteristic
hypotheses in the geometric and interpolation arguments.

## The boundary of the retained graph

Use the [finite Taylor graph](finite-taylor-graph.md) and the
[retained ladder](retained-sixteenth.md#the-last-degree-on-the-ladder).
For an irreducible equation $H$ of last degree $q=2,3,4$, cap the
derivative weight by $w\ge4q+4$, and take a total degree cap $d\ge w+3$,
increasing it if necessary. As there, use ordinary jets and put
$$
 P_i=(d-i,w-4i,q-i),\quad E=(d-1,w-3,q),\quad
 R_*=(d,w+1,q+1),\quad Z_*=(d,w+2,q+2).
$$
Let $\Phi$ denote the symmetric polarization of
$$
 V(t,s,r)=V_4(t,s)-V_4(t-r,s-4r),\qquad
 V_4(t,s)=\frac{5ts^4-(25/12)s^5}{24}.
$$
Define
$$
 T=\sum_{j=0}^{q-1}\frac{\Phi(P_0,\ldots,P_j,E^{[4-j]})}{j!},
 \qquad J=\Phi(P_0,P_1,R_*,E,2E).
$$
For graph lengths and clearing powers $(L,h)=(k+1000,k+396)$ at
eighth rate and $(k+1300,k+600)$ at sixteenth rate the regular
population is bounded by
$$
                         T L^4-J h^4/6.                         \tag{1}
$$
The extra range here is $w=4q+4,4q+5$. In that range one of the
systems in the base-point argument need not be generated everywhere.

Here are the details. On the twelfth-power cover homogenize with slack
variables $a,b,c$ for total, weight and last degree. The slot variables
$V_i$ have degrees $(1,i,0)$ for $i<4$ and $(1,4,1)$ for $i=4$.
Work where each of $(a,V_0),(b,V_1,V_2,V_3),(c,V_4)$ has a nonzero
member. Orbits have dimension three. Every system of scaled degree
$12(t,s,r)$ with $t\ge s\ge4r\ge0$ is generated on this open, by
filling first the last degree, then the remaining weight, then total
degree. This works for all $P_i,R_*,E$, and $E$ lies in the strict
chamber. The ladder numerator identities and the leading coefficient
reductions use only the cap identities of the retained argument.
In particular the leading systems end at $P_{q-1}$ and do not need
$Z_*$. Their Koszul homology vanishes in large diagonal pieces by
the same three growing group counts, so the normalized ladder
coefficient is $T$.

For the subtraction use independent generic polynomials for the
surviving operator-word symbols after differentiation. With
$S=H_z$, $R=\mathcal P H$, $U=\mathcal P S$, $W_1=R_z$,
$B=H_{zz}$, $Z=\mathcal P R$, the equations are
$$
 H=S=R=W_1-U=BZ-U^2=0.
$$
The last has degree $12(2E)$ since $P_2+Z_*=2E$.
If $Z_*$ is unavailable then $c=0$, because with nonzero $c$ one
can supply the whole last degree using $c$ and can fill the weight
as usual. Conversely at $c=0$ the required last degree would cost
$4(q+2)>w+2$ in the extra range. At any such point $Z=0$, so
$U=W_1=0$. Along with $H=S=R=0$ these are five independent value
conditions on a stratum of dimension at most seven. The incidence
bound for the generic fibre is then at most two and excludes an
orbit. This uses no derivative variation of $Z$ on that stratum.

Where $Z_*$ is available, $B=0$ would impose six independent
conditions in dimension eight. With $B\ne0$ the fifth condition
can use $Z$, excluding each boundary divisor by the same orbit
argument. In the affine chart $a=b=c=1$ the systems of $H,S,R,W_1,Z$
all allow independent first derivatives after their values are fixed.
The points are therefore simple and $B$ is a unit there. Diagonal
Koszul differences now count $12^5 J$ affine points exactly. The
[simultaneous jet subtraction](finite-taylor-graph.md#subtracting-simultaneous-weighted-jets)
uses the same parameters of weights $3,1,1,2$. Their ladder costs
still fit those weights, including $BZ-(U+W_1)t_1+t_1^2$ at cost
two. Each cleared coordinate fits level $L$ and vanishes to weight
$h$ there. The inequalities $604(d-1)\ge2401$ and
$700(d-1)\ge4096$ hold even at $d=15$. Comparing the coefficients
in the covered Hilbert bound, then specializing as in the cited
proof, gives (1). The graph degrees used are below $10^{44}$ and
the characteristic guards are unchanged.

## Applying the count

At eighth rate keep all supports, contacts and nine proper-cut
exceptions of [Hermite eighth](hermite-eighth.md). Take the lesser
of (1) and the prior bound for each eligible irreducible constituent
before maximizing over partitions. Use the prior conditioned costs
for $(33,17,3),(23,19,3)$. The maximum among the 2573 terminal
triples moves to $(33,17,3)$. Even without conditioning the ceiling
is 151585238989772473028996224496298346093.

At sixteenth rate keep the [tilted tests](tilted-sixteenth.md) and
the 22 special cases of the earlier enumeration, including the
eighteen direct retained-graph bounds. Use (1) in the ordinary
irreducible prices and hence also in every proper partition.
The maximum among 9516 triples moves from $(60,27,3)$ to
$(51,28,5)$. The savings in the two rows are respectively
341640308369050429463209181913346441 and
46200221254009025127977322003903994.

The next obstruction at eighth rate is real for this estimate.
At $(34,17,3)$, $T=20914435/36$ and $J=5288690/9$, so even before
other charges (1) rounds up to 156753489294476350126814810463922969363,
above the BLS budget by 2658301672517693697992655937021444878.
This is a failure of the sufficient graph test only. At sixteenth
rate the fixed tilted corner at contact 18 has less than a single
normalized unit of slack.

## Exact replay

Run the [verifier](../../../scripts/probes/probe_pp26_terminal.py)
with assertions enabled.

    python3 -B scripts/probes/probe_pp26_terminal.py

It checks 1215 boundary supports, 86 independent fifth differences
of covered lattice counts, both full population enumerations and the
previous proper-cut comparisons. The optional flags
<code>--controls-only</code> and <code>--population-only</code> omit
parts of that replay. The geometry and population arguments are
written mathematics, without end-to-end Lean verification.
