# A dual contact test at rate one sixteenth

For $n=2^{30}$, $k=2^{26}$ and any injective grid over a prime field
$p\ge P_{\rm BLS}$, the list at **204,297,571 agreements** has size
at most $\lfloor p/2^{128}\rfloor$ for every centre and every positive
interleaving width. Thus **869,444,253 errors** are safe and the first
failure is at least **869,444,254**, gaining 9,976 errors over
[the retained quartics](retained-sixteenth.md). This is a
computer-assisted written result. The exact crossing remains open.

Set $A=204297571$, $D=k-1$, $\gamma=A-D+4$. We use the packed scalar
reduction and [primary cylinder](primary-cylinder.md) as before.
Four irreducible terminal cases need a new auxiliary. Contact-dependent
orders allow each case to use one shift, with the same choice for all
the words on the regular part of the factor.

## The dual comparison

Let $G$ be the primitive equation of a terminal factor, of total jet
degree $d$, derivative weight $w$, fourth-slot degree $q$ and degree
$\mu$ in the positive slots together. Write its discounted degree as
$\Delta=dD-w+e$ with $e\ge0$ and put $B=dD-w+\gamma$. The forward
orders $g_a$ of $G$ at the received marks are common to the entire
list. On any chosen $A$ hits of a regular word the separant gives
$\sum_{a\in I_f}g_a\le B+e$.

For an integral shift $\alpha\ge0$ and integer $b$ use the
[stopped chain](stopped-quotient.md) with
$$
 m_{ja}=(b-(\alpha+j)g_a)_+,\qquad L_j=bA-(\alpha+j)(B+e).
$$
The site orders on each hit set sum to at least $L_j$. Also
$m_{j+1,a}=(m_{ja}-g_a)_+$ and $L_j-\Delta=L_{j+1}+\gamma$.
These are precisely the local injection and global width identities
for division by $G$.

For starting caps $(W,v,c,X)$ on weight, total degree, last degree
and positive degree, take step caps
$$
 (W_j,v_j,c_j,X_j)=(W-jw,v-jd,c-jq,X-j\mu).
$$
With no positive cap use $X=W$ and zero drop throughout, since the
weight alone enforces $x\le W_j$ on positive length $x$. Let $R_j(y)$
be the exact [enlarged local rank](triangular-contact.md#formula)
at these caps, zero for $y\le0$. Let $F(e)$ bound from below the
initial global dimension minus the global dimension at the stop $J$
and all intermediate width losses. If no comparison before the stop
yields a proper equation then
$$
 F(e)\le\sum_a C(g_a),\qquad
 C(g)=R_0(b-\alpha g)-R_J(b-(\alpha+J)g).
$$
The terminal rank enters with a minus sign, so its equality proof
matters. If several shifts are tried on the same factor, a sufficient
dual test with nonnegative weights $\lambda_i$ is
$$
 \sum_i\lambda_i F_i(e)>n\max_{g\ge0}\sum_i\lambda_i C_i(g).
$$
Indeed summing the failed inequalities would contradict this strict
bound. A successful shift produces one equation on the whole regular
population. In the schedule below one nonzero weight suffices.

### Global dimensions and losses

For the shifted tests use a reference total cap $V=62000000$ even
at the terminal step. At a given positive support $(W,c,X)$ let
$N_+$ count positive tuples of length $x$ and derivative weight
$p'$ with $x\le X$, $p'\le W$ and last exponent at most $c$.
Let $U_+$ sum $p'$ on them. Write $Z,P,U$ for the sums of
$1,t,p'$ over all monomials through total degree $t\le V$.
The differences from the corresponding values at $V-1$ give
$N_+$ and $U_+$ since $V>W$.

At strict cutoff $L$ write $y=L/D$ and $a=y-V$. We check
$DW\le L$ and $L+W\le Dv$ for the actual total cap $v$ at both
ends of the chain. Thus all contributing widths fit. First omit
the derivative discount. For a fixed tuple, with $z=y-x\ge0$,
$$
 \sum_{i\ge0}(z-i)_+
 =\tfrac12(z(z+1)+\{z\}(1-\{z\})).
$$
Here $i$ counts ordinate factors. Summing the quadratic part and
multiplying by $D$ gives
$$
 Q(L)=D\left(VZ-P+\frac{a(2Z-N_++aN_+)}2\right).
$$
Now restore the discount, so each width is $(L-Dt+p')_+$.
Each tuple has at least $y-x$ already positive widths receiving
the full discount and at most $y-x+1+W/D$ potentially positive
widths. Consequently the global dimension lies between
$$
 S^-(L)=Q(L)+U+(a-1)U_+,\qquad
 S^+(L)=Q(L)+DN_+/8+U+(a+W/D)U_+ .
$$

For $1\le j\le J$ let $Z_j^+,X'_j$ sum $1,x$ over positive tuples
with caps $W_j,c_j,X_j$. The verifier checks $DW_j\le L_j$ by
affinity at the endpoints in $j$ and $e$. Dropping the total cap
and raising the discounted cutoff to $L_j+W_j$, the
[width integral](stopped-eighth.md#counting-a-chain) gives
$$
 \mathcal L=\frac{\gamma}{2D}\sum_{j=1}^J
 ((2D+2L_j+2W_j+\gamma)Z_j^+-2DX'_j).
$$
This is affine in $e$. The [omitted-corner formula](decreasing-cap.md#decreasing-the-cap)
applies throughout since $W_j\ge4(c_j+1)$,
$0<W_j-X_j<3(c_j+1)$ and $2X_j\ge W_j$ hold at both endpoints.
Thus $Z_j^+,jZ_j^+,X'_j$ have degree at most five on each residue
modulo twelve and can be summed by Newton differences.

Use $F(e)=S_0^-(L_0)-S_J^+(L_J)-\mathcal L$. Its quadratic
coefficient is
$$
 \frac{\alpha^2 Z_0^+-(\alpha+J)^2 Z_J^+}{2D}<0,
$$
checked separately for every positive cap. Testing $0,E$ covers
$[0,E]$ because the local rank difference is independent of $e$.

### Exact contact costs

It suffices to check $0\le g\le d+w$ by the
[primitive equation bound](top-jet-contact.md#two-applications-and-the-formal-boundary).
The two degrees in each row below use the same contact costs.
For any local order $m$ used here the physical total cap is at least
$W+m$ with the corresponding weight cap $W$. All higher monomials
already have at least $m$ ordinate factors. Thus the total cap does
not affect enlarged ranks in this range.

The following subtraction speeds up the check over positive caps.
Assume $X<W$ and $5(2X-W)\ge4m$, verified on every call. With
$R_\infty$ the enlarged rank without a positive cap, we have
$$
 R_\infty(m)-R_X(m)=
 \sum_{r=0}^{\min(c,\lfloor(W-X-1)/3\rfloor)}
 P_*(W-X-1-3r)Q_*(m,c-r)
$$
where
$$
 P_*(h)=\sum_{a=0}^{\lfloor h/2\rfloor}\binom{h-2a+2}{2},
 \qquad Q_*(m,C)=\sum_{i\ge0}(m-4i-\min(i,C))_+ .
$$

Indeed in the [triangular formula](triangular-contact.md#formula)
write $i$ for the ordinate exponent and $C=c-r$. A promotion by
$\delta$ uses $u=\max(\lceil\delta/4\rceil,\lceil(\delta-C)/3\rceil)$
ordinate factors. The lost promotions are exactly those with
$x+u>X$. Increase the exponent of $Y_1$ by $u$, keeping $i$
fixed. This yields an omitted positive tuple, since the weight
slack was at least $u$ and the reference total cap is ample.

Conversely, for any omitted tuple of length $x'>X$ its first
positive exponent satisfies $i'_1\ge2x'-W>2X-W$. Take any
$\delta\ge1$ with $u\le i$ and $i+\delta\le m$. Then
$\delta\le4i$, hence $\delta\le4m/5\le i'_1$. Subtracting $u$
from $i'_1$ leaves weight slack at least $u$ and makes both
additional promotion costs zero in the triangular tests.
This inverts the map, counting
$\min((m-i)_+,3i+\min(i,C))$ lost promotions per omitted tuple
at exponent $i$. Subtract these from the lost baseline $(m-i)_+$
to obtain $Q_*$. At fixed $r$ write $x'=X+1+l$. The condition
$l+j+2a\le W-X-1-3r$ on $l$ and the second and third positive
exponents $j,a$ gives $P_*$, with $i'_1$ forced and nonnegative.

Splitting where $c-r$ falls below $\lfloor m/5\rfloor$ gives
polynomials of degree at most five on each residue modulo four.
The verifier recomputes the uncut ranks, performs this subtraction,
and checks selected values directly by triangular promotion counts
at the physical caps.

## Schedule

Use the [finite sixteenth-rate tests](finite-sixteenth.md#interpolation-and-deletion)
through Middle with the following supports. At each stage delete a
missed factor whenever the remaining product dominates a tested
triple coordinatewise, then restart.

| Stage | $m$ | $W$ | $v$ | $c$ | $X$ |
|---|---:|---:|---:|---:|---:|
| Primary | 1962 | 2813 | 5943 | 414 | unrestricted |
| Early | 1100 | 1590 | 3355 | 235 | unrestricted |
| Middle | 16207 | 23161 | 49749 | 3202 | unrestricted |
| Late | 3000000 | 4386600 | 9135000 | 643374 | 3729966 |

Primary uses multiplicity 15 and cutoff $398861940503$, leaving
margin $49251831$. The two Early tests and 145 Middle tests have
minimum margins $103235050337748655365$ and
$1797935108036761210982022744$ respectively. This gives 9,798
triples within $(139,35,7)$.

For Late take the [original 25 tests](../../../scripts/probes/fourth_order_lists/finite_sixteenth.py)
and change the first coordinate as follows.

| Original triple | New degree |
|---|---:|
| (61,27,3) | 65 |
| (54,28,3) | 58 |
| (48,29,3) | 53 |
| (58,27,4) | 61 |
| (52,28,4) | 55 |
| (46,29,4) | 48 |
| (51,28,5) | 52 |

Add $(58,27,5),(46,29,5),(51,28,6)$. Run the
[complete comparison](retained-sixteenth.md#deletion-and-accounting)
with uniform order $m$, cutoff $mA$, excess lower bound zero and
positive drop $\lceil w/4\rceil$. This underestimates the actual
drop even on dominating products. Increasing any degree or excess
only shrinks the supports or decreases the integrated loss. The
smallest margin divided by $mZ$ exceeds 96 at $(48,29,4)$.
The verifier recomputes that loss by counting the quotient index
as a lattice coordinate in addition to the residue-class summation.

Among 9,516 surviving triples, 22 dominate some original Late test.
At any of these 22 a reducible product is retained and counted by
a proper partition. Eighteen irreducible cases are covered by graphs
below. In the remaining four irreducible cases use $q=4$, physical
starting cap $v=V=62000000$, stop $J=60000$, and
$b=19957000+h\alpha$. Each row covers both $d=d_0$ and $d=d_0+1$.

| $d_0$ | $w$ | $W$ | $c$ | $X$ | $h$ | $\alpha$ |
|---:|---:|---:|---:|---:|---:|---:|
| 53 | 28 | 28820000 | 4250000 | 25000000 | 18 | 174465 |
| 59 | 27 | 29740000 | 4346000 | 25400000 | 20 | 178500 |

Put $E=(d_0+2-d)D$. For $0\le e\le E$ run the shifted test
at every integer $\lceil(w-4)/3\rceil\le\mu\le w$.
Indeed a monomial of weight $w$ has at most four last factors,
so $w\le3\mu+4$. The verifier checks each terminal cap independently.
For $e\ge E$ run the full Late chain on the Late support at
uniform order $m$, with the actual degree $d$, excess lower bound
$E$ and positive drop $\lceil(w-4)/3\rceil$. Its loss is
nonincreasing with excess and there is no terminal rank to subtract.

| Triple | Shifted lower bound | Complete lower bound |
|---|---:|---:|
| (53,28,4) | 0.11 | 3388 |
| (54,28,4) | 1500 | 3388 |
| (59,27,4) | 1390 | 4800 |
| (60,27,4) | 3300 | 4800 |

These are margins rounded down after division by $20000000Z$ on
the shifted support or by $mZ$ on Late. The tightest shifted case
has $\mu=22$, $g=18$ and zero excess.

## Population

Use [the earlier charges](finite-sixteenth.md#charging-the-trajectories)
with the new $A$ and supports. For a retained triple $(d,w,q)$
the three deletion pairs remain $(396-d,187-w)$, $(168-d,43-w)$
and $(139-d,35-w)$. They bound the summed degrees of factors
removed at each stage since the retained product divides the
product entering that stage. The verifier checks 238,396 cofactor
inequalities. The empty product adds zero regular charge.

Keep the previous partition recursion for all products surviving
the original tests. For each of the 22 extra triples a proper
partition has a constituent of last degree at most $\lfloor q/2\rfloor$.
Enumerate that constituent first and apply the full recursion to
the remainder. For the irreducible case use one of the following
two bounds.

* For cubics take $61\le d\le64$ at $w=27$, $54\le d\le57$
  at $w=28$ and $48\le d\le52$ at $w=29$. For quartics take
  $(58,27,4),(52,28,4),(46,29,4),(47,29,4)$. Include also the
  quintic $(51,28,5)$. Apply the
  [retained graph](retained-sixteenth.md#the-last-degree-on-the-ladder).
  All directions $P_i,E,R_*,Z_*$ of that calculation satisfy
  $t\ge s\ge4r\ge0$ and the diagonal $E$ is strict. Set $t_q=0$
  and sum in $T_*$ through index $q-1$. The reduction and
  differentiation identities hold for $1\le i\le j<q$, including
  $j=4$ in the quintic. There the last coefficient space is
  reduced modulo five generic forms $C_0,\ldots,C_4$. The same
  Koszul argument gives an eventually constant dimension by five
  differences, and summing the four fraction exponents supplies
  the factor $1/4!$. The five base equations work in each case
  because $P_2+Z_*=2E$ and the systems used for independent first
  derivatives still contain all linear monomials.
  Thus the charge is $(k+1300)^4T_*-(k+600)^4J_*/6$ with $J_*$
  the base polarization. The verifier checks every polarization by
  direct covered lattice differences at levels 13 and 19.
* On each of the four shifted cases either the regular population
  is empty or one auxiliary cuts the irreducible equation properly.
  All its monomials have total degree at most $62000000$ and
  derivative weight at most $29740000$ on either excess branch.
  On the ordinary [separant ladder](separant-ladder.md) take
  $b_*=\max(\lceil62000000/(d-1)\rceil,\lceil29740000/(w-3)\rceil)$.
  By the [proper intersection calculation](graph-sixteenth.md#charging-the-final-intersection)
  the three-dimensional cycle costs at most
  $b_*T_{\rm ladder}(d,w,q)(k+80)^3$. Here $b_*\le1239167<k-2600$.
  Use the empty terminal pair for all preceding charges since no
  regular factor remains.

We have $6A\ge n$, $8(A-k)\ge n$, $0<A-D<n/4$ and
$700(d-1)\ge4096$ on the eighteen retained graphs. The raw starting
caps including twice the primary caps are below $k-2600$, and
$4096\cdot10^{44}<2^{250}<p$ covers the cycle and cut bounds.
The maximum occurs at $(60,27,3)$ with ceiling
$153827071175726885661370555862846956108$, leaving
$268116446231770767451598664054568377$ below the minimum sponsor
budget. Run the [exact verifier](../../../scripts/probes/fourth_order_lists/dual_sixteenth.py)
from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/dual_sixteenth.py
