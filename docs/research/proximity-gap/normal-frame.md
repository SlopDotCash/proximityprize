# Tangent frames exclude simultaneous contact through order 40

For the explicit phase-one word of [kernel slicing](kernel-slicing.md),
the simultaneous contact kernel is zero at the following cutoffs.
This holds for **every positive integer multiplicity** $m$ and every
prime $p$ with $2^{30}\mid p-1$.

| Highest allowed slot $r$ | Excluded discounted degree |
|---:|---:|
| 39 | $\Delta<549752581m$ |
| 40 | $\Delta<549542612m$ |

At the target $A=549453955$ both [positive profiles](discounted-jets.md)
therefore need substantial total degree in the slots above $r$.
The result concerns interpolation with simultaneous contact. It leaves
the unrestricted list size open.

## The first nonzero normal coefficient

Work on $\mu_n$ in $F=\mathbb F_p$, with $n=2^{30}$, $h=2^{24}$,
$D=32h-1$, $B=34h-1$. Scaling as in kernel slicing covers any
multiplicative coset. Fix $\zeta$ of order 64 and use
[the locator family](kernel-slicing.md#the-word-and-the-list-inside-the-component)
with $T$ ranging uniformly over 33-subsets of the nonzero residues
modulo 64 summing to 1. Put $L_T(Z)=\prod_{i\in T}(Z-\zeta^i)$,
choose any such locator $R$, and let $H$ be monic of degree $h-1$
vanishing on all but one site above $X^h=1$. Use
$$
 y_a=H(a)R(a^h)/a^h,\qquad
 f_T=H(X)(R(X^h)-L_T(X^h))/X^h .
$$
Each message has $B$ hits. The equal leading and constant coefficients
give an invertible affine correspondence between free locator coefficients
and the parameters $C_T$ in $f_C=H\sum_{i=0}^{31}C_iX^{ih}$.

Suppose $Q\ne0$ in $F[X,Y_0,\ldots,Y_r]$ has
$\Delta(Q)=\max(x+\sum_i(D-i)\alpha_i)<m\Lambda$ over its monomials
$X^xY^\alpha$, where $\Lambda$ is the cutoff in the table. Require
divisibility by $t^m$ at every site under the substitution
$$
 X=a+t,\qquad Y_0=y_a+tU_0,\qquad Y_i=U_{i-1}+tU_i
 \quad(1\le i\le r)
$$
with free $U_i$. Write $j_r$ for the Hasse jet. Over $K=F(X)$ the
first 32 jet rows on $HX^{ih}$ are invertible by Vandermonde on
the distinct $ih$ and triangular multiplication by $H$, since $p>n$.
Thus the coordinate vectors $E_{32},\ldots,E_r$ complement the jet
image of the message space. Expand
$$
 Q\left(X,j_rf_C+\sum_{i=32}^r z_iE_i\right)
     =\sum_\alpha P_\alpha(X,C)z^\alpha .
$$
Choose $P=P_\alpha\ne0$ of least normal degree $e=|\alpha|$, breaking
ties by largest $\sum i\alpha_i$. Write
$$
 x=e/m,\qquad d=\Lambda/(D-r),\qquad
 \lambda=(B-\Lambda)/(B-D+r),\qquad v(x)=(\lambda-x)_+ .
$$
The [mixed Hasse descent](kernel-slicing.md#from-contact-to-common-vanishing)
gives jet multiplicity at least $1+\lfloor m\lambda\rfloor$ at each
trajectory. Taking this coefficient and counting ordinary degrees gives
$$
 \deg_C P<m(d-x),\qquad j_T:=\operatorname{mult}_{C_T}P\ge m v(x).
 \tag{1}
$$
No division by factorials depending on $m$ is needed.

## A tighter estimate for the mean multiplicity

We use $\mathbb E_T j_T\le u\deg_C P$ with $u=0.524294583$.
Here are the extra details beyond the
[flag bound](kernel-slicing.md#a-uniform-multiplicity-bound-on-the-locators).
Exposing roots in uniform order, that argument bounds the multiplier
by the expected maximum conditional inclusion probability over all
remaining sizes $2\le b\le33$ and all available roots. Average first
over phases with their population weights. Randomizing the omitted
exponent by translation makes the available set uniform of size
$M=b+30$. Of the $C=\binom Mb$ remaining choices, let $D_z$ count
those of sum $z$ and $N_{a,z}$ those of sum $z$ containing $a$.

Set $c_0=33/63+10^{-7}$ and $\mu=C/64$. Deleting any one of the
other $b-1$ elements after fixing $a$ leaves a subset determining
the deleted element by its sum. Hence
$N_{a,z}\le J=\binom{M-1}{b-2}/(b-1)$. If $\mu\ge(2/c_0-1)J$, then
for $s\ge0$
$$
 \min((1-c_0)s,(J-c_0s)_+)
 \le (1-c_0)J(\mu-s)^2/(\mu-J)^2 .
$$
The ratio of the left side to $(\mu-s)^2$ increases up to $J$
and decreases from $J$ to $J/c_0$, as differentiation shows.
The actual sum has weight $D_z/C$, canceling the denominator of
the conditional probabilities. Applying the inequality at $s=D_z$
bounds this layer's expected positive excess above $c_0$ by
$$
 \frac{(1-c_0)J\operatorname{Var}(D_z)}{\mu(\mu-J)^2},
 \qquad
 \operatorname{Var}(D_z)=
 \frac{C^2}{64}\sum_{i=0}^{\min(b,30)}
 \frac{\binom bi\binom{30}i}{C}e_i-\mu^2 .
$$
The variance uses an independent uniform $z$. Two random choices
differ by disjoint $i$-sets with the displayed hypergeometric weights,
and $e_i$ is the probability those disjoint sets have equal sum.

For $b\ge3$ take the smaller available estimate between this one
and the flag bound using $N_{a,z}-c_0D_z$. For $b=2$ use the
unique-pair count there. The sum $E$ of these excesses satisfies
$c_0+E<0.524052104$. Multiplication of exponents by odd units
permutes the conditional inclusion problems transitively over odd
phases. This is purely a symmetry of subset counts. Hence phase 1
has multiplier at most $c_0+E/\Pr(\text{odd phase})<u$.
By (1) we need
$$
 x_0:=\frac{\lambda-ud}{1-u}<x<d,\qquad
 \mathbb E_T j_T/m<u(d-x).                                    \tag{2}
$$

## Contact along a tangent frame

Delete a single root from $T$ and write $W$ for the remaining
degree-32 locator. Select the $32h$ hits over its roots and the
$h-1$ common roots of $H$. A regular variation $v$ at $a$ can be
obtained by increments of the free variables precisely when
$$
 \sum_{i=0}^r(-t)^iv_i\equiv0\pmod{t^{r+1}},\qquad t=X-a.       \tag{3}
$$
Indeed, solve for increments backwards from the last slot, leaving
the last free increment to absorb a multiple of $t^{r+1}$.
For a genuine jet the functional returns the value at $a$ modulo
$t^{r+1}$ by Taylor expansion.

Suppose there is a $K$-basis of the 32-dimensional jet image satisfying
(3) at all selected hits, with Laurent entries in slot $i$ having
exponents between $-r$ and $D-i+(L+1)h$. Substitute the trajectory
$j_rf_T$ plus a generic combination of this basis times a scalar
variable $\tau$, plus the normal terms as before. The coefficient
$G$ of $\tau^{j_T}z^\alpha$ is nonzero over the field of generic
parameters, since the basis change is invertible and the first nonzero
homogeneous part of the translated $P$ has degree $j_T$.

At a selected hit with $H(a)\ne0$, add to each normal vector a local
multiple of $j_rH$ making (3) hold, possible since the functional
on this jet gives $H(a)$ modulo $t^{r+1}$. The change shifts $C$ by
terms linear in $z$, preserving all normal coefficients of degree $e$
because the lower ones vanish identically. The trajectory itself is
in the chart at a hit. Thus $\operatorname{ord}_a G\ge m$.
At a common root use $tE_i+E_{i+1}$ for $32\le i<r$ and $tE_r$
instead. These satisfy (3), and the extracted coefficient is $t^eG$.
Any other contribution requires strictly higher original index sum
at the same normal degree. Thus $\operatorname{ord}_aG\ge m-e$ there.

The factor $X^{rj_T}$ clears all poles without losing selected roots.
Normal factors consume at least $D-r$ each, and each tangent factor
costs at most $(L+1)h$ extra. Therefore
$$
 m(33h-1)-e(h-1)\le\deg(X^{rj_T}G)
 <m\Lambda-e(D-r)+j_T((L+1)h+r).
$$
In particular
$$
 j_T/m\ge K_L(x):=
 \frac{33h-1-\Lambda+(D-r-h+1)x}{(L+1)h+r}.                 \tag{4}
$$

## Constructing the frame

Write $W(Z)=\sum w_iZ^i$ with zero coefficients outside $[0,32]$.
Set $c=r-31$ and $M_{k,i}=w_{i-k}$ for $0\le k<c$, $0\le i\le r$.
Call $W$ good at length $L$ if every consecutive $L$ columns have
rank $c$. Under this condition
$$
 M\operatorname{diag}(1,Z,\ldots,Z^r)p=0
$$
has 32 independent polynomial solutions of degree at most $L$.
Take a kernel basis of the first $L$ columns of $M$, then express
each next column by the previous $L$. For each resulting relation
ending at index $j$, multiply its nonzero entries at $i$ by $Z^{j-i}$.
This common diagonal change and individual rescaling retain independence.

For each such $p$ solve $p_i=\sum_{a=0}^r a_a\binom{i+a}r$ and
set $C(S)=\sum a_aS^a$. The matrix has unit anti-diagonal and zeros
above it. The equations say the Taylor coefficient at 1 of order $r$
of $S^kW(ZS)C(S)$ vanishes for $0\le k<c$, after canceling $Z^k$.
Successive tests remove Taylor orders $r$ down to 32. Thus
$$
 W(ZS)C(S)\equiv\sum_{i=0}^{31}b_i(Z)S^i\pmod{(S-1)^{r+1}},
 \qquad \deg b_i\le32+L.
$$
The vectors remain independent over $F(Z)$ since $W(ZS)$ is a
unit in that truncated ring over $F(Z)$. Substitute $Z=X^h$ and take
$$
 v_\ell=\sum_{i=0}^{31}(X^h)^{-i}b_i(X^h)(HX^{ih})^{[\ell]} .
$$
Independence follows by field extension, diagonal scaling and the jet
rank. Exponents range from at least $-\ell$ to at most
$(32+L)h+h-1-\ell=D-\ell+(L+1)h$. At $a$ the functional in (3)
returns $H(a)\sum_i b_i(X^h)(a^h/X^h)^i$ modulo $t^{r+1}$.
This vanishes at common roots and also when $W(a^h)=0$ by the
identity with $S=a^h/X^h\equiv1\bmod t$. This proves the frame claim.

## Exceptional windows

The condition can fail, for instance for the odd exponents giving
$W=Z^{32}+1$. Start with a uniform 32-subset of **all** 64 roots.
For $L\ge c$ put $t=L-c+1$. In the ranges below the probability of
failure is at most
$$
 E(r,L)=\sum_{i=1}^{r-L}
 \frac{\binom Lt\binom{32}t}
 {\binom{32-\min(i-1,r-i-L)}t\binom{32+t}t}.                 \tag{5}
$$
The two end windows have rank $c$ by the nonzero outer coefficients.
Failure at an interior start $i$ gives a nonzero polynomial $F_0$
of degree at most $c-1$ from a row dependency, with
$$
 WF_0=U+Z^{i+L}V,\qquad \deg U\le i-1,\quad \deg V\le r-i-L .
$$
Both parts are nonzero since $i\le r-L\le31$ and the order at zero
is at most $c-1$. Fix one witness per failed locator. At most
$g=\min(i-1,r-i-L)$ roots of $W$ are common roots of $U,V$.
Delete $t$ other roots in at least $\binom{32-g}t$ ways and write
$W=W_0C$. For a fixed surviving $W_0$ choose a reference completion
$C'$ and its witness $F'_0,U',V'$. Cross multiplication gives
$UC'F'_0=U'CF_0$, since both low parts have degree at most
$i-1+t+c-1=i+L-1$. On each deleted root $U$ is nonzero, so every
possible deleted set lies in the roots of $C'F'_0$, at most $L$.
Counting at most $\binom{64}{32-t}\binom Lt$ pairs and dividing
by $\binom{32-g}t\binom{64}{32}$ gives the summand. Take the union
bound over starts.

## Transferring to the explicit phase

Identify $W$ with its exponent set. Translation preserves the window
ranks since scaling all roots multiplies rows and columns by nonzero
scalars. Define $J(W)$ to count ordered distinct $x,a$ outside $W$
with
$$
 \sum W+x-33a=1\pmod{64}.
$$
Then $T=(W\cup\{x\})-a$ has phase one and omits zero. This gives a
bijection from triples $(W,x,a)$ to such a $T$, a distinguished
member $x-a$ and an arbitrary translation $a$. Thus the failure
probability for a uniform phase-one $T$ followed by a uniform deletion
equals $\mathbb E[J\,1_{\rm bad}]/\mathbb E J$ under uniform $W$.

The exact first two moments are
$$
 \mathbb E J=\frac{444157897778528}{28655348233771},\qquad
 \mathbb E J^2=\frac{698591352307419136}{2836879475143329},
 \qquad \frac{\operatorname{Var}J}{(\mathbb E J)^2}<\frac1{40}.
$$
To count each moment translate the first omitted exponent $a$ to
zero and multiply by 64. For each $x=1,\ldots,63$ count sets of size
32 with sum $1-x$ avoiding $0,x$. For the second moment also sum
over second omitted exponents $b$ and exclude $b,y$ where
$y=x+33b\bmod64$, skipping $y=b$. Other overlaps are allowed.
Divide each total by $\binom{64}{32}$. To exclude one additional
exponent $z$ from subset counts by size and sum, compute the new
count at $(i,s)$ as the old count there less the new count at
$(i-1,s-z)$, in increasing size order.

For uniform failure probability $q\le E=E(r,L)$, Cauchy–Schwarz
on the centered indicator bounds phase-one failure by
$q+\sqrt{q(1-q)/40}$. Each row below satisfies
$1-p-E>0$ and $(1-p-E)^2>E(1-E)/40$. This suffices for every
$q\le E$ since $(1-p-q)^2/(q(1-q))$ decreases on $0<q<1-p$.

| $r$ | $L$ | $E(r,L)$ | Lower bound $p$ for phase-one success |
|---:|---:|---:|---:|
| 39 | 11 | $4292/7803$ | $7/20$ |
| 40 | 12 | $2146/2601$ | $5743/50000$ |
| 40 | 13 | $42302/107559$ | $1/2$ |

## Combining the bounds

For a fixed order list the lengths increasingly as $L_i$ with
success bounds $p_i$, starting with $p_0=0$. Success events are
nested, and $K_L(x)$ decreases in $L$ on $[x_0,d]$. For each pair
of trajectory and deletion take the better of (1) and the bound
(4) at the shortest successful length, using (1) alone if none
succeeds. Summation by parts against the cumulative success
probabilities gives
$$
 \mathbb E_T j_T/m\ge v(x)+
 \sum_i(p_i-p_{i-1})(K_{L_i}(x)-v(x))_+ .
$$
The right side strictly exceeds $u(d-x)$ throughout $[x_0,d]$
at each listed cutoff, contradicting (2). The verifier tests both
endpoints, $\lambda$ and each crossing $K_L(x)=\lambda-x$ in the
interval. These suffice by piecewise linearity and positivity of
$K_L$. Lower orders embed by ignoring extra slots. The estimate
$E(41,12)=880/357$ gives no useful success bound for that window.

For $r<s<D$ at cutoff $A$, extract a coefficient of maximal total
degree $t$ in $Y_{r+1},\ldots,Y_s$, breaking ties by largest index
sum with multiplicity. As in [kernel slicing](kernel-slicing.md), the
matching free-variable coefficient is the low chart times the local
parameter to power $t$. Any other source would require higher index
sum. For $t<m$ this gives contact at least $m-t$, so
$(m-t)\Lambda<mA-(D-s)t$. Thus $t>(\Lambda-A)m/(\Lambda-D+s)$,
also true for $t\ge m$. The table gives integer lower bounds. Keeping
all coefficients at or above the bound is injective on the kernel
by linearity.

| Highest slot $s$ | $m$ | Degree above 39 | Degree above 40 |
|---:|---:|---:|---:|
| 524,200,000 | 1,790,800,000,000,000 | 995,713,446,710 | 295,726,065,100 |
| 529,000,000 | 1,829,200,000,000,000 | 1,008,055,281,147 | 299,390,542,465 |

Run the [exact verifier](../../../scripts/probes/normal_frame.py)
with assertions enabled.

    python3 -B scripts/probes/normal_frame.py

It also builds the order-40 frame for exponents $1,\ldots,32$
after deleting 49 from a phase-one set in three example fields.
It checks the high Taylor coefficients as polynomial identities
and witnesses rank 32 on the low coefficients at $Z=2$. These
examples check the construction independently of the uniform count.
