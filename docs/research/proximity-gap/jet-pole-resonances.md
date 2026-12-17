# Squarefree poles in the second derivative at half rate

At $722375000$ agreements the number of regular listed words on **one**
equation in the class below is at most
$$
 145715787859537152196771179870888321280
 <146759943553630590310599705471681762236.
$$
The second number is the [residual population requirement](residual-synthesis.md).
The proof is written, with exact checks of the local rank tests and
the numerical comparison. It imposes no restriction on multiplicities
of factors independent of the second derivative.

Use the [movable branch setting](movable-branches.md), including its
characteristic, packing, degree and length assumptions. Explicitly, take
a single centre, arbitrary positive finite width, an injective grid over
a prime field $p\ge P_{\rm BLS}$, $n=2^{30}$, $k=2^{29}$, $D=k-1$,
$L=k+4$, $A=722375000$ and the packed field with $x$ adjoined, $K$.
Use ordinary jets $y,v,h,s$ of orders zero through three.
Take a primitive jet equation irreducible over $K$, linear in $Y_4$,
of exact jet degree $24\le d\le27$, exact weight eleven and discounted
degree $\Delta\le31275506287$. Every weight-eleven monomial must have
at least six positive slots counted with multiplicity. Normalize the
equation to $24 B Y_4-C=0$. Assume $B$ omits $s$ and is squarefree
in $h$ over $K(y,v)$. Here $b=\deg_h B$ is at most three. For $b=0$
the [first-two-slot result](linear-denominator.md) already suffices.

Count distinct degree-below-$k$ solutions with $B$ nonzero on the
trajectory and at least $A$ hits. Use $A$ marks per word with the
[forward orders](saturated-contact.md) $g_a$ and deficit
$u=\Delta+A-D+4-\sum g_a$. For increasing $d$ use
$U=(10,8,5,3)\cdot10^6$, respectively. The
[all-grade cofactor bound](linear-denominator.md#4-including-every-deficit)
handles $u\ge U$. For $u<U$ a nonzero shift-32 determinant of
$I_2,I_3,J_4$ of respective sizes $4U,6U,6U$ suffices by the
[four-coordinate count](movable-branches.md#cubic-growth-at-every-grade).
That count only needs $B_s=0$ once nonvanishing holds.

Assume henceforth all three vanish in the function field. By the
[branch theorem](movable-branches.md), in ordinary coordinates
$$
 \mathcal D=D_0+s\partial_h+F\partial_s,\quad
 D_0=\partial_x+v\partial_y+h\partial_v,\quad
 F=(C_2s^2+C_1s+C_0)/B=a s^2+b_1s+c .
$$
Here $\deg_h C_1\le3$ since $sh^4$ has length five, and
$\deg_h C_0\le5$. Denote the normalized partials by
$B_*=-F_s/4,C_*=-F_h/12,E_*=-F_v/24$. In particular
$I_2=C_*-(B_*^2+\mathcal D B_*)/2$ and
$I_3=E_*-B_*C_*+B_*^3/3-\mathcal D^2 B_*/6$.

## 1. Two consequences of vanishing

Use the [Taylor column argument](linear-denominator.md#3-what-a-vanishing-determinant-forces).
For clarity, in the shifted square use columns $t^j$ for $0\le j\le r+30$
and $t^j\mathcal T(g)$ for $0\le j<r$, where $r$ is the determinant
size and $\mathcal T$ the Taylor map. Use the first $2r+31$ rows.
The following details matter when passing to special initial data.

* Translate the powers to $(x+t)^j$. At the first singular square
  prefix, applying $\mathcal D-\partial_t$ to the relation and
  dropping the last row proves its coefficients are constants of
  $\mathcal D$. Thus $g$ is rational in $x$ over those constants
  of height at most $M=10^8$ (maximum numerator or denominator degree).
  Powers alone are independent by differentiation.
* Consequently **all** maximal minors of $t^j,t^j\mathcal T(g)$
  with $0\le j\le M$ on the first $10^{14}$ rows vanish. They
  vanish on every regular specialization. They also pass to a top
  symbol when a grading bounds derivative increments, because in each
  permutation the same sum of row indices minus column shifts occurs.
  On any such trajectory there is a rational comparison of height
  at most $M$ after cross multiplication, since polynomial columns
  alone are independent. Constant rescaling of time or observable
  preserves this assertion.
* For initial data over a Laurent field in $\epsilon$ with rescaled
  observable integral, normalize the denominator to minimum valuation
  zero. The numerator is then integral by coefficient comparison.
  Successive division by the leading denominator gives the corrections
  through order seven as rational functions of time to precision at
  least $10^{14}-8M$, of heights at most $8M$. Indeed at order $i$
  the denominator divides the leading denominator to power $i+1$,
  and each division loses at most $M$ Taylor orders.
* Expansions about time 1 use truncated powers and logarithms. If a
  nonzero multiple of $t^m$ agrees with a rational function to this
  precision, applying $t\partial_t-m$ and clearing gives a polynomial
  identity by degree. Order at zero makes $m$ an integer in the
  field of absolute representative below $10^{10}$. Likewise a
  nonconstant polynomial in $\log t$ of degree at most two with
  small rational coefficients cannot be rational to this precision.
  Divide by the top coefficient and differentiate. The next coefficient
  acquires a nonzero residue at zero and the degree in the logarithm
  drops. Repeat if needed. Even three tenfold increases in height and
  precision loss starting at $10^9$ fit. All orders used are below $p$.
* For a leading derivation $\delta$ with $\delta g\ne0$, the
  untranslated square gives a rational $w$ with $\delta w=1$.
  In fact ordering by $j$ gives a first singular prefix ending at
  $j>0$. The coefficient of the last column's predecessor has
  derivative $-j$. For $\delta Y=K_0(z),\ \delta z=V(z)/Y$ and
  $g=f(z)/Y^2$, homogeneity in the rows of Cramer's rule gives
  $w=YG(z)$ with $VG'+K_0G=1$. In these models all degrees are
  at most two, and $N=2r+31<2\cdot10^8$. Entry degrees after removing
  homogeneous powers are at most $2+2N$, so the height is below $10^{22}$.

## 2. The highest power of s

Each root $\phi$ of $B$ is separable over $K(y,v)$. At $H=h-\phi$
put $z=\mathcal D H=s-D_0\phi$. We have
$$
 \mathcal D z=V(z)/H+W(H,z)
$$
with $W$ regular at zero. The residue is nonzero by irreducibility.
If it is affine or constant, the [scalar simple-pole proof](affine-third.md#simple-poles)
applies unchanged. The two families of columns now have the shifted
ranges of §1, still consecutive within each family, the same height
bounds hold, and regular terms of $F$ do not change the pole symbol.
Thus every $V$ is quadratic and $a$ has all $b$ poles.

We prove that $a$ is proper and either its residues are in the prime
field or it has just one pole. Filter by degree in $s$. The top
derivation is $\delta=s\partial_h+a s^2\partial_s$ over $K(y,v)$,
and the top $I_2$ is $s^2 f$, $f=a_h/6+a^2/8$.
If $a=-R_h/(jR)$ for some nonzero rational $R(h)$ and integer
$0<|j|<2\cdot10^8$, the claim follows by factorization. Otherwise
$f\ne0$ (a pole would have residue $4/3$ if $f=0$, with no polynomial
part by comparison at infinity). Also $f_h+2af\ne0$. The slice
is $w=\tau(h)/s$ with $\tau_h-a\tau=1$ by homogeneity.

Translate powers to $(w+t)^j$ as in §1. A first dependence has
$\delta$-constant coefficients, homogeneous in $s$ by Cramer's rule.
A coefficient $s^jR(h)$ with $j\ne0$ contradicts the preceding
alternative, while one of degree zero is independent of $h$ by
height. Indeed iteration on $s^i f$ uses $f_h+iaf$. Clearing a
denominator of $a$ to power $2(N+4)$ gives degrees at most
$200(N+4)$ per entry, so $\tau$ has height below $10^{22}$.
After translation one also clears its denominator to power $N$,
giving heights below $10^{40}<p$. Equal degrees therefore require
$\tau^2 f$ independent of $h$. But
$$
 24\tau^2 f=4\tau\tau_{hh}-\tau_h^2-2\tau_h+3 .
$$
At a pole of order $j>0$ the leading multiplier is $4j(j+1)-j^2$,
and at polynomial degree $j>1$ it is $4j(j-1)-j^2$. Both are
nonzero by the height bound. Thus $\tau$ is affine and the existence
of a pole gives the single proper fraction assertion.

Consequently $\deg_h C_2\le b-1$. For prime-field residues group
the roots of each primitive irreducible factor $P_i$ over $K[y,v]$.
Its conjugate roots have the same residue $\alpha_i$, so
$a=\sum\alpha_i(P_i)_h/P_i$. This has no pole at a factor independent
of $h$ and $\mathrm{wt}(C_2)\le\mathrm{wt}(B)-2$.

For $b=1$ we also have $\deg_h C_1\le2$. Otherwise at large $h$
give $h,s$ degrees $1,3$. The top field of increment two has
$h'=s,\ s'=\alpha s^2/h+\beta h^2s$ with $\beta\ne0$.
In $Y=h^{-2},z=s/h^3$ it gives $K_0=-2z$,
$V=(\alpha-3)z^2+\beta z$ and $I_2$ symbol $f(z)/Y^2$ with
$$
 f=(\alpha^2/8-\alpha/6)z^2+(\alpha/8+1/12)\beta z-\beta^2/32 .
$$
A zero symbol derivative would require $((\alpha-3)z+\beta)f'=-4f$. The
constant term forces $\alpha=1/3$ and then the top term forces
$\alpha=1$. The required slice is impossible at zero, where a pole
of $G$ gives a higher term from $\beta z G'$ and a regular $G$
gives zero.

## 3. Local pole alternatives

We reuse $B,C$ locally for the first two normalized partials and
$A$ for the leading coefficient of $V$. The three alternatives are
$$
 V=Az^2,\qquad V=c_0-z^2\ (c_0\ne0),\qquad
 V=\frac{n}{n+1}(z-r)(z+r/n)
 \quad(r\ne0,\ 0<|n|<10^{10},\ n\ne-1). \tag{1}
$$
Here $n$ in the last expression is an integer. For that expression
we will also need
$$
 W(0,r)=(\partial_x+v\partial_y+\phi\partial_v)r . \tag{2}
$$

Give a pole of order one in $H$ cost one. The leading symbol kills the lower field and is
$$
 \delta Y=z,\qquad \delta z=V(z)/Y,\qquad
 B=-V'(z)/(4Y),\quad C=V(z)/(12Y^2),\quad E_3=E_4=0.
$$
Indeed differentiating the denominator in the $h$-partial produces the double
pole. Lower partials have order at most two, and differentiating $D_0\phi$
contributes no pole. Equivalently use $H=\epsilon Y$ and old time increment
$\epsilon$ times the new increment. The full scaled system has
$Y'=z,\ z'=V(z)/Y+\epsilon W(\epsilon Y,z)$, with the lower coordinates evolving
at speed $O(\epsilon)$.

At a simple nonzero root rescale $Y,z$ by that root to put it at 1, replacing $V$
by $V(rz)/r^2$. Write $m=V'(r)/r$ in the original notation, and $A$ for the
quadratic coefficient. Perturb the symbol about $Y=t,z=1$ by
$$
 \Delta z=t^m,\qquad \Delta Y=t^{m+1}/(m+1)
$$
when $m\ne-1$. The first changes of $B,C$ are $w t^{m-1}, (m/12)t^{m-2}$ with
$w=-(2A-m/(m+1))/4$. If $m$ is not a small integer, rationality forces both
invariant changes for $I_2,I_3$ to vanish. Equating the changes of the gauge
series then gives
$$
 m/12=(m-2)w/4,\qquad 0=(m-1)(m-8)w/24 .
$$
Indeed the original series before the exponential is $1-mu/(4t)$, and it
multiplies the differentiated exponent with sign reversed. This is impossible. For
$m=-1$ take $\Delta Y=\log t$. The coefficient of $\log t$ in $\Delta B$ is
$-1/(4t^2)$, and that in $\Delta I_2$ is $-3/(16t^3)$, also impossible.

The symbol $I_2=f(z)/Y^2$ has $f=V/12-(V')^2/32+VV''/8-zV'/8$. At a nonzero simple
root it is nonzero unless $m=-4$, and at that point $\delta I_2=-2z f/Y^3$. If
both nonzero roots had $m=-4$, their ratio would be $-1$ and $A=-2$. Then $f$ is a
nonzero multiple of $V$ and $V f'-2zf\ne0$. If one root is zero, its derivative is
nonzero and $f(0)\ne0$. For $\delta I_2=0$, the polynomial identity $V f'=2zf$ at
the other root would require a positive vanishing order $2/m$, impossible when
$m=-4$. Thus in every distinct-root case the slice exists, of form $YG(z)$, giving
$$
 V G'+zG=1.
$$
Any finite pole of $G$ requires a nonzero root with positive pole order $1/m$,
hence $m=1$. A polynomial solution would have degree $j\ge1$ and $A=-1/j$. With
two nonzero roots the two exponents satisfy $1/m+1/n=1/A$. Each reciprocal is at
least $-1/2$ as an ordinary rational since $-1$ is excluded. Equality with $-j$
forces $m=n=-2, j=1$. Then $V=-z^2+c_0$ with $c_0\ne0$, and $G=z/c_0$ is a
solution. This gives the square-root exception in (1). With just one nonzero root,
$m=A$, so the polynomial option is impossible. The finite-pole option would
require $m=A=1$, when $V=z(z-r)$ and $((z-r)G)'=1/z$ is impossible by residue. All
these integer comparisons hold after clearing since even $10^{22}\cdot10^{20}<p$.

For a double nonzero root normalize to $V=A(z-1)^2$. About $Y=t,z=1$ take
$z=1+\epsilon+\epsilon^2 A\log t+\cdots$, $Y=t+\epsilon t+\cdots$. At second order
$B$ has log coefficient $-A^2/(2t)$, while $C$ has none. Thus $I_2$ has a nonzero
logarithm. A double zero at the origin gives the first form in (1). In the
remaining finite-pole case put $m=1$ and solve the two exponent equations to get
the last form of (1).

### A further test on the regular part

Take the last case of (1). Use the full scaled system in this section and start at
$Y=r,z=r$ at time 1, with the other coordinates generic. Write $r_0$ for the
initial value and use $r$ as a function of the slowly evolving lower coordinates.
To first order $z-r$ satisfies
$$
 (z-r)_1'=(z-r)_1/t+R,\qquad R=W(0,r_0)-(\partial_x+v\partial_y+\phi\partial_v)r|_{\rm initial}.
$$
Indeed $V(z)=r(z-r)+A(z-r)^2$. Thus the log coefficients of $z/r_0,Y/r_0$ at first
order are $2dt,dt^2$, where $d=R/(2r_0)$. The lower variables have polynomial
first changes. The coefficient of $\log t$ in the first change of the scaled $I_2$
is therefore
$$
             d(11/48-A/4).
$$
This follows from $B=-1/(4t)$ and the first variations in this section with $m=1$
and amplitude $2d$. Explicit order-one corrections to the observable contain no
logs. Hence $R=0$ unless $A=11/12$.

At this exceptional value take the highest log at order two. Concretely the
coefficient of $\epsilon^2\log^2 t$ in $Y/r_0$ is $k d^2 t^3$, with $k=(4A-2)/3$.
To check this, the order-two equation for $z-r$ has homogeneous operator
$\partial_t-1/t$. Its inhomogeneous term is $t$ times a polynomial in $\log t$ of
degree at most two plus a polynomial of degree at most one in $\log t$ with powers
of $t$ equal to 0 or $-1$. More precisely a possible term with power zero and one
log would introduce a second log by resonance, so the following check matters.
With zero initial corrections, $(z-r)_1=Rt\log t$, $r_1$ is proportional to $t-1$,
and $Y_1$ is a quadratic polynomial plus $r_0dt^2\log t$. In the expansion of
$r/Y$ the terms are $r_1/(r_0t)-Y_1/(r_0t^2)$. Multiplication by $Rt\log t$ could
give a power-zero log from the linear terms, but these cancel since
$Y_1'=r_1+Rt\log t$. The quadratic forcing is proportional to $t\log^2 t$, and the
order-one change of the regular forcing $W-Dr$ has logarithms only from $z_1$,
proportional to $t\log t$. Thus the top logarithm is obtained by treating the log
as constant in the leading equation. Equivalently compare $Y Y''=V(Y')$ after
normalization by $r_0$, with
$$
 Y/r_0=t(1+q+kq^2),\qquad q=\epsilon d t\log t .
$$
The scaled observable at the same order uses only its leading expression. The coefficient of $q^2$ in $t^2 I_2$ is
$$
 (3k+4A-4)/12-(B_2/2+B_1^2)/2,
 \qquad B_1=-(4A-1)/4,\quad B_2=-(6kA-4A+1-k)/4.
$$
At $11/12$ this equals $-35/288$. Consequently $R=0$ in this case too. All
lower-order pieces here are Laurent polynomials times logs of degree at most two,
with powers between $-10$ and 10. This proves (2).

### Regular coordinates and the double zero

For any polynomial combination of Taylor coefficients of $s$-degree
$j$, we need its leading coefficient to have pole order at most $j$
at $H=0$. If $V=Az^2$ and $W(0,0)=0$, put $q=z/H$. In the
integer case put $q=(z-r)/H$. In each case $\mathcal D q$ is regular
in $H,q$, since the possible pole vanishes by substitution (using
$V'(r)=r$ and (2) in the latter). The same holds on coefficients in
the separable extension. Since $s-Hq$ is regular and independent of
$q$, the coefficient of $q^j$ proves the claim.

If $V=\alpha z^2$ but $w=W(0,0)\ne0$, take $Y^2=H,\ Z=z/(2Y)$.
Then with $a_0=2\alpha-1$, $c=w/2$ and $\beta=W_z(0,0)$,
$$
 \mathcal D Y=Z,\qquad
 \mathcal D Z=(a_0Z^2+c)/Y+\beta Z+O(Y).
$$
Indeed $(2Y Z)'=2Z^2+2Y Z'$ and the linear term of $W$ is
$2Y\beta Z$. At $Y=0$ with $Z$ free the two leading normalized
partials are $-\alpha Z/Y,\alpha Z^2/(3Y^2)$, since the shift
by $D_0\phi$ in the $h$-partial costs at most a simple pole.
The $I_2$ symbol is
$$
 (P Z^2+Q)/Y^2,\qquad P=\alpha(3\alpha-4)/6,\quad Q=c\alpha/2.
$$
Its derivative is nonzero, as otherwise $(a_0-1)P=cP-Q=0$.
Hence $(a_0 Z^2+c)G'+ZG=1$. There is no solution at $a_0=0$
by comparison of finite poles then polynomial degree. Otherwise a
finite pole has order $1/(2a_0)$ or a polynomial has degree
$-1/a_0$. We can use an odd solution by taking the odd part.

Normalize one root to one by dividing $Y,Z$ by that root, so $c$
becomes $-a_0$. Put $m=2a_0$. The case $m=-1$ is impossible
since a polynomial would have even degree two. Vary $Y=t,Z=1$
as above by $\Delta Z=t^m,\ \Delta Y=t^{m+1}/(m+1)$. The
$I_2$ change is
$$
 \frac{2(mP-Q)}{m+1}t^{m-2},\qquad
 mP-Q=a_0\alpha(6\alpha-5)/6.
$$
The possible zero $\alpha=5/6$ fails both slice degree tests.
Thus $m$ has a small integer representative by §1. The slice
requires $1/m$ a positive integer or $-2/m$ an odd positive
integer. The latter gives $m=-2$, impossible since $\alpha\ne0$.
Hence $m=1$ and $\alpha=3/4$.

At a root $r$ before normalization we have
$\beta r=(\partial_x+v\partial_y+\phi\partial_v)r$. Indeed scale
$Y=\epsilon r_{\rm initial} T$ and time by $\epsilon$, with
$T=t,Z=r_{\rm initial}$ at leading order. The first correction of
$Z-r$ solves $u'=u/t+R$ at time 1 with $R$ the difference of
the two sides. Its logarithmic term is $Rt\log t$ and that of $T$
is $Rt^2\log t/(2r_{\rm initial})$. The nonzero variation at $m=1$
just computed detects $R$ in $I_2$, as explicit first corrections
have no logarithms. Thus $R=0$. Now $q=(Z-r)/Y$ gives regular
$\mathcal D Y,\mathcal D q$, and $s=2Y^2q+2Yr+D_0\phi$ proves
the required order bound since a pole of order $j$ in $H$ has
order $2j$ in $Y$.

## 4. Excluding the square-root case

Suppose $V=c-z^2,\ c\ne0$. In this section $c$ denotes the local
residue constant, $A$ the remaining quadratic coefficient, and
$U,V$ the two perturbation variables. Write
$$
 H''=(c-H'^2)/H+A(H)H'^2+\beta(H)H'+\gamma(H).
$$
Here differentiation is in $x$. By §2, $A$ is the sum of simple
fractions at the other poles with prime-field residues. All three
coefficients are regular at zero. If the pole is alone then $A=0$
and $\beta,\gamma$ have degrees at most one and four in $H$.
For a triple the common denominator is the remaining quadratic and
their respective numerator bounds are two and four. Indeed substitute
$s=H'+D_0\phi$ and subtract $\mathcal D^2\phi$, whose $s$ coefficient
is $\phi_v$. We derive the needed pole symmetry as part of the test.

Centre at $y_0''=\phi(x,y_0,y_0')$ with free lower initial data.
Set $x=x_0+\epsilon(t-2)$, $y=y_0+\epsilon^3 U$ and
$v=y_0'+\epsilon^2 V$. With primes now in $t$, define
$$
 Y=H/\epsilon=U''-\Phi,\quad
 \Phi=\frac{\phi(x,y,v)-\phi(x,y_0,y_0')}{\epsilon},\qquad
 Q=Y^2,\quad S=Q',\quad V=U'.
$$
Then
$$
 Q''=\mathcal R=2c+\epsilon A(\epsilon Y)S^2/(2Y)
       +\epsilon\beta(\epsilon Y)S+2\epsilon Y\gamma(\epsilon Y).
$$
Normalize the initial value of $c$ to one by constant scaling of
the dependent variable. Take $Q=t^2-1,\ S=2t,\ V=\int Y\,dt$,
$U=\int V\,dt$ at leading order. Put $T=t+Y$ so
$t=(T+T^{-1})/2$, $Y=(T-T^{-1})/2$, $dt=Y\,dT/T$.
Choose the primitives below with zero added constants in Laurent powers
of $T$ and $\log T$, the latter normalized at the ordinary point $t=2$.
All the series calculations are truncated through the required orders
below $p$, with $Y$ initially a unit.

### Linearization

Varying $Q$ gives the monic operator on variations of $U$, with
$\partial=d/dt$,
$$
 Y^{-1}(\partial^2-\mathcal R_S\partial-\mathcal R_Q)
 Y(\partial^2-\Phi_V\partial-\Phi_U)
 -(\mathcal R_V\partial+\mathcal R_U)/(2Y).
$$
Its invariants are those on the original solution scaled by the
corresponding powers of $\epsilon$. A system with $\Phi$ linear in
$U,V$ and $\mathcal R$ polynomial in $Q,S$, with coefficients
polynomial in time at each order, contributes only rational terms
when $\mathcal R$ starts with 2. In fact the $Q,S$ corrections are
polynomial by induction and the operator involves $Y$ only via
$Y'/Y$ and $Y''/Y$. At each first order of additional terms we may
therefore test those terms linearly at the leading solution. Products
with any positive-order correction enter later.

For additional terms $r$ in $\mathcal R$ and $p_0$ in $\Phi$ put
$q=\int\int r\,dt^2,\ l=t/Q,\ u=(q/Q)'/2,\ a=r_S,\ b_0=r_Q$,
$f=(p_0)_V,\ g=(p_0)_U$. Expanding the operator gives the changes
of its normalized coefficients with leading $B=l/2,\ C=-1/(12Q^2)$,
$$
\begin{aligned}
 dB&=(2u-a-f)/4,\\
 dC&=(u'+2lu-al-b_0-2f'-2lf-g)/12,\\
 dE&=(-f''-2lf'-12Cf-2g'-2lg-r_V/(2Y))/24.
\end{aligned}
$$
Test the two changes in $24I_2,24I_3$,
$$
 24(dC-BdB-dB'/2),\qquad
 24(dE-CdB-BdC+B^2dB-dB''/6).
$$
For each, the logarithmic coefficient and the log-free difference
under $T\mapsto1/T$ vanish. Indeed each expression is linear in
$\log T$ with rational coefficients. The change of parameter is
unramified at the initial point. By §1, a nonzero log coefficient
would yield a rational primitive of $1/T$ by dividing and
differentiating, impossible by residue. The remaining rational
expression must agree identically with a function of $t$. For
the degree comparison the Laurent inputs have exponents below
30 in magnitude, and the displayed formulas after clearing powers
of $Y,Q$ have heights below 1000. The comparison function after
substitution has height at most $16M$, leaving ample Taylor precision.

### Orders one through seven

The columns are the following possible additional terms, with scalar
multipliers suppressed. Subscripts on $A,\beta,\gamma$ denote
Taylor coefficients in $H$. A subscript $i$ first costs order $i+1$
and perturbing a lower coefficient in $v,y$ costs two, three respectively.

| Order | In $\mathcal R$ | In $\Phi$ | Rank |
|---:|---|---|---:|
| 1 | $Y,S^2/Y$ | | 2 |
| 2 | $V,YS$ | | 2 |
| 3 | $VS,Y^3,YS^2$ | $V^2/2$ | 4 |
| 4 | $US,VQ,VS^2,Y^3 S$ | $UV$ | 5 |
| 5 | $UQ,Y^5,US^2,VQS$ | $U^2/2$ | 5 |
| 6 | $VQ^2,UQS,Y^5 S$ | | 3 |
| 7 | $UQ^2,Y^7$ | | 2 |

The [exact rank calculation](../../../scripts/probes/fourth_order_lists/jet_pole_resonances_rank.py)
integrates Laurent monomials times logarithms after multiplication
by $Y$ against $dT/T$. It evaluates the two tests at $T=2,3,4$.
The absolute values of full-size minors selected by pivoting are
$$
 \frac{17991680}{59049},\quad \frac{200960}{2187},\quad
 \frac{1763200000}{177147},\quad
 \frac{1049739757730125}{92876046336},\quad
 \frac{3618283400894375}{293534171136},\quad
 \frac{34582519469245}{27088846848},\quad
 \frac{54823701}{1048576}.
$$
The evaluation denominators and cleared nonzero factors are below $p$.

The first two rows give $A_0=\gamma_0=0$, then
$c_v=\beta_1=0$. In particular the $YS$ term is tested **together**
with $V$ at order two because of the outer $\epsilon$ in $\mathcal R$.
A pair of poles is impossible since its one remaining fraction has
nonzero constant term.

Normalize $c$ to one by a point change $\tilde y=g(x,y)$ with
$d_*=g_y=c^{-1/2}$, so $\tilde H=d_* H$ and
$\tilde\phi=g_{xx}+2v g_{xy}+v^2 g_{yy}+d_*\phi$.
At this stage only $\partial_v c=0$ is needed. Algebraically, in
the separable lower field adjoin independent symbols $g_i$ with
$\partial_x g_i=g_{i+1}$, $\partial_y g_i=\partial_x^i d_*$,
$\partial_v g_i=0$. The partials commute and $g=g_0$ has the
required derivatives. Truncated Taylor maps thus implement the
change with invertible derivative, without assuming a rational
primitive. The monic linearization is conjugated by multiplication
by $d_*$, which cancels on eliminating the third coefficient by
the [scalar gauge](movable-branches.md#2-the-determinant-and-the-normalized-operator).
The new quadratic coefficient is $A(H)/d_*$ as a function of
$\tilde H$. Expanding $(d_*^2 H^2)''$ shows that $\beta,\gamma$
keep the stated growth bounds, since $\mathcal D d_*$ depends on
lower variables and $\mathcal D^2d_*$ is affine in $H$. The extra
terms in $\beta$ are independent of $H$ or proportional to $HA$,
and those in $\gamma$ are multiples of $H$, $H^2$ or $H^2A$.
Thus the identities of the first two rows persist.

Restart at order three in the changed coordinates. The row gives
$\beta_{0,v}=\gamma_2=A_2=\phi_{vv}=0$. If there are two other
poles at offsets $u_1,u_2$ with residues $\rho_1,\rho_2$, then
$A_0=A_2=0$ gives $\sum\rho_i/u_i=\sum\rho_i/u_i^3=0$.
Hence $u_2=-u_1$ and the residues coincide. This symmetry descends
under the scaling. The original centre is rational in $K(y,v)$
since it is the average of the three roots. Now $c$ is rational
there too, and $c_v=0$ gives $c\in K(y)$ by the small degree bound.
For the triple write $A=2\rho H/(H^2-u_1^2)$ in the changed
coordinates.

Row four gives $\beta_{0,y}=\gamma_{1,v}=A_{1,v}=\beta_3=\phi_{yv}=0$.
Row five gives $\gamma_{1,y}=\gamma_4=A_{1,y}=\beta_{2,v}=\phi_{yy}=0$.
All higher $A$ coefficients now have zero lower $y,v$ derivatives
since $A_1=-2\rho/u_1^2$ in the triple and $\rho$ is in the prime
field. The numerator bounds make $\beta$ even and $\gamma$ odd
by their vanished coefficients. Rows six and seven then give
$\gamma_{3,v}=\beta_{2,y}=\gamma_{3,y}=0$. Redundant odd $\beta$
and even $\gamma$ columns do no harm. This verifies the table
inductively, since derivatives of identities at generic lower
coordinates vanish at subsequent orders.

Thus $\tilde\phi$ is affine in the transformed velocity and the
coefficients of $A,\beta,\gamma$ are independent of that velocity.
For the triple use $\beta_0,\beta_2$ and $\gamma_1,\gamma_3$ to
recover the numerators over the even denominator. All assertions
from velocity differentiation concern rational functions of degree
below $p$. Indeed the original centre is a ratio of coefficients
of degree at most 27. Substitution in the cubics for $B$ and in
$C_i$ of $h$-degree at most five, taking two derivatives and
clearing the remaining denominator have degrees below $10^6$ in
$v$ (sum bounds for products and sums, double for derivatives).
The velocity change is affine over the extended $x,y$ field.

Consequently the original $\phi$ has $v$-degree at most two.
In original slots $\tilde H,\mathcal D\tilde H$ have weights at
most two and three, and $\mathcal D^2\tilde H$ is $d_* y''''$
plus terms of weight at most four. In the triple multiply the
equation by $\tilde H(\tilde H^2-u_1^2)$. The highest possible
weight is ten, since the quadratic-velocity term has numerator
degree at most two in $\tilde H$, the linear term costs at most
nine, and the odd forcing at most eight. For the single pole
multiplication by $\tilde H$ gives weight at most eight.
This contradicts exact weight eleven. Indeed over the extended
$x,y$ field the reduced original fraction in $v,h,s$ remains
coprime by scalar extension (a common divisor would raise the
dimension of their common zero set). The new cleared equation
is divisible by the old one. This rules out the square-root case.

## 5. A single residue outside the prime field

Suppose $a=\alpha/(h-\phi)$ with $\alpha$ outside the prime field.
Write
$$
 H=h-\phi,\quad \psi=D_0\phi,\quad \lambda=\phi_v,\quad
 q=(s-\psi)/H,\quad E=H\partial_H,\quad
 \mathcal L=\partial_x+v\partial_y+(H+\phi)\partial_v
$$
where the latter uses $H$ held fixed. Put $g=\alpha-1$. Define $B_*,C_*$
by
$$
 Dq=g q^2+B_* q+C_*,\qquad
 F=\alpha H q^2+(B_*+\lambda)H q+H C_*+D_0\psi .
$$
Thus on coefficients of $q$, $D=\mathcal L+q E$.
We write $D$ locally for $\mathcal D$ and reuse $B_*,C_*$ for the two coefficients of $Dq$. By §§2–3 we have one pole,
$V=\alpha z^2$ and $W(0,0)=0$ since each other case gives a
prime-field residue. Hence $b_*=B_*,c_*=C_*$ are polynomial in
$H$, of degrees at most one and three by substitution and the
bounds on $C_1,C_0$.

For each differential rational expression used below in $I_2,I_3$,
the coefficient of its highest $q$ power is independent of $H$.
Indeed the expressions are rational in time over constants of
height at most $10^{11}$ by §1, since heights add under products,
quotients and sums and at most double on differentiation.
Use the two families of powers through $10^{11}$ and pass to
the leading derivation $\delta=qE+gq^2\partial_q$ with slice
$-1/(gq)$. Translate by this slice as in §2. A homogeneous
constant $q^j R(H)$ with $j\ne0$ would give
$H R_H/R=-jg$, impossible by the residue at zero. For $j=0$
the constant is independent of $H$ by height. Indeed these leading
coefficients have $H$ degrees below 1000 by the displayed formulas,
and the leading operator $E$ preserves polynomial degrees.
After removing $q$ powers, matrix entries for the expressions
below are polynomial in $H$ since the leading coefficient of the
only divisor $8I_2$ is independent of $H$. Cramer degrees are
below $1000(2\cdot10^{11}+2)<p$. Thus in a first dependence
only columns of equal $q$ degree can occur, proving the assertion.

To simplify the calculation put $b_*=B_*,\ c_*=C_*$,
$z=F_s/2=\alpha q+(b_*+\lambda)/2,\ k_0=\alpha^2-4\alpha/3$.
Write $K=8I_2,\ T=24I_3-DK,\ R=T-DK/2$. Then
$$
 K=k_0 q^2+Jq+G,\qquad
 J=\alpha b_*+2\mathcal L\alpha+ E b_*/3+\alpha\lambda/3 .
$$
In particular $K$ has degree two. The degree-three term of $R$
vanishes. Modulo functions independent of $H$, its degree-two coefficient is
$$
 [q^2]R=\tfrac12(E^2-E)b_* - H\alpha_v .
$$
For detail use $T=zK-zF_h/3+2D F_h/3-F_v$ by expanding $I_2,I_3$. The needed coefficients
of $F_h$ are $-\alpha,E b_*-2\alpha\lambda$ in degrees two and one,
and $[q^2]F_v=H\alpha_v+\alpha\lambda$. In subtracting $DK/2$
one subtracts $(2k_0 b_*+\mathcal L k_0+gJ+EJ)/2$, including
$E\mathcal L\alpha=H\alpha_v$ from the last term.
Since $b_*$ is already affine in $H$, $(E^2-E)b_*=0$.
Thus $\alpha_v=0$ and $b_*=b_0+b_1^* H$.

Next let $W=(DK)^2/K^3$. Its constant term at infinity is
$w=4g^2/k_0$, and
$$
 [q^{-1}]W=w(2k_0 b_*+\mathcal L k_0-2gJ+EJ)/(g k_0).
$$
Consequently the coefficient of $H$ in $[q^0]DW$ is
$$
 \frac{w(1-g)b_1^*}{g k_0}
 \left(2k_0+(1-2g)(\alpha+1/3)\right).
$$
The parenthesis is $1-\alpha/3$. All factors other than $b_1^*$
are nonzero, so $b_1^*=0$.

Finally $G=2\alpha c_*-2(E+1)c_*/3$ modulo polynomials of degree
at most one in $H$, since the constant term of $F_h$ equals
$(E+1)c_*$ modulo such polynomials. As $J$ is now independent of $H$,
the same expansion gives, modulo that same space,
$$
 [q]R=(E-\alpha)(E+1-\alpha)c_* .
$$
Indeed the $c_*$-dependent terms are
$$
 \alpha G-\alpha(E+1)c_*/3+
 \tfrac23(-2\alpha c_*+E(E+1)c_*)-k_0c_*-EG/2 .
$$
In $D(R/K)$ the degree-zero coefficient is therefore
$k_0^{-1}(E-g)(E-\alpha)(E+1-\alpha)c_*$ modulo affine polynomials.
It must be independent of $H$. The same pole and Laurent argument forces
$c_*$ affine in $H$. Indeed on $H^i$ for $i=2,3$ the three multipliers are all nonzero since $\alpha$ is outside the prime field.

The formula for $F$ now gives $\deg_h C_0\le3$ after multiplying
by the linear denominator (recall $q=(s-\psi)/H$). Write this
denominator as $B=EP$ with $P=M_0 H$ primitive linear in $h$.
Then $\mathcal D P/P=q+D_0 M_0/M_0$. Its derivative is regular
at $P$ in the new coordinate since $\mathcal D q$ is regular there
and $M_0$ belongs to the lower field. This proves both divisibility
tests of the [logarithmic derivative count](logarithmic-jet.md),
which bounds this case directly.

## 6. Counting by the leading coefficient

Return to prime-field residues and write $B=EP$ with $E$ independent
of $h$ and $P$ the primitive product of all $h$-dependent factors.
For a finite set of $N$ tight words ($u<U$) the
[Taylor parameter argument](logarithmic-jet.md#counting-in-the-original-coordinates)
applies since $\Delta+4<p$ and the marked sum exceeds $\Delta+4$.
The span over $K$ of products of at most $m$ Taylor functions
$c_i=\mathcal D^i y/i!$ through $k+3$ has dimension at least
$Nm^4/24+O(m^3)$. Multiply the span by $B^\ell$ with $\ell=mL$.
The results are polynomials by
$$
 (i+1)B^{i+1}c_{i+1}=(B\mathcal D)(B^i c_i)-i(\mathcal D B)B^ic_i.
$$
Filter this span by degree $j$ in $s$, at most $\ell$ since
differentiation raises it by at most one. The graded piece injects
by its leading coefficient, and that coefficient is divisible by
$$
 P^{\ell-j} E^j.
$$
For the first factor use the local order bound of §3 at each root,
the exclusion in §4, squarefreeness and Gauss's lemma. For a factor
of $E$ of multiplicity $e$, measure each coefficient of $s^i$ by
its pole order plus $ei$. Differentiation increases this by at most
$e$. Indeed $a$ is regular there by §2, $b_1,c$ have pole orders
at most $e$, and $\partial_h$ does not differentiate this factor.
Thus before clearing the leading coefficient has order of pole
at most $e(\ell-j)$, proving the second divisibility.

Before division the total degree and weight caps are
$(d-1+1/L)\ell$ and $8\ell$ by the recurrence. If
$\mathrm{wt}(B)\le6$, even giving $s$ weight four works. The
$s\partial_h$ term costs two above $B$, the quadratic term costs
$\mathrm{wt}(C_2)+4\le8$ by §2, and the other terms fit the
original caps. Also give $h,s$ weights $1,r+1$ with lower slots
zero, where $r=3/2$ for $b=1$ and $r=1$ otherwise.
The cost of $B\mathcal D$ and multiplication by $\mathcal D B$
is at most $b+r$. For the numerator terms the costs are bounded
by $b-1+(r+1),\deg_h C_1,5-(r+1)$ respectively. Use §2 for
$\deg_h C_1$ when $b=1$. Padding by $B$ respects all three caps.

After division put $Z=j/\ell$ and denote the exponents of $y,v,h$
divided by $\ell$ by $\xi,\nu,\eta$. Since $\deg P\ge b$ and
$\mathrm{wt}(P)\ge2b$, the constraints imply
$$
 \xi+\nu+\eta\le E_0=d-1+1/L-b+(b-1)Z,\qquad
 \nu+2\eta\le W=8-3Z-2b(1-Z)-\delta,\qquad
 \eta\le J=r+(b-r-1)Z.
$$
Take $\delta=0$ for $b=3$. For $b=1,2$ use $\delta=Z$ if
$\mathrm{wt}(B)\le6$ by the stronger grading, or if
$\mathrm{wt}(E)\ge1$ by division by $E^j$. Otherwise
$\mathrm{wt}(P)=7\ge2b+1$, so take $\delta=1-Z$.
The endpoint inequalities $E_0\ge W\ge2J\ge0$ hold throughout.
Integrating over $\xi,\nu,\eta$ and summing the graded pieces by
leading lattice volume gives
$$
 N\le24L^4\int_0^1 J(W-J)(E_0-W/2)\,dZ.
$$
The integrand is cubic. The maximum normalized volume is
$77913391691/44739243$ at $d=27$.

Add the [cofactor price](linear-denominator.md#4-including-every-deficit)
once to the largest applicable tight price from this volume, the
nonzero determinant or §5. This yields the following upper bounds.

| Degree | All regular listed words |
|---:|---:|
|24|126157122102155564729587679313829885696|
|25|132676677354616093885315512832849364224|
|26|139196232607076623041043346351868842752|
|27|145715787859537152196771179870888321280|

Run the [local rank test](../../../scripts/probes/fourth_order_lists/jet_pole_resonances_rank.py)
and the [arithmetic replay](../../../scripts/probes/fourth_order_lists/jet_pole_resonances.py)
from the repository root.

    python3 -B scripts/probes/fourth_order_lists/jet_pole_resonances_rank.py
    python3 -B scripts/probes/fourth_order_lists/jet_pole_resonances.py

These check finite arithmetic. The large determinant arguments are
written, without a production matrix evaluation or Lean check. This
result leaves repeated factors in $h$ and the unrestricted list
threshold open.
