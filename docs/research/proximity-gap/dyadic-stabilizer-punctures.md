# Dyadic punctures by stabilizer descent

Let $n=2^l$, $k=n/a$ with $a\in\{2,4,8,16\}$, and
$P=\binom n{k+1}/n$. Take a prime $p\equiv 1\pmod n$ with
$p>2^{n/4}$ and evaluate on a multiplicative coset of size $n$.
Let $L(t)$ be the largest list at $t$ or more joint agreements with a single received word.
Uniformly in the received word, the rate and the positive interleaving
width, the joint list satisfies
$$
 L(k+2)\le 1+P\,2^{-\Omega(l^2/\log_2 l)}.                 \tag{1}
$$
In particular this includes centres of arbitrary apolar degree.
For a sufficiently small absolute $c>0$, if
$$
 P\,2^{-c l^2/\log_2 l}\le B=\lfloor p/2^{128}\rfloor<P,
$$
the first failing error count at every width is $n-k-1$ for all
sufficiently large dyadic $n$. This is a written asymptotic result.
It does not determine the sponsor thresholds at $2^{30}$.

We use the column and norm transfer of [dyadic punctures](dyadic-punctures.md).
The previous $l^{3/2}$ exponent came from counting simultaneous
pairings of determinant terms and excluding every possible motion.
Here we only exclude small motions. We count the remaining dyadic
tuples by Galois conjugation of low-degree equations. A component
can have many torsion translates fixing it. We retain those symmetries
in the next system so that their dimensions are paid for only once.

## A dyadic count with bounded motions

Write $M=2^v$ with $v\ge2$. In the torus $\mathbb G_m^s$ over
$\overline{\mathbb Q}$ let $Z_*$ be given by ordinary polynomials
of degree at most $s$, with degree at most one in each variable,
where $s\ge2$. Count points $T\in Z_*\cap\mu_M^s$ for which
$$
       (T_i z^{w_i})_{1\le i\le s}\ \text{does not lie identically in } Z_*
       \qquad (0\ne w\in\mathbb Z^s,\ \|w\|_\infty\le 2s).       \tag{2}
$$
Set
$$
 D=s^s,\qquad A=2^s D^3,\qquad Q=(v+1)A,\qquad h=\lfloor(s-1)/2\rfloor .
$$
The count is at most
$$
                         Q^{s+1} M^h .                         \tag{3}
$$

We give details including the treatment of intersections of components.
All systems below consist of equations of degree at most $s$ in
the original $s$ coordinates. Even an infinite family can be replaced
by a basis of its linear span. Such a system has at most $D$
irreducible components in the torus by Bézout. Indeed the sum over
current components $C$ of $\deg(C)s^{\dim C}$ starts at $s^s$,
using degrees of projective closures. Intersecting with one more
hypersurface keeps contained components, and replaces each other
component by ones of dimension one less and total degree at most
$s\deg(C)$. Dropping repetitions, components at the boundary and
nonmaximal pieces can only decrease the sum.

For an irreducible component $W$ of a current system $Z\subseteq Z_*$
write $H=\{u:uW=W\}$ and $H^\circ$ for its identity component.
The stabilizer is a closed subgroup, since $uW\subseteq W$ already
implies equality by dimension. We use the elementary description
of closed subgroups of a split torus by integer characters.
Indeed distinct characters on a group are linearly independent
as functions (translate a shortest relation and subtract a multiple
to eliminate a term). Thus every polynomial vanishing on the subgroup
vanishes whenever all monomial ratios trivial on it are one, by
grouping equal characters. Smith reduction of the lattice of trivial
characters gives a monomial change of coordinates in which the
subgroup is a product of finite root groups and free coordinates.
In particular it is invariant under every field automorphism, its
identity component is a subtorus, and its quotient torus has at
most $2^s$ square roots of any given element.

We also have $\#\pi_0(H)\le D$. To see this, consider
$Y=\{u:uW\subseteq Z\}$, defined in degree at most $s$ by plugging
$ux$ into the equations of $Z$ for every $x\in W$. If an irreducible
component $Y_i$ of $Y$ meets $H$, the closure in the torus of
$Y_i W$ is irreducible, contained in $Z$, and contains $W$. Hence
it equals $W$ and $Y_i\subseteq H$. This proves the claim by the
component bound.

If $T\in W$ satisfies (2), then $t=\dim H\le h$. Indeed, in each
original equation evaluated at $T u$ for $u\in H^\circ$, group
the monomials by restriction of their characters to $H^\circ$.
Each group sums to zero at $T$. Differences of exponents within
groups have entries in $\{-1,0,1\}$ and joint rational rank
$r\le s-t$. If $t\ge s/2$, take $r$ independent such rows and
apply their matrix to $\{0,\ldots,2s\}^s$. There are at most
$(2s^2+1)^r<(2s+1)^s$ images. A collision gives a nonzero $w$
as in (2) preserving every group cancellation, a contradiction.

### Keeping the dimension drop simultaneous

A recursive state consists of a system $Z\subseteq Z_*$ stable
under a connected subtorus $H_0$ of dimension $t_0\le h$. Initially
take $Z=Z_*$ and $H_0=1$. We count classes modulo $H_0$ represented
by points as in (2) with local dimension in $Z$ at most $d$, meaning the maximum dimension of any
component containing the point. The bound will be
$$
                         Q^{d+1} M^{h-t_0} .                   \tag{4}
$$
For $d=0$ the component bound suffices. A connected stabilizing
subtorus preserves every component, by irreducibility of its
product with that component.

For $1\le i<v$ choose any automorphism $\sigma_i$ of
$\overline{\mathbb Q}$ sending a primitive $M$th root to its
$(1+M/2^i)$th power. The exponent is odd. Put
$c_i=T^{M/2^i}=\sigma_i(T)/T$, with $c_0=1$, so $c_i^2=c_{i-1}$.
For this point consider
$$
             Z_j(T)=Z\cap\bigcap_{i=1}^j c_i^{-1}\sigma_i(Z).
$$
It always contains $T$. Let $d'$ be the local dimension in $Z$ at
$T$. If the local dimension first drops at $j$, choose a component
$W$ of $Z$ of dimension $d'$ through $T$ still contained in
$Z_{j-1}(T)$. Such a component exists because a component of the
latter through $T$ of dimension $d'$ must equal a component of $Z$.
If no drop occurs, choose $W$ surviving through $v-1$. We count
over all $W$, so no canonical choice is needed.

For this $W$ put $H=\operatorname{Stab}(W)$ as before, with
$H_0\subseteq H^\circ$ and $t_0\le t\le h$. At a surviving level
$i\ge1$, $c_i W$ is contained in $\sigma_i(Z)$ and contains
$\sigma_i(T)$. The local dimension of $\sigma_i(Z)$ there is $d'$,
so $c_i W$ is a component. There are at most $D$ possible cosets
$c_i H$, since equality of translates is exactly equality modulo
$H$. At level zero just use $H$ itself.

If there is no drop then $T^2=c_{v-1}$, giving at most $2^s D$
possible cosets $TH$. Each contains at most $D M^{t-t_0}$ classes
of $\mu_M^s$ modulo $H_0$, by the component bound and Smith
coordinates for $H^\circ/H_0$. At the root these classes are
single points. Thus the no-drop contribution
summed over $W$ is at most $A M^{h-t_0}$.

If the first drop is at $j$, the same square-root argument at $j-1$
gives at most $2^sD^2 (2^j)^{t-t_0}$ choices of $c_j$ modulo $H_0$
for this $W$, since $c_j\in\mu_{2^j}^s$. Take one representative
per class. All earlier $c_i$
are then determined modulo $H_0$ by squaring. Replace $Z$ by
$$
 Z'=\bigcap_{u\in H^\circ} u Z,\qquad
 Z''=Z'\cap\bigcap_{i=1}^j c_i^{-1}\sigma_i(Z').
$$
These systems still have equations of degree at most $s$.
The first contains $W$ and is stable under $H^\circ$. The conjugate
systems also have this stabilizer, since $H^\circ$
is invariant under field automorphisms. In particular the second
system is independent of the choices of representatives modulo
$H_0$. Using the original $c_i$, it contains $T$
since $T\in W\subseteq Z'$ and $c_i T=\sigma_i(T)$. It is contained in $Z_j(T)$, so the local
dimension at $T$ is now at most $d-1$. This argument waits for
**every** component of dimension $d'$ through $T$ to be cut before
descending, including at points lying on several such components.

Apply (4) inductively to $Z''$ with stabilizer $H^\circ$.
Each counted class modulo $H^\circ$ has at most
$(M/2^j)^{t-t_0}$ lifts modulo $H_0$ satisfying the chosen
$c_j$ class. Indeed ratios of such lifts lie in $H^\circ/H_0$
and are killed by the $(M/2^j)$th power. This cancels exactly
against the scale in the number of choices, giving
$$
                      (2^j)^{t-t_0}(M/2^j)^{t-t_0}=M^{t-t_0}.
$$
For a fixed $j$, summing over $W$ and the chosen classes therefore
costs at most $A Q^d M^{h-t_0}$. Including all $v-1$ possible drops
and the no-drop case proves (4). Setting $d=s$ gives (3).

[The Lean recurrence](../../../ArkLib/Research/ProximityGap/Frontier/DyadicStabilizerCount.lean)
uses remaining dimension $h-t_0$, gain $t-t_0$, and the two factors
$2^j$ and $M/2^j$. Each first-drop group fixes the level, component,
square-root coset and connected component of that coset. There are
at most $vA$ groups. The theorem takes this covering as input.

## Applying the count to columns

Use the [dyadic puncture notation](dyadic-punctures.md#the-column-equation)
with $s\ge2$, $b\mid n$, $M=n/b=2^v\ge4$,
$$
 R=(s+1)!\prod_{i=0}^s\binom si,\qquad
 m=\left\lfloor\frac{n-k}{2b}\right\rfloor,\qquad
 V=(4s+1)^s.
$$
Assume $p>R^{M/4}$, $k+2>V$ and $m\ge s+V$. Then
$$
 L(k+2)\le 1+
 \frac{b\,Q^{s+1} M^h\binom n{k+s+1}}
      {(k+2-V)(m)_{s-1}(m-s+1-V)} .                         \tag{5}
$$
Here $(m)_i$ is the falling factorial. We recall the argument
to specify precisely what is transferred between characteristics.

Pack the received rows as coefficients of a polynomial in a formal
variable over $\mathbb F_p$, so equality is joint equality. Use a
column of $k+s+1$ sites $U$ and a small coset $c\mu_M$. Count
ordered tuples of the $s$ errors of a message on $U$, all in that
coset. Each determines the message by interpolation. With
$L_D(X)=\prod_{x\in D}(X-x)$, the functional
$\Phi_U(F)=\sum_{x\in U} y(x)F(x)/L'_U(x)$ on degree at most $s$
kills every tuple locator. Indeed subtracting a message $f$ leaves
this functional unchanged by Lagrange interpolation, and gives
nonzero weights precisely at the errors. In a nonempty column it
is nonzero. Keep a tuple only if the derivative at $z=1$ of
$\Phi_U(\prod_i(X-u_i z^{w_i}))$ is nonzero for every motion in (2).

Scale sites by $c^{-1}$ and form the coefficient rows of their
monic degree-$s$ tuple locators over $\mathbb F_p$. This invertible
change of coordinates leaves the column rank $q\le s$. Fix $q$
basis rows and $q$ pivot columns. Use as equations the determinants
on these pivots and one further column, adjoining a variable
locator row. Lift the $M$th roots on the basis rows and any tested
tuple using the same primitive complex root and the same exponents.
The lifted equations define $Z_*$ and have squarefree variable
monomials of degree at most $s$.

Every tuple lies in this lifted system. Each evaluated determinant
has at most $R$ signed terms which are $M$th roots of unity.
It vanishes after reduction at the chosen primitive root in
$\mathbb F_p$ and also at its inverse, since inversion reverses
locator coefficient rows up to scalar, and all $(q+1)$-minors
vanish before inversion. Thus multiplication by the determinant
on the cyclotomic integers loses at least two ranks modulo $p$
by the two distinct evaluations. Its norm is divisible by $p^2$,
while the absolute norm is at most $R^{M/2}<p^2$. Thus the determinant itself is zero in the cyclotomic field.
Conversely if an identity along a motion in (2) holds in all
lifted equations, reduce its Laurent coefficients at the original
prime-field root. The pivot determinant is nonzero in that field
by construction. The moving row thus lies in the original basis
span over the rational function field. Undoing the scaling gives
identical vanishing under $\Phi_U$, contradicting the derivative
test. Hence all retained tuples satisfy (2). No conjugate cuts or
component equations need to be reduced at the prime. By (3) there
are at most $Q^{s+1}M^h$ retained tuples per column.

Set aside at most one message with fewer than $(n-k)/2$ errors
by minimum distance. Fix $k+2$ hits $A_0$ for any other message
and a pool of $m$ errors in one small coset by averaging. For an
ordered tuple of $s$ pool errors and an omitted hit $x\in A_0$
the column uses the tuple and $A_0\setminus\{x\}$. The derivative
equals
$$
 -\sum_i w_i\lambda(u_i)(u_i-x),\qquad
 \lambda(u)=u(y(u)-f(u))/L_{A_0}(u)\ne0.
$$
For a fixed $w$, vanishing identically in $x$ determines at most
one remaining entry after fixing the others and leaving an index
with $w_i\ne0$ free. The two coefficients determine
$w_i\lambda(u_i)$ and its product by $u_i$, and $2s<p$.
Thus at most $V(m)_{s-1}$ tuples are lost. For the others each
motion forbids at most one $x$. This gives the denominator of (5)
as a row lower bound. There are $b\binom n{k+s+1}$ columns,
proving (5).

## Size of the saving

Take $s=\lfloor l/(100\log_2 l)\rfloor$ and $b$ the least power
of two at least $\log_2 R$. Then $b\le6s^2$, eventually $b\mid n$,
and the norm condition follows from $p>2^{n/4}$. Also
$V\le n^{1/8}$ eventually, so $k+2-V\ge n/32$ and
$m-s+1-V\ge n/(16b)$. The ratio to $P$ of the second term in
(5) is at most
$$
               32 b Q^{s+1} n^{h-s}(256 b)^s .
$$
Here $\log_2 Q=\log_2(v+1)+s+3s\log_2 s$, so its contribution
$(s+1)\log_2 Q$ is at most $(3/100+o(1))sl$. Since $h<s/2$,
the log ratio is eventually at most $-sl/4$. This proves (1).

The displayed budget interval forces the characteristic hypothesis
at large lengths since $\log_2 P\ge (5/16)n-O(\log n)$ for all
four rates. The singleton in (1) is absorbed by taking a sufficiently
small $c$. At $k+1$ hits the prescribed-product centre yields at
least $P$ messages by pigeonholing the constant coefficient of
monic $(k+1)$-site locators. In a class of locators $F$ with common
constant term $c$, use the centre $(X^{k+1}+c)/X$ and the messages
$(X^{k+1}+c-F)/X$ of degree at most $k-1$. Repetition works at any width. This
proves the threshold assertion. The interval contains primes in
the required progression by the same argument as in
[dyadic punctures](dyadic-punctures.md#savings-and-a-nonempty-budget-interval),
or simply by containment of its interval for $A=1$ for large $n$.
