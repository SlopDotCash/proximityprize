# Moving the center of rank-one interpolation

This is the second part of the [degree defect argument](paley-rank-one-defect.md).
The proof here is written mathematics. The lemmas `move`,
`finite_factor` and `compare_factor` in
[PaleyRankOneDefect.lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRankOneDefect.lean)
verify the scalar algebra of the change of solution below.

Recall the contradiction hypothesis. Along a sequence of primes,
$N=\sqrt p$, $1\le s=o(N)$, $m,n\asymp N$ and
$\max(a/b,b/a)\le2+o(1)$, where $a=m+1,\ b=n+1$. The locators $P,Q$
are squarefree of degrees $a,b$ with disjoint roots. Put $x=P'/P$,
$y=Q'/Q$. The residual $R$ has degree $s$ and is nonzero at the roots
of $Q$. We use these conclusions from the first part.

* For every fixed order, the two normalized expansions of $P,Q$ at
  ordinary roots of $Q$ are determined by one of at most $l\le4$ types
  with small algebraic coefficients. The type parameter satisfies
  a monic polynomial of degree $l$. The residues of $Q^{(j)}/Q$ for
  $1\le j\le l$ span the polynomials of degree below $l$ in this
  parameter. The normalized series are those in (2) of the first part.
* At every target the interpolation identity (2) holds to every fixed
  order eventually, with coefficient multiplier $(3/2)_j/(m+1)_j$.

The idea is to select one common type. Its logarithmic derivative can
be modeled by a function satisfying a Riccati equation. Varying the
initial condition of that equation lets us prescribe a pole at an
arbitrary center. The resulting interpolation identity holds as an
identity of functions of the center. Its local behavior restricts the
residues of one differential so severely that they cannot sum to zero.

## Heights and local parameters

Take a splitting field of the type polynomial over
$\overline{\mathbb F}_p(X)$. Later we will enlarge it by splitting
bounded-degree denominators. In all cases the extension degree $e$
is bounded independently of $p$. Work on the corresponding smooth
projective curve. Height means total pole degree divided by $e$.
Small functions have height $O(s+1)$. For each fixed truncation order
the constants in this bound may depend on that order.

Here are details on the use of this convention.

1. Roots of bounded-degree monic polynomials with small coefficients
   are small by the local valuation bound. Squarefree parts can be
   computed by boundedly many field operations. Outside the coefficient
   poles and discriminant zeros, the distinct roots lift as power series
   at each ordinary point. Thus the branching and collision loci have
   total degree $O(s+1)$, also after any of the bounded extensions here.
2. The extension is separable and tamely ramified for large $p$.
   At a place over $X_0$ of index $e_0$ choose a parameter $u$ with
   $X-X_0=u^{e_0}$, by taking an $e_0$-th root of a unit in the completed
   local ring. Differentiation is $(e_0u^{e_0-1})^{-1}d/du$ and adds
   possible poles only at ramification or existing poles. The analogous
   calculation at infinity uses $1/X$. Thus fixed-order derivatives
   preserve smallness.
3. A primitive linear combination of the finitely many roots gives
   a small power basis. Coordinates of a small element in that basis
   are small by the inverse Vandermonde matrix on the conjugates, working
   in a bounded normal closure. These observations allow dimension counts
   over the base rational function field, with denominators of degree
   $O(s+1)$ for each fixed finite list of small coefficients.

## Isolating poles and recovering both locators

At ordinary places above the roots of $Q$, choose the type occurring
most frequently, counting places and normalizing by $e$. The distinct
type parameters can be separated by polynomial interpolation. Express
the polynomial giving one on the chosen type and zero on the others
in the basis of residue polynomials. Thus
$$
             h=\sum_{j=1}^l c_j^* Q^{(j)}/Q
$$
with small algebraic coefficients has simple poles of residue one at
the chosen ordinary places and no poles at the other ordinary places.
The selected poles have normalized total degree at least
$b/4-O(s+1)$. The total pole degree on the exceptional locus is
$O(s+1)$ since each locator quotient has at worst a simple pole on
the base and the coefficients are small.

The constant term of $h$ at the chosen poles in the parameter $X-v$
is the value of a small function $\lambda/2$. Indeed the first part
supplies the needed Taylor coefficients, and the $c_j^*$ and their
derivatives are small. Consequently $h'+h^2-\lambda h$ has no pole
there. Its remaining poles have normalized total order $O(s+1)$. Write
$$
             h'=F(h),\qquad F(H)=-H^2+\lambda H+\mu,                  \tag{1}
$$
with $\mu$ small.

For $f=x$ and then for $f=y-h$, consider
$$
                    \sum_{i=0}^{10}(a_i f+b_i) h^i .                  \tag{2}
$$
Use coefficients given by the small power basis times polynomials in
$X$ of degree at most $D$. Both $f$ are regular at the selected ordinary
places. Require the Laurent coefficients of orders $-10,\ldots,9$ to
vanish identically for the selected type. At any fixed order the
expansions are small functions of the center, including the derivatives
of the basis elements. Each coefficient of the polynomial multipliers
enters linearly. After taking the $e$ basis coordinates and clearing
fixed denominators we obtain at most $20e(D+O(s+1))$ linear conditions
on $22e(D+1)$ scalars. Take $D$ a sufficiently large fixed multiple
of $s+1$ to obtain a nontrivial solution.

The function (2) now has normalized zero degree at least
$10b/4-O(s+1)$ if nonzero. Outside the selected places the pole budget
is at most $a+O(s+1)$ for $x$, or $b+O(s+1)$ for $y-h$. This includes
the polynomial multipliers at infinity. The exceptional poles of $h$
cost $O(s+1)$ even with the tenth power. Thus (2) vanishes identically.
A nonzero polynomial of bounded degree in $h$ with small coefficients
cannot vanish identically, since at a selected pole where its leading
coefficient is a unit and all coefficients are regular the highest
power has strictly largest pole order. So we have expressed both
$x,y$ as rational functions in $h$ of bounded degree with small
coefficients.

### Denominators, including exceptional zeros

After splitting the reduced denominators we claim the exact form is
$$
 \begin{aligned}
 x&=\alpha+\sum_{i\in I}\frac{A_i}{h-z_i},\\
 y&=\beta+h+\sum_{i\in J}\frac{A_i}{h-z_i},\qquad
 A_i=F(z_i)-z_i',\qquad I\cap J=\varnothing .                        \tag{3}
 \end{aligned}
$$
Here $\alpha,\beta$ and the distinct $z_i$ are small. The polynomial
parts follow by testing at the selected poles, since $x,y-h$ are
regular there.

For a finite denominator root $z_i$ of multiplicity $q$ write
$f_0=N_0(h)/D_0(h)$ for the corresponding reduced $x$ or $y$ and
$D_0(H)=(H-z_i)^qD_1(H)$. A Bézout identity gives
$$
              1=(A(h)f_0+B(h))(h-z_i)^qD_1(h)
$$
with small polynomial coefficients, by bounded-degree elimination.
The function $h-z_i$ has $\gg N$ zeros with multiplicity since it has
that many poles. We need to know that a few exceptional zeros cannot
account for this degree. At any such zero the pole order of $h$ is at
most that of $z_i$. Hence the other factors in the last identity
can have poles there of total degree only $O(s+1)$, using the small
coefficients and the simple base poles of $f_0$. This bounds the
total multiplicity of exceptional zeros too.

At every remaining zero all coefficients are regular, denominator roots
are distinct and the reduced numerator is a unit, excluding the
$O(s+1)$ locus of bad resultants as above. The simple poles of $f_0$
force both $q=1$ and the zero to be simple. Residue one in the base
parameter gives the numerator $h'-z_i'=F(z_i)-z_i'$ there. Equality
at $\gg N$ places gives equality of small functions. A common pole
label in the two expressions would force common locator roots. This
proves (3).

## Prescribing a pole at a variable center

Write
$$
 \tau=\lambda-2h,\qquad
 E(z)=\exp\!\left(\int_0^z\tau(X+w)\,dw\right),\qquad
 U(z)=\int_0^z E(w)\,dw,\qquad d_i=(h-z_i)^{-1}.
$$
For algebraic functions, translation in $X$ denotes the Taylor expansion
using the extended derivation. All calculations in characteristic $p$
are truncated at a fixed order with $p$ sufficiently large.

The solution of (1) with a residue-one pole at $z=0$ is
$h_\infty(z)=h(X+z)+E(z)/U(z)$. Indeed $(E/U)'=\tau E/U-(E/U)^2$.
Also
$$
              1+d_i'+\tau d_i=-A_i d_i^2 .
$$
It follows by logarithmic differentiation that
$$
 \frac{A_i}{h_\infty-z_i}-\frac{A_i}{h-z_i}
       =\frac{d}{dz}\log\big(U(z)+d_i(X+z)E(z)\big),
$$
with the coefficient functions on the left evaluated at $X+z$.
These identities give the normalized series for the two locators
associated to the new solution,
$$
\begin{aligned}
 \mathcal P(z)&=\frac{P(X+z)}{P(X)}
             \prod_{i\in I}\frac{U(z)+d_i(X+z)E(z)}{d_i(X)},\\
 \mathcal Q(z)&=\frac{Q(X+z)}{Q(X)}\frac{U(z)}z
             \prod_{i\in J}\frac{U(z)+d_i(X+z)E(z)}{d_i(X)} .
\end{aligned}                                                        \tag{4}
$$
Both constant terms are one. In particular the logarithmic derivative
of $\mathcal Q$ is the new $y$ minus $1/z$.

Despite the particular solution on the right, the coefficients of (4)
are small for every fixed order. Solve (1) directly at
$h_\infty=1/z+\sum_{k\ge0}h_k z^k$. At the step determining $h_k$
the multiplier is $k+2$, a unit eventually. Substitution into (3)
and integration of the normalized logarithmic derivatives give the
claimed smallness. At each selected ordinary pole these expansions
therefore specialize by uniqueness to the original normalized locator
series. We use this recurrence for specialization, so divisors of
the individual fractions in (4) at a selected pole cause no ambiguity.

Apply the original interpolation identity at the selected poles.
The coefficients of the difference are small and vanish at $\gg N$
places for each fixed order, after deleting $O(s+1)$ possible exceptions
depending on the order. We conclude
$$
 \frac{R(X+z)}{R(X)}\mathcal Q(z)^m
       =\mathcal T_m(\mathcal P(z)^{-1}),\qquad
 \mathcal T_m\left(\sum f_j z^j\right)
      =\sum \frac{(3/2)_j}{(m+1)_j} f_j z^j .                        \tag{5}
$$
The quantifiers mean that for each fixed order this is an identity
of functions of $X$ for all sufficiently large members of the sequence.

## From local orders to finite residues

We can bound the number of terms in the second line of (3) more
precisely. Let $H_0$ be the normalized pole degree of $h$. For each
$i\in J$ the function $h-z_i$ has at least $H_0-O(s+1)$ zeros.
The exceptional-zero argument above shows that all but $O(s+1)$ of
this degree gives ordinary simple poles of $y$. The ordinary poles
of $h$ supply another $H_0-O(s+1)$ poles, and these contributions
are disjoint. Hence
$$
        (|J|+1)H_0\le b+O(s+1),\qquad H_0\ge b/l-O(s+1).
$$
Since the numbers of terms are bounded, $|J|+1\le l\le4$ eventually.

Take any finite place over $X_0$ and write $t=X-X_0$. Measure orders
in $t$, with the bounded ramification denominator described above.
In (5) substitute $z=t^\gamma w$ with $\gamma\ge1$ and the same
permitted denominator. Reduce the coefficients in $w$ at this place.
For any nonzero local function $f$ of order $j$,
$$
 \frac{f(X+t^\gamma w)}{f(X)}
 \quad\text{reduces to}\quad
 \begin{cases}1&\gamma>1,\\(1+w)^j&\gamma=1.\end{cases}               \tag{6}
$$
Indeed, translation of $t^{1/e_0}$ multiplies it by
$(1+t^{\gamma-1}w)^{1/e_0}$ with constant term one. Apply this to the
leading Puiseux monomial of $f$. All higher monomials have strictly
positive order after division by $f(X)$. This works at each fixed
order regardless of the numerator of $j$.

We will use the [auxiliary-prime lemma](paley-multiplier-primes.md)
in its finite truncation form. Its required order depends only on
fixed bounds for the polynomial degrees below. By (5) each such
order is available eventually, simultaneously at every finite place.
The multiplier commutes with the rescaling of $z$, since it is
diagonal on coefficients.

### Excluding higher poles

Take $\gamma$ to be the maximum of the pole order of $\tau$ and the
orders of the $d_i$. Suppose $\gamma>1$. Let $\nu$ be the reduction of
$t^\gamma\tau$ and $b_i$ that of $t^\gamma/d_i$. At least one is
nonzero. All ordinary locator and residual ratios reduce to one.
The reduction $U_0$ of $U/t^\gamma$ satisfies
$$
       U_0(0)=0,\qquad U_0'=1+\nu U_0 ,
$$
since the reduction of $E$ has logarithmic derivative $\nu$ in $w$
and constant term one. Each finite factor in (4) reduces to
$1+(\nu+b_i)U_0$. Also $U/z$ reduces to $U_0/w$.

Thus (5) has the form of the lemma with $\epsilon=0,\ \xi=m$ and
$$
      A(T)=T\prod_{i\in J}(1+(\nu+b_i)T),\qquad
      B(T)=\prod_{i\in I}(1+(\nu+b_i)T).
$$
Here $A,B$ denote polynomials local to this application. The lemma
forces $\nu=0,\ A(T)=T,\ B(T)=1$, so every $b_i=0$ by additivity of
polynomial degree. This contradicts the choice of scale.

### Restricting the simple poles

Now use $\gamma=1$, $W=1+w$. Write $A_0$ for the reduction of
$t\tau$ and $\nu=1+A_0$. The logarithmic derivative of the reduction
of $E$ is $A_0/W$, so that reduction is $W^{\nu-1}$ and the reduction
$U_0$ of $U/t$ satisfies
$$
        WU_0'=1+\nu U_0,\qquad U_0(0)=0,\qquad W^\nu=1+\nu U_0 .
$$
These equalities follow by differentiation and constant terms,
including when $\nu=0$. For $j_i=\operatorname{ord}_t d_i\le1$ the
corresponding finite factor becomes
$$
                W^{j_i-1}(1+(\nu+b_i)U_0)
$$
by (6), where $b_i$ is the reduction of $t/d_i$, zero unless $j_i=1$.
All other ratios in (6) are powers of $W$. Thus after grouping the
powers the reduced (5) reads
$$
       \mathcal T_m(W^\alpha/B(U_0))
         =W^\beta(A(U_0)/w)^m
$$
for some $\alpha,\beta$, with the same polynomial formulas as above.
The case $\epsilon=1$ of the lemma now gives
$\nu=1/k,\ 1\le |k|\le\deg A\le |J|+1\le4$. Consequently the only
possible reductions of $t\tau$ are
$$
        0,\quad -1/2,\quad -2/3,\quad -3/4,\quad
        -2,\quad -3/2,\quad -4/3,\quad -5/4 .
$$
The residue of $\tau\,dX$ in a local parameter is this value times
the ramification index. All the rational representatives are nonpositive
and twelve clears all denominators.

## The sum of the residues

To control infinity, first choose an ordinary finite base point $c$
away from all poles, sites and branch points above it, and send it
to infinity by $X=c+1/T$. Make this change **before** applying the
finite-place conclusion in the new coordinate. Put $J_0=dX/dT$. Then
$$
 h_{\rm new}=J_0 h,\qquad
 \lambda_{\rm new}=J_0\lambda+J_0'/J_0,\qquad
 \mu_{\rm new}=J_0^2\mu,\qquad
 \tau_{\rm new}=J_0\tau+J_0'/J_0 .
$$
These formulas preserve (1). In (3) use $z_{i,\rm new}=J_0 z_i$,
so the corresponding numerator is $J_0^2 A_i$. The logarithmic
derivatives of the transformed locators add only the small terms
$a/T,b/T$ to $J_0 x,J_0 y$. At the selected ordinary poles $h_{\rm new}$
still has residue one. Thus the construction of (4) and (5) repeats
in this coordinate using projective covariance of the interpolation.
At infinity $J_0'/J_0=-2/T$ and $J_0\tau=O(T^{-2})$, so the residue
of $\tau_{\rm new}\,dT$ is two at each unramified place over infinity.

At the $\gg N$ selected ordinary finite poles with $\lambda_{\rm new}$
regular the residue is $-2$. All other finite residues are reductions
of a fixed finite list of nonpositive rationals. The total pole degree
is $O(N)$ by construction. Clear the fixed common denominator. The sum
of the residues is represented by a strictly negative integer of
magnitude $O(N)$ since only boundedly many places lie at infinity.
For large $p$ it cannot vanish modulo $p$.

This contradicts the [residue theorem for a complete curve](https://www.numdam.org/item/10.24033/asens.1162.pdf#page=2).
It excludes the assumed sequence, giving the claimed absolute
$\sqrt p$ defect in the [first part](paley-rank-one-defect.md).
The argument uses the exact interpolation identity at many orders.
A bound for a small excess of positive signs in an arbitrary rectangle
would require a further step.

## A second ending using one residual root

The [stronger output restriction](paley-multiplier-primes.md#determining-both-powers)
also gives a local contradiction. Stay in the original chart with
$\deg R=s>0$ and take a place over a root of $R$ of multiplicity $a_R$.
Since $Q$ does not vanish here, (4) gives the following exponent in (5)
at the simple scale,
$$
      \beta=a_R+m\sum_{u\in J}(j_u-1).
$$
Each $j_u$ is at most one by the higher-pole argument. It is at least
$-O(s+1)$ by the Bézout bound on exceptional zeros of $h-z_u$, since
$y$ is regular at this place. The ramification denominators are bounded.
The finite version of (3) in the auxiliary-prime proof thus gives
$$
   a_R+m\left(\sum_{u\in J}(j_u-1)+\frac{j}{i-j}\right)
          \equiv \rho\pmod p,\qquad
   0\le i,j\le4,\quad i\ne j,\quad \rho\in\{0,-3/2\}.
$$
Clear denominators by a bounded positive integer $D$. Put
$a_*=D(a_R-\rho)$ and let $t_*$ be $D$ times the parenthesis.
Then $0<a_*\le D(s+3/2)<m$ eventually, while
$|a_*+mt_*|=O(m(s+1))=o(p)$. The congruence forces $a_*+mt_*=0$,
impossible since $m$ cannot divide $a_*$. This is the Lean lemma
`residual_root`. This proof uses the bounded cover degree to control
both the orders and their denominators.
