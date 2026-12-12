# A linear MCA count at quarter rate by removing the moving center

**Written theorem.** Let $4\mid n$, $n\ge10^4$, and $1\le k\le n/4$.
On any $n$ distinct sites over a field of characteristic zero or characteristic
$p>\max(2^{35},1000n)$, every affine line of received words has at most
$2^{94}n$ bad scalars at agreement fraction
$$
                 s=0.499999998 .
$$
Here badness means failure of joint explanation on the witness support.
This is a fixed agreement fraction below the asymptotic Johnson threshold
$1/2$. At $n=2^{30}$ the closed count is 536,870,914 safe errors when
the field size is at least $2^{252}$ under the characteristic condition.
The [second-order bound](sponsor-mca-interpolation-progress.md) gives a
larger radius in the BLS range. The point here is the linear dependence
on length. The [rational arithmetic verifier](../../../scripts/probes/probe_quarter_mca_occupancy.py)
checks the numerical comparisons. This theorem has not been verified in Lean.

## The obstruction and the idea

The [three-rate proof](linear-mca-occupancy.md) turns uniform list
arguments into linear MCA counts by using weighted site frequencies and
a symbolic second equation. At quarter rate its last obstruction is a
differential equation with a harmonic quartic denominator. The
[fixed-word argument](quarter-list-uniform-length.md) uses several
solutions of one equation, whereas the moving challenge gives solutions
to different specializations.

Here we first extract a rational center $r(X,Z)$ interpolating almost
the whole received line, with a horizontal differential equation.
Horizontality restricts its finite poles to a small set, so the vanishing
of its **second derivative in the challenge** at almost all sites forces
that derivative to vanish everywhere. The discriminant now makes the two
coefficients of the affine center proportional modulo its denominator, up
to a small rational correction. Removing this correction leaves a single
received word and a list of rational sections with very small denominators.
This is the new step. Section 4 checks the robustness needed in the
existing fixed-word proof.

Throughout $d=n/4$, $R=1/4$. Extend constants to their algebraic closure
$K$ and retain a finite selection of one witness per distinct scalar.
Write $w_i(Z)=u_0(i)+Zu_1(i)$.

## 1. The two numerical instances of the factor argument

We use the notation $S,C,g,D,v,o_x$ of
[the linear count](linear-mca-occupancy.md#3-the-primary-and-the-possible-exceptions).
Here $D$ is normalized weight, $v$ the derivative degree and $o_x$ the
order at the received point. There are two applications.

| Application | Selected mass $s_0$ | Secondary order $r_0$ | Order tolerance $\tau$ | Denominator allowance $u$ | Variance allowance $\eta$ |
|---|---:|---:|---:|---:|---:|
| Moving line | $s$ | $10^9$ | $10^{-9}$ | $0$ | $2^{-15}$ |
| Fixed list | $0.499996$ | $10^7$ | $0$ | $0.00000085$ | $0.000002$ |

For the fixed list, assume at least $(s_0+3u)n$ genuine agreements per
reduced rational section $N/L$ with $\deg N\le d+un$, $\deg L\le un$.
Only agreements at nonpoles count. Use primary order eight, derivative cap
two, normalized weight strictly below $8s_0$ in each case. The primary
jet degree is at most 15. Fractional selections have mass $s_0 n$.

**Why the rational allowances suffice.** For any equation of normalized
weight below $rs_0$, cap $h\le r$, substitution of a reduced section and
its derivative needs at most $L^{3r}$ to clear denominators. Indeed a term
$Y^j V^l$ needs $j+2l\le 2r+h$ powers. After clearing, the degree is
strictly below $n(rs_0+3ru)$. Thus all the primary and secondary
root-count implications hold. For a derivative of the primary or one
of its coefficients it suffices to use $L^{20}$, giving additive
allowance $20u$ in each normalized evaluation bound. Pairwise overlap
of distinct sections is at most $(R+2u)n$ by cross multiplication.
For a factor group of at least $10^9$ distinct sections remove at most
$19^2$ exceptional jets as in the uniform list proof. The resulting
uniform distribution has variance at most $R-s_0^2+\eta$, since
$2u+1/(10^9-19^2)<\eta$. In the moving case instead use the weighted
alternative in section 2 of the three-rate proof, after its exceptional
deletions. The factor $g=V$ is harmless in either case. For rational
solutions the degree bound below the characteristic makes them constant,
and distinct constants have disjoint hits on the fixed word.

For every cap $h$ used in the verifier put
$$
 Z_v(D,h)=
 \frac{S(r_0s_0,h)-S(r_0s_0-D,h-v)-C(r_0,h)+C(r_0,h-v)}
      {C(r_0,h-v)-C(r_0-1,h-v)}-\tau .
$$
A surviving factor must have $\mathbb E o\ge Z_v(D,h)$.

* For the fixed list this follows directly from the local quotient
  interpolation, since otherwise a second equation coprime to $g$ would
  cut the generic jet curve in at most $15(2r_0)<10^9$ points. This
  uses the whole group before deletions.
* For the moving line use the polynomial unknowns of
  [the bounded-height argument](linear-mca-occupancy.md#5-a-bounded-height-second-equation).
  Write $r=r_0$, $H_0=2^{13}$, $H_1=2^{80}$. The primary has scalar degree
  at most $H_0$ by the primary comparison in the verifier. Use degree
  $H_1-2r$ for the source unknowns modulo $g$ and $H_1$ for the local
  multipliers. The outputs have degree at most $H_1+H_0+19$. The number
  of source unknowns before the scalar expansion is at most $40r^2n$.
  Indeed, the difference in width per common monomial is at most $5n$
  by $D\le4$. There are at most $(2r+1)(r+1)$ common monomials and
  $2(2r+1)$ extra monomials of width at most $(r+1)n$ on the top
  derivative slices. The increment in the denominator of $Z_v$ is
  at least $r^2/100$ for every tested cap. If the mean-order bound
  fails, the surplus persists after expansion since
  $$
     (H_1+1)\tau r^2/100 >
     (H_0+19)(r+1)^2 r/2+2r\cdot40r^2 .
  $$
  The new equation has degree at most $H_1/H_0$ in the
  $(H_0,19)$ embedding, since its jet degree is at most $2r$. Thus its
  regular intersection with $g$ costs at most $2d_0(H_1/H_0)n$ labels,
  $d_0=3H_0\cdot19^2$.

Use all the mean upper bounds in section 4 of the three-rate proof with
$\sigma^2=R-s_0^2+\eta$ and the $20u$ allowance above. The plane
intersection inequality needs no allowance because it concerns the
coefficients. With $g=A+B V$ write $a=\deg_Y B$, $b=\lfloor4D\rfloor$ and
$e=D-R$. For $a=3$, $b\le5$, a squarefree cubic gives
$2\mathbb E o\le3+4e-6R$ by the [cubic discriminant bound](quarter-first-rational-observable.md).
There is a useful replacement for the old collision-of-slopes argument
when the cubic is repeated. It splits into linear factors over the
rational function field, by multiplicities and separability. The same
argument below applies to a quartic with a triple root.

At each site outside the vertical content, the specialization of $B$ has
multiplicity at least $o_x$ at the received ordinate. Thus at least $o_x$
primitive linear factors counted with multiplicity vanish there. Their
specializations on a hitting section each have order at least one.
This holds in the moving case as well, by taking primitive factors over
$K[Z,X]$ and specializing the polynomial identities. At a content site
use the usual lower bound $o_x-1$. The number of content sites is at most
$(e-aR)n$. Hence
$$
        s_0\mathbb E o\le e+20u+(e-aR)+\sigma(b+1)/2 .                \tag{1}
$$
The same coefficient argument applies over an algebraic closure for
the fixed list.

The verifier checks 120 linear intervals and the quadratic interval
in each application. The quadratic margins exceed $0.4$ and the
noncritical linear margins exceed $0.0007$. As in the fixed-word proof,
each comparison uses an affine or convex upper bound and a concave lower
bound on the whole interval. The only remaining case is
$$
              a=4,\quad D=5R+\ell,\quad 0\le\ell\le0.001 .
$$
Put $Z_*=Z_1(D,r_0/2)$, $T=15+9\ell-5Z_*$ and $b_*=2T+2\ell$.
The plane intersection estimate implies that the fraction of sites of
order different from three is at most $T$, using
$\mathbf 1_{o\ne3}\le(o^2-o-1)_++10-5o$.

## 2. Getting an identity before specializing the challenge

Call a site good if the order is three and the cubic coefficient of the
quartic translated to the received ordinate is nonzero there. In the
moving case work over $K(Z)$ when discussing the generic fiber. The
[quartic invariant calculation](quarter-list-harmonic-involution.md#the-two-invariants-on-the-grid)
applies under either set of weights. The cubic invariant vanishes since
$2(1-T)>3e-6R$. A multiple root would force a triple root and splitting,
which (1) excludes. The quadratic invariant now gives at most $b_*n$
sites that are not good. In particular the binary Hessian satisfies
$$
            4BB_{YY}-3B_Y^2=CQ^2,qquad Q=q_2Y^2+q_1Y+q_0.
$$
Take the primitive square root over the polynomial ring in $X,Z$
(or just $X$ in the fixed case). This is possible by unique factorization
since over the algebraic closure the two Hessian roots are double.
Its weight is at most $3R+\ell$ and its scalar degree at most $H_0$.
At any good site $x$,
$Q(x,Y)=q_2(x)(Y-w_x)^2$ with $q_2(x)\ne0$ as a generic identity.
In particular it remains an identity of polynomials after specializing
$Z$, including when the scalar coefficient vanishes.

Use the involution
$$
       \phi(Y)=-\frac{q_1Y+2q_0}{2q_2Y+q_1}.
$$
Discard sections for which the denominator vanishes identically.
For a fixed word this loses at most one section. For the moving line
the denominator is a nonzero equation independent of $V$, hence coprime
to $g$. Its regular intersection with $g$ costs at most $2d_0 n$ by
section 1 of the three-rate proof. For every remaining section $f$ put
$z_f=\phi(f)$, evaluated at its own scalar in the moving case.
After clearing the denominator of $f$ the unreduced numerator and
denominator have degrees at most $(3R+\ell+u)n$ and $(2R+\ell+u)n$.
Both vanish at least $(s_0-b_*)n$ times by the good-site identity.
Consequently the reduced degrees are at most $(R+v_*)n,v_*n$ where
$v_*=\ell+u+2R-s_0+b_*$. Wherever the unreduced denominator is nonzero
on a good site, the image takes the received value. Thus the number
of hits is at least $(1-b_*-2R-\ell-u)n$. For the fixed list the formula
also works at poles of $f$ by evaluating the two linear forms on
homogeneous coordinates.

Clear the sixth power of the image denominator in
$A(X,z_f)+B(X,z_f)z_f'$, with $Z$ specialized if present. Its degree
is at most $(D+6v_*)n$. Each of the indicated hits gives order at least
three by the local substitution for $g$. The verifier checks that three
times their number exceeds the degree bound. The resulting identity
for each section forces a **generic** identity, as follows. With
$\delta=\partial_X-(A/B)\partial_Y$, clear
$B(2q_2Y+q_1)^6$ in
$$
                A(X,\phi(Y))+B(X,\phi(Y))\delta\phi(Y).
$$
This gives a polynomial of $Y$-degree at most eleven and scalar degree
at most $8H_0$ by the quotient rule. It vanishes on every remaining
regular jet. In the fixed case there are more than eleven distinct
arguments. In the moving case, a nonzero polynomial here is coprime to
$g$ and has embedding degree at most 16 in the $(H_0,19)$ embedding.
It therefore costs at most $32d_0n$ labels, already within our bound.
We may assume the polynomial is zero.

It follows that $\phi$ commutes with the differential equation, its
fixed sections are horizontal, and so are infinity and
$r=\phi(\infty)=-q_1/(2q_2)$. These implications use the
[fixed-section calculation](quarter-list-harmonic-involution.md#the-involution-sends-each-polynomial-section-to-a-rational-section).
In particular any finite pole of $r$ lies over a zero of $B_4$,
the leading coefficient of $B$. Else at a pole of order $a$ the right
side $-A/B$ has pole order at most $a$ and the derivative has order
$a+1$. The degree bounds ensure $a<p$ in positive characteristic.
The same observation applies in the fixed case to the original rational
sections and their images. At each good site $r(x)=w_x$.

## 3. Removing the moving center

In this section $u=0$. Over $K(Z)$ let $D_*$ be the monic reduced
denominator of $r$ in $X$. Its radical has degree at most $\ell n$
by the pole restriction. Differentiating in $Z$ can raise the exponent
of each distinct irreducible denominator factor by at most one and
cannot increase growth at $X=\infty$, by expansion in $1/X$.
Thus $\partial_Z^2r$ can be written over
$D_*\operatorname{rad}(D_*)^2$ with numerator of degree at most
$(2R+3\ell)n$, since the original numerator has degree at most
$(2R+\ell)n$. At all good sites this derivative is zero. The verifier
gives $1-b_*>2R+3\ell$, so the derivative is identically zero.
As a rational function in $Z$, $r$ has numerator and denominator
degrees at most $H_0$. A pole of order $a$ in the algebraic closure of
$K(X)$ would have nonzero second derivative of pole order $a+2$, since
$a+1<p$ in finite characteristic. Hence $r$ is a polynomial in $Z$
of degree at most one. Its monic reduced denominator in $X$ belongs
to $K[X]$.

For control at infinity, replace $X$ by $x_*+1/X$ where $x_*\in K$
avoids the grid and the roots of $q_2$ over $K(Z)$. Multiply all
ordinates, sections and the center by $X^d$ in the new coordinate.
Polynomial sections still have degree at most $d$, and this linear
bijection preserves all hits. We use the change only after the
differential argument. Transform $q_j$ by substitution and multiplication
by $X^{(3-j)d+\ell n}$, so the same weight and all good-site identities
hold. Here $\ell n$ is integral. The transformed $r$ grows at most like
$X^d$ at infinity. Write, in the new coordinates,
$$
 r=\frac{N_0+ZN_1}{D_*},\qquad
 q_2=D_*L,\qquad q_1=-2(N_0+ZN_1)L
$$
with $D_*,N_0,N_1\in K[X]$, $\deg N_i\le d+\deg D_*$ and
$L\in K[Z,X]$. A shift of the scalar origin makes $N_0$ coprime
to $D_*$, since only finitely many shifts are forbidden. This also
preserves the family of received words and joint explainability.

Let $U$ be the monic locator of the good sites. The nonzero discriminant
$\Delta=q_1^2-4q_2q_0$ is divisible by $U$. Write $\Delta=UJ$.
Then $\deg_X J\le(b_*+2\ell)n$ and $L\mid J$ since $L\mid\Delta$
and $q_2$ has no generic zero on $U$. In particular both $L$ and $J$
have small $X$-degree. Reduce
$$
                  UJ\equiv 4L^2(N_0+ZN_1)^2\pmod{D_*}
$$
and its $Z$ derivative at zero. Multiply the derivative by $J$,
subtract the original times $J_Z$, and cancel $4N_0$ modulo $D_*$.
This gives
$$
 P N_1-Q_* N_0=D_* T_0,\qquad
 P=2L^2J|_{Z=0},\qquad Q_*=(L^2J_Z-2LL_ZJ)|_{Z=0}.
$$
Choose the earlier shift also to keep $P\ne0$. Both coefficients have
degree at most $a_*=3(b_*+2\ell)n\le un$ with **the fixed-list value**
$u=0.00000085$, and $\deg T_0\le d+a_*$.

Except at most one scalar with $P+zQ_*=0$ identically, form
$$
                F_z=\frac{P f_z-zT_0}{P+zQ_*}.
$$
At every good hit away from denominator zeros this equals $N_0/D_*$.
Use that fixed received word on the good sites and arbitrary values
elsewhere. These sections meet the fixed-list degree bounds and have
agreement fraction at least $s-b_*-u\ge0.499996+3u$.
For any one image the possible $f_z$ form an affine family in $z$.
If two distinct scalars give the image, both coefficients of that
family are polynomials of degree at most $d$, and on undoing the
coordinate change they have degree below the **original** $k$ by
interpolation between the two actual messages. Each bad scalar then
requires a hit at a site where the affine message and received value
are distinct affine functions. Such a site serves at most one scalar.
Hence every image accounts for at most $n$ labels.

## 4. The fixed rational list and total cost

Suppose a fixed-list factor group has $10^9$ members. Apply sections
1 and 2 with the fixed parameters. The remaining squarefree harmonic
case satisfies the assumptions of the
[orbit-unit argument](quarter-list-orbit-units.md) with the following
checks for rational sections.

* The exceptional base set $E$ depends only on $A,B$ and the received
  data. Include infinity and all grid failures of the clean conditions,
  giving $|E|\le1+(7T+12\ell)n$. Every section and every finite image
  is regular over the stable and clean points, because $B_4$ is a unit
  there and the pole-order argument in section 2 applies to both.
  The linear contact numerator $2q_2N+q_1L$ for a section $N/L$ has
  degree at most $(2R+\ell+u)n<p$ in finite characteristic.
* Over a stable point this excludes contact of distinct solutions at a
  regular value, exactly as for polynomial sections. At a clean point
  the local intersection proof uses only regular expansions. In
  particular, a hit has order two in $B(X,f)$ and simple contact
  with $r$ because the image has no pole there. Thus for the quotient
  $v_f$ of the two monic orbit quadratics, both $v_f$ and $1-v_f$
  are units outside the places over $E$. Discard the possible section
  equal to $r$. Each image has at most two preimages.
* The height of the original rational section is at most $(R+u)n$.
  Consequently the preliminary estimate $4\mathrm h(f)+(4R+\ell)n$
  for $\mathrm h(v_f)$ is still less than $3n$. The estimate
  $\mathrm h(W)<9n$ for the square of the branch value is unchanged.
  These bounds ensure separability when needed. In particular the
  cross ratio in the Riccati argument has absolute degree at most
  $4(9+3\cdot6)n<p$ in finite characteristic.

The orbit-unit argument gives normalized heights
$\mathrm h(v_f)\le |E|$ and $\mathrm h(W)\ge(n-|E|)/2$.
Apply the [Riccati argument](quarter-list-uniform-length.md#the-riccati-equation-on-the-quotient)
to five distinct images. Interpolation of the coefficients gives
$\mathrm h(W)\le 160|E|+20$ when the quadratic coefficient is nonzero.
Otherwise three distinct squares and the constant cross ratio give
$\mathrm h(W)\le20|E|$. Both contradict the lower bound since
$7T+12\ell<0.0016$ and $n\ge10^4$. This rules out the group. Hence the
fixed list has at most $2\cdot10^9+15$ distinct sections.

Finally let $C_{\rm occ}$ be the coefficient in (2) of the
[weighted alternative](linear-mca-occupancy.md#2-the-weighted-alternative-for-arbitrary-bad-witnesses)
at the moving parameters, and set $C_{\rm del}=80d_0+H_0$. The cost of
the harmonic case per unit length is at most
$C_{\rm harm}=H_0+2d_0+32d_0+1+2\cdot10^9+15$.
All stages together give the coefficient
$$
 H_0+6H_0\cdot 19+
 2\big(C_{\rm del}+\max(16,C_{\rm occ},2d_0H_1/H_0,C_{\rm harm})\big)
 =5{,}237{,}066{,}650{,}570{,}573{,}586{,}247{,}622{,}656<2^{94}.
$$
The arithmetic can be replayed with
`python3 -B scripts/probes/probe_quarter_mca_occupancy.py`.
This bounds the number of bad parameters at one fixed fraction. It
does not locate the sharp crossing of the prize budget.
