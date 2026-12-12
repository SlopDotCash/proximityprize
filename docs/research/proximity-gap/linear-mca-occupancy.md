# A linear MCA bound beyond Johnson at three rates

Let $n$ distinct points of a field of characteristic zero or characteristic
$p>\max(n,2^{18})$ be given. Let $1\le k\le Rn$, and let the messages be
polynomials of degree below $k$. Fix any pair of received words, with value
$w_i(Z)=u_0(i)+Zu_1(i)$ at site $x_i$. For the following rates, the number of
distinct scalars $z$ admitting a message with at least $sn$ agreements on
which the pair is not jointly explainable is at most **$2^{55}n$**.

| $R$ | $s$ | Certified bound divided by $n$ |
|---|---:|---:|
| 1/2 | 181/256 | 25,638,900,051,791,644 |
| 1/8 | 3533/10000 | 6,394,123,518,113,248 |
| 1/16 | 2499/10000 | 3,201,182,730,542,808 |

All three have $s^2<R$. The agreement thresholds are fixed independently
of the length. At $n=2^{30}$, for instance, fields of size $q\ge2^{213}$
satisfying the characteristic condition meet the $2^{-128}$ MCA target
at these radii. This is a written proof with an
[exact numerical certificate](../../../scripts/probes/probe_linear_mca_occupancy.py).
It does not give exact first failures. The [higher-budget bounds](sponsor-mca-interpolation-progress.md)
reach farther at BLS size.

## Idea and scope

The [first-order method](https://eprint.iacr.org/2026/2056) puts the scalar,
message and derivative on a surface and can charge two powers of $n$. A
second equation would leave only a curve and one power of $n$. The
[uniform half-rate](half-list-uniform-length.md) and
[low-rate](low-rate-uniform-lists.md) list proofs find that equation by
bounding how many words agree at each site. For the scalar problem the
received word moves. Two witnesses can share many more than $k$ sites, so
the same pairwise argument is unavailable.

We replace it by an alternative. Either a suitably weighted distribution
of witnesses has the required small variance, or ordinary weighted
interpolation already proves a linear bound. In the small-variance case we
perform the second interpolation with $Z$ symbolic. Keeping local
multipliers as unknowns bounds the scalar degree independently of $n$.
These are the two new steps in the transfer. This addresses a subrange of
the [linear MCA question](https://starks.provably.fast/threads/bt1_bd6475703351b9155e5975b8).
The argument requires explicit coefficient inequalities from the list
proofs. A bare bound on scalar list size does not supply them.

## 1. Counting witnesses on curves

Select one bad message $P$ per distinct bad scalar. We may work with any
finite selection. Write $A=\lceil sn\rceil>k$. The full agreement set of
each selected message lacks a joint explanation, since it contains a set
lacking one.

Use $X$ as transcendental Taylor center. In the affine coordinates
$(Z,Y,V)$ representing $(z,P(X),P'(X))$, embed by all monomials of
$Z$-degree at most $H$ and total degree at most $B$ in the other coordinates.
The degree of the projective closure is at most $3HB^2$, or $2HB$ with
$V$ omitted, by the Hilbert polynomial calculation of
[the shortened Taylor proof, sections 2–3](sponsor-mca-interpolation-progress.md).
The dimensions of the two respective regions are three and two. Use
geometric degrees over the algebraic closure of the rational function field
in $X$.

If witnesses satisfy $g(Z,X,Y,V)=0$ of degrees at most $(H,B)$ and have
nonzero separant in its highest active jet, then a cover by curves and
points of total degree $d$ contains at most $2nd$ such witnesses. In fact,
on each curve, if there are $h<k$ common agreement sites, a proper
received-site cut retains fraction $(A-h)/(n-h)$. Subtract the interpolated
common values and divide by the common locator to use only $k-h$ Taylor
coefficients. Section 3 of the linked proof gives embedding degree at most
$2(k-h)$, since $S$, $J$, and $SV$ in section 2 there have degrees at most
$(H,B)$ for the order-one equation. At order zero use $S=g_Y$ and
$J=g_X$. The product of degree and incidence loss is at most $2kn/A\le2n$.
If $h\ge k$, interpolation forces a fixed affine message pair, giving at
most $n-A+1$ bad parameters. The curve estimate follows by Bézout.

Two consequences will be useful.

* An ordinary equation in $Z,X,Y$ of bidegree at most $(H,B)$ with $B<p$
  costs at most $(H+6HB)n$ witnesses. Pure scalar factors over the rational
  function field cost $H$. The squarefree product of the other factors has
  nonzero separant coprime to it, since each factor has positive $Y$-degree
  below the characteristic. The regular part costs $2n(2HB)$ and the
  singular intersection consists of at most $2HB$ points.
* Let $H_0=2^{13}$, $b_0=19$, $d_0=3H_0 b_0^2$. A positive-$V$ primitive
  irreducible $g$ of bidegree at most $(H_0,b_0)$ and another coprime
  equation of these bounds cut out curves and points of total degree at
  most $d_0$. Thus regular solutions of $g$ on that intersection cost at
  most $2nd_0$. For singular solutions intersect $g$ with $g_V$, then
  successively differentiate in the highest active jet as in
  [section 4](sponsor-mca-interpolation-progress.md#4-paying-for-singularities).
  At most $b_0+1$ regular stages on that first intersection and one
  terminal polynomial cost at most $[2(b_0+1)d_0+H_0]n$.

Coprimality is taken before extending scalars. The dimension bound on a
proper intersection is preserved by field extension. In positive
characteristic all jet derivatives used below have degrees below $p$.

## 2. The weighted alternative for arbitrary bad witnesses

Write $\mathbb E$ for the uniform average over sites and
$\eta=2^{-15}$. Given a family of $M>0$ witnesses, assign each member $i$
weights $a_{ix}\in[0,1]$ on its agreement sites with $\mathbb E a_i=s$.
This just uses one fractional site if needed. Among distributions
$\lambda_i\in[0,2/M]$ summing to one choose a minimizer of
$$
 B_* = \mathbb E p_x^2,\qquad p_x=\sum_i\lambda_i a_{ix}.
$$
Existence follows from compactness. Either
$$
 \mathbb E(p_x-s)^2\le R-s^2+\eta,                                      \tag{1}
$$
or $B_*>R+\eta$. In the latter case at least half the members have
$\mathbb E(p_x a_{ix})\ge B_*$. Indeed every unsaturated member has
inner product at least that of every positive-mass member, by varying
the distribution toward it and taking a one-sided derivative. Average
over the positive-mass members. At most $M/2$ members are saturated.

In this latter case set
$$
 m=\lceil9s/(2\eta)\rceil,\quad
 B=\lceil ms/R\rceil,\quad H=\left\lceil\frac{BR(m+1)}{m\eta-3s}\right\rceil.
$$
Give site $x$ multiplicity $m_x=\lfloor mp_x\rfloor$. The retained half
have total multiplicity on their true hits at least $nW$ with
$W=mB_*-s$, using the fractional weights to lower-bound the sum. Use an
ordinary interpolant $F(Z,X,Y)$ of normalized weight
$\deg_X/n+R\deg_Y<W$ on monomials. Its $Y$-degree is at most $B$, since
$B_*\le s$. Before adding scalar coefficients the column count is at least
$nW^2/(2R)$ by integrating the decreasing positive part. At all sites the
ordinary local constraints total at most $n(m^2 B_*+ms)/2$, by summing
$m_x(m_x+1)/2$. The difference divided by $n$ is greater than
$$
                \frac{mB_*}{2R}(m\eta-3s).
$$
This follows by expanding $W^2$ and using $B_*>R+\eta$.
Every matrix entry has $Z$-degree at most $B$. Taking unknown coefficients
of scalar degree at most $H$ multiplies the columns by $H+1$ and the rows
by at most $H+B+1$. The strict surplus persists by the choice of $H$ and
$m^2 B_*+ms\le mB_*(m+1)$. Thus a nonzero $F$ exists which vanishes after
substitution on the retained half by root counting. Section 1 proves
$$
                         M\le 2(H+6HB)n.                                \tag{2}
$$
In particular, for any larger family the distribution obeys (1). We use
only the weighted average in (1) from now on. We do not require any lower
bound on the individual masses.

## 3. The primary and the possible exceptions

For the rest of the proof take the normalized monomial weights
$1/n,R,R$ on $X,Y,V$ and write
$$
 S(w,h)=\sum_{j\ge0,\,0\le l\le h}(w-R(j+l))_+,
 \quad C(r,h)=(h+1)r(r+1)/2-
 \sum_{j=0}^{r-1}(2j+1-r)_+(j+h+1-r)_+ .
$$
Use the [local quotient calculation](sixteenth-list-quotient-jets.md#the-local-quotient).
At site $x$, substitute $(X,Y,V)=(x+u,w_x(Z)+uz,z+uz_1)$ with $z,z_1$
formal local variables unrelated to the scalar $Z$. The local image
modulo $u^r$ at $V$-degree at most $h$ has dimension $C(r,h)$. It has a
constant basis, since translating $X,Y$ first reduces the basis computation
to the origin. With $r_0=11,6,5$ respectively, put $P_0=r_0s$. The
primary has $V$-degree at most two and weight strictly below $P_0$.
Its jet degree is at most $b_0$. The certificate checks
$$
 (H_0+1)\big[S(P_0,2)-C(r_0,2)\big]>b_0 C(r_0,2).
$$
The same scalar coefficient count as in section 2 gives a nonzero
polynomial of scalar degree at most $H_0$ vanishing on every selected jet.

Factor over the base field in $Z,X,Y,V$. The product of factors independent
of $V$ costs at most $(H_0+6H_0b_0)n$ witnesses by section 1. Assign the
rest to at most two factors of positive $V$-degree. Fix such an irreducible
$g$. Its weight is $D<P_0$ and $v=\deg_Vg$ is one or two. It stays
irreducible after localizing in $Z$, in $X$, or in both, since it depends
on $V$. Remove its singular solutions at the cost in section 1.

If $g$ is proportional to $V$, every solution is constant since $p>n$
in positive characteristic. Each bad constant meets at least $A$ affine
received values, of which at least two are distinct as affine functions.
Thus it consumes at least $A-1$ pairs of distinct functions indexed by
sites. No pair is consumed twice. The count is at most
$\binom n2/(A-1)\le n/s\le16n$.

When $v=1$ and $g=A_0+B_0V$ with $A_0\ne0$, put $a=\deg_Y B_0$ and
factor $B_0=C_0(Z,X)B_1(Z,X,Y)$ into content and primitive part in $Y$.
For $0\le j\le a$, delete witnesses on which $\partial_Y^j B_1$
evaluates identically to zero. These nonzero polynomials are coprime
to $g$ and have the same bidegree bounds, so this costs at most
$2(b_0+1)d_0 n$. The total deletion coefficient in either case is at most
$$
                    C_{\rm del}=4(b_0+1)d_0+H_0 .
$$

## 4. The mean contact bound with moving received values

For each remaining group either (2) proves the required estimate or use
the distribution in (1). Write $\sigma^2=R-s^2+\eta$. Define $o_x$ to be
the local order of $g$ **over the rational function field in $Z$**, before
specialization. All lower orders vanishing over this field vanish as
polynomial identities in $Z$, hence survive at the selected scalars.
By the local binomial argument $o_x\le D/R+v$ since $g$ is primitive in
$X$ over this field. The partial $g_V$ has order at least $o_x-1$ at
every hit, by differentiating the local substitution in $z_1$. Its
evaluation is nonzero and has degree at most $(D-R)n$. Average the
weighted hitting inequalities, then apply Cauchy–Schwarz to obtain
$$
 \mathbb E[p o]\le s+D-R,\qquad
 \mathbb E o\le 1+(D-R)/s+(D/R+v)\sigma/(2s).
$$

For $v=1$ use also $e=D-R$, $b=\lfloor D/R\rfloor$, $K=b+1$. The
[plane intersection estimate](linear-contact-quotient.md) on $A_0,B_0$
is applied over the algebraic closure of the rational function field in
$Z$ with the same received functions. It gives
$$
       \mathbb E(o^2-o-1)_+\le aD+be-abR.
$$
The [coefficient and content estimates](half-list-coefficient-derivatives.md#vertical-derivatives-and-the-common-factor-of-the-coefficients-in-x)
also transfer. For explicitness, put
$$
 \phi_j(o)=\max(o-j-1,{\bf1}_{o\ge j+1}),\quad
 H(o)=\begin{cases}0&o\le a,\\ \max(1,o-a-1)&o>a,\end{cases}
 \quad Q_j(o)=\begin{cases}\phi_j(o)&o\le a,\\(o-j-1-H(o))_+&o>a.\end{cases}
$$
The three inequalities used are
$$
 \begin{aligned}
 \mathbb E[H+sQ_j]&\le e-jR+\sigma\max_{0\le l\le K}Q_j(l)/2 &&(j<a),\\
 \mathbb E[H+Q_a]&\le e-aR,\\
 (s+(1-s)/2)\mathbb E o&\le s+e+(1-s)a/2+\sigma K .
 \end{aligned}
$$

Here is why specialization causes no loss. Compute
$h_x=\operatorname{ord}_x C_0$ symbolically. The local content bounds give
$h_x\ge H(o_x)$. At a hit the evaluation of $\partial_Y^j B_1$ vanishes
to order at least $(o_x-j-1-h_x)_+$, strengthened to $\phi_j(o_x)$
when $h_x=0$. These are polynomial identities for the lower Taylor
coefficients in the translated variables, true over the rational function
field and therefore true identically in $Z$. We selected a polynomial
primitive part $B_1$, and deleted all its relevant identically vanishing
evaluations, so the ordinary degree count applies. Adding the content cost
$\sum h_x\le\deg_X C_0$ gives $\mathbb E[H+pQ_j]\le e-jR$ by monotonicity
of $h+p(o-j-1-h)_+$ in $h$. At $j=a$ the derivative is independent of
$Y$ and the inequality holds with $p=1$. For the last inequality, set
$c=\deg_X C_0/n$. Then $\mathbb E o\le a+2c$ and the same count at
$j=0$ gives $\mathbb E[p o]\le s+e-(1-s)c+\sigma K/2$ by bounding the
covariance with $\min(h,(o-1)_+)$. Use (1) once more on $o$ itself.
No two witnesses need to have the same challenge.

## 5. A bounded-height second equation

Set $r=425$. For every possible $D,v$ the numerical certificate gives
a cap $v\le h\le425$ for which the preceding inequalities imply
$$
 S(rs,h)-S(rs-D,h-v)-C(r,h)+C(r,h-v)
 -(C(r,h-v)-C(r-1,h-v))\mathbb E o\ \ge 2.                            \tag{3}
$$
It checks $v=2$ and the high-weight linear intervals with the ordinary
estimate. For the other linear intervals it uses nonnegative rational
combinations of the inequalities in section 4, checking the resulting
majorization on each integer order $0,\ldots,K$. For a fixed cap and
fixed combination the lower bound is concave in $D$, so the interval
endpoint checks suffice.

Work first over the rational function field in $Z$. From the monomials
of weight below $rs$ and $V$-degree at most $h$, choose a basis of their
span modulo multiples of $g$, using **individual monomials**. Its size
is at least $n[S(rs,h)-S(rs-D,h-v)]$ by the
[leading monomial ceiling cancellation](half-list-uniform-length.md#a-source-bound-uniform-in-the-length).
For each site add a local multiplier with $C(r-o_x,h-v)$ independent
basis elements of the image at order $r-o_x$. Use the constant origin
basis and its polynomial lifts in the translated variables. Require the
local image of the sought equation to equal $g$ times that multiplier
modulo $u^r$. These equations take values in the fixed local image of
dimension $C(r,h)$. The cost is at most $n C(r,h)$ rows. As the
successive rank increments in $r$ are nondecreasing, (3) gives at least
$2n$ more columns than rows.

All matrix entries have scalar degree at most $H_0+b_0$. For a source
monomial, shifting by the affine received value costs at most its jet
degree $\lfloor rs/R\rfloor\le1700$. For a multiplier, the translated
basis is constant after the substitution. The only scalar cost is the
translated $g$. Shifting its $Y$ argument adds at most $b_0$ to its scalar degree. The fixed local image
basis has constant change-of-basis coefficients.

Take polynomial unknowns in $Z$ of degree at most $H_1=2^{38}$. Since
$$
       2(H_1+1)>(H_0+b_0)(426)425(426)/2\ge (H_0+b_0)C(r,h),
$$
the system still has a nonzero solution over the base field. If its
source were zero, every local multiplier would vanish by injectivity of
multiplication by $g$ from order $r-o_x$ to order $r$, a contradiction.
The source gives an equation $Q$ coprime to $g$ by the choice of the
basis and Gauss' lemma. All local congruences are polynomial identities
in $Z$, so applying them to each witness gives order at least $r$ at
every agreement. The degree bound implies $Q$ vanishes on all those
jets.

In the embedding with $(H_0,b_0)$, this new equation has degree at most
$H_1/H_0=2^{25}$. Indeed each monomial splits into this many factors by
partitioning its scalar exponent and its jet factors separately, since
$1700\le b_0 2^{25}$. Intersecting with $g$ gives total degree at most
$d_0 2^{25}$ and dimension at most one. All remaining witnesses are
regular on $g$, so section 1 bounds their count by $2d_0 2^{25}n$.

## 6. Arithmetic and limits of the result

The resulting coefficient of $n$ is
$$
  H_0+6H_0 b_0+
  2\left(C_{\rm del}+
  \max\{2(H+6HB),2d_0 2^{25},16\}\right).
$$
Run `python3 -B scripts/probes/probe_linear_mca_occupancy.py` to check the
inequalities and the table above. The 52, 38 and 116 low linear intervals
have minimum normalized surpluses at least 2, 14 and 3, respectively.
All floating-point choices of dual coefficients are certified by rational
inequalities before use.

The argument proves a linear count only on the three stated ranges.
The quarter-rate coefficient bounds in this route leave a harmonic quartic
exception. The existing [fixed-word proof](quarter-list-uniform-length.md)
uses several solutions of the same specialized equation. Distinct challenges
do not give those solutions. Similarly no claim follows at every agreement
above the entire first-order curve.
