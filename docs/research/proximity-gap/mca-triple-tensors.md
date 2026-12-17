# The sites that can distinguish three messages

Three labels that hit one site lie on a line there. Where in
the same fiber can their messages cease to lie on a line?
The [interpolation operator](mca-certificate-projection.md)
detects each such ordered pair of sites. In this note the
triple itself is the object we move. Moving it does not require
moving the old received values. We can fit a fresh affine
function on the beneficiaries at **each** site.

This distinction lets us use a quotient without assuming that
even one label hits a complete fiber. A small set of targets can
be removed by multiplication by its vanisher. After doing that,
every triple relation holds on a full fiber, though different
sites on that fiber may test entirely different triples.
What controls the number of removed sites is the dimension of
a space of simultaneous solutions one degree higher downstairs.

## 1. A gap in the number of targets

Use a grid $G$ of $n$ distinct field elements partitioned into
complete finite unramified fibers of $\phi=P/Q$ of degree $d$,
where $Q$ is nonzero at the sites. Let $k=d\ell<n$, $d\ge2$.
Take distinct challenges $t_i$, full masks $S_i$ of sizes at
least $A=k+J$ and messages $f_i$ of degree below $k$. Write
$I_x=\{i:x\in S_i\}$. Assume at least two beneficiaries at
each site, and that the compatible received pairs modulo global
codeword pairs form one dimension spanned by the given pair.
These are consequences of
[excess rigidity](mca-excess-rigidity.md) at the unrestricted
maximum for either target BLS agreement, if the prize population
is attainable.

Draw an arrow $x\to a$ for sites on the same fiber if the
points $(t_i,f_i(a))$ for $i\in I_x$ are noncollinear. There
are no loops. Remove any $b\le d-2$ sources $B$, with $b<J$.
Keep all targets, including those in $B$. Write $H$ for the
set of targets still reached, $h=|H|$, and $c_B$ for the
number of common hits in $B$.

**Theorem.** Either $h\ge d+1$, or
$$
             1\le h\le 1+c_B+b\left(
                  \left\lfloor\frac{2(n-A)}{J-b}\right\rfloor-1
                               \right).                         \tag{1}
$$
If $b=0$ and $h\le d$, the entire graph is one star. All
$d-1$ other sites of the target fiber are common hits and
point to its one remaining site. All residual message ratios
belong to $K(\phi)$.

Take $n=2^{30}$, $d=2^{22}$, $\ell=128$, and $A=132d+2451$
or $132d+2452$. The small side of (1) gives the following
upper bounds, without any nominal masks.

| Deleted sources | Arbitrary | None common |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 62 | 61 |
| 2,450 | 149,451 | 147,001 |
| 67,000 | 4,154,001 | 4,087,001 |

For instance, if one deletion leaves 63 targets then it
leaves at least **4,194,305**. These are necessary conditions.
The argument does not force the small side.

## 2. A hyperplane from actual triples

Use the [fiber basis](mca-fiber-defects.md#1-a-common-coordinate-space-for-all-the-fibers).
Write $E=K[X]_{<d}$, $e_x$ for evaluation on $E$, and
$f_i(X)=Q(X)^{\ell-1}g_i(\phi(X))(X)$ where $g_i$ is an
$E$-valued polynomial in $Y$ of degree below $\ell$. For a
triple $T=(i,j,l)$ denote the linear operation
$$
              \partial_T v=(t_j-t_l)v_i+
                      (t_l-t_i)v_j+(t_i-t_j)v_l .
$$
Fix two labels and subtract their affine secant in $t$ from
all message tuples. Call the result the residual, written $F$
for the physical messages. Its two fixed components vanish.
Residualization preserves every $\partial_T$. A residual tuple
of polynomials of degree below $k$ obeying
$$
        \partial_T F'(x)=0\quad(T\subset I_x,\ x\in G)            \tag{2}
$$
is a scalar multiple of $F$. Indeed choose the unique received
record at each site using two beneficiaries. All other hits
hold by (2). Uniqueness of the pair modulo global pairs, then
interpolation on each mask, gives the conclusion. Moreover $F$
is nonzero, or double coverage would make both given rows global.
By the same argument $F(x)=0$ exactly at the common hits.

Define
$$
 D=\langle\partial_T g(y):T\text{ arbitrary},\
               y\in\phi(G)\rangle,\qquad r=\dim D,\qquad
 U_x=\langle\partial_T g(\phi(x)):T\subset I_x\rangle .
$$
We have $r>0$, $U_x\subset D\cap\ker e_x$. The local
equations on maps $M:D\to E$ span exactly the hyperplane
$$
 \boxed{\displaystyle
    \sum_x U_x\otimes e_x =
       \{L\in\operatorname{Hom}(D,E)^*:L(\iota_D)=0\}.}          \tag{3}
$$
Here $u\otimes e$ sends $M$ to $e(Mu)$ and $\iota_D$ is
inclusion. If $M$ kills all the equations, apply it to the
coefficients of the residual $g$. These lie in $D$ by
interpolation at the quotient values and taking triples with
the two fixed labels. The resulting tuple satisfies (2), so
it is a scalar multiple of $F$. Uniqueness of the fiber
expansion gives $M=\lambda\iota_D$ on all the spanning vectors.
Taking the annihilator proves (3).

For example, for each nonzero proper subspace $D'\subset D$
at least $d$ sites have $U_x\not\subset D'$. Otherwise take
a nonzero functional on $D$ vanishing on $D'$ and multiply
it by a nonzero polynomial in $E$ zero at those fewer than
$d$ sites. This gives a nonzero map satisfying all equations
and killing $D'$, impossible for a scalar inclusion. Even
after removing $d-2$ sites the remaining $U_x$ span $D$.
The case $D'=0$ in this last assertion follows because two
independent polynomials can be chosen on $d-2$ sites.

There is a second gap, this time for the number $m$ of active
sources ($U_x\ne0$). At most $d-r$ evaluations can annihilate
$D$, by interpolation. Hence
$$
                 dr-1\le\sum_x\dim U_x\le m(r-1)+d-r .
$$
For $r\ge2$ this forces $m\ge d+1$. For $r=1$, (3) requires
at least $d-1$ active sites and every one is a root of a
fixed nonzero element of $E$. There are exactly $d-1$, all
common hits. In this case the residual messages are that
polynomial times $Q^{\ell-1}$ times scalar quotient messages.

## 3. Turning targets into common zeros

Call the sources outside $B$ regular. A scalar residual tuple
$v(Y)$ is admissible if
$$
               \partial_T v(\phi(x))=0
                  \quad(x\notin B,\ T\subset I_x).
$$
This is a collection of constraints per quotient value. It
does not require a common affine record for the entire fiber.
Write $V$ for the space of such tuples of degree **at most**
$\ell$.

No nonzero admissible tuple has degree below $\ell$. Indeed
for any such tuple both
$$
              Z_B Q^{\ell-1}v(\phi),\qquad
             XZ_B Q^{\ell-1}v(\phi)
$$
have degree below $k$ and satisfy (2). For nonzero $v$ they
are independent, a contradiction. This works over extensions
because the equations are linear. It follows that any basis
of $V$ stays independent over $K(Y)$. Otherwise at a generic
point $z$ there is a nontrivial combination over $K(z)$
vanishing at $z$. Divide by $Y-z$ to contradict the preceding
statement.

Put $R=\dim V$. Append two rows $1,t$ to a basis of $V$
and choose a nonzero minor of size $R+2$. This is possible
because the two fixed residual entries are zero. Its degree
is at most $R\ell$. At a regular source $x$, let $m_x$ count
the selected columns whose labels hit $x$. Subtract multiples
of the two fixed rows from the remaining rows at $\phi(x)$
to make those entries vanish. The minor has order at least
$(m_x-2)_+$ there. Several sources may have the same image.
Charge its order at most $d$ times, giving
$$
       Rk\ \ge\ \sum_{x\notin B}(m_x-2)
                  \ \ge\ (R+2)(A-b)-2(n-b).
$$
This proves $R(J-b)\le2(n-A)$.

Now suppose $h\le d$. For every triple $T\subset I_x$ at a
regular source, $\partial_T(Z_H F)$ vanishes on **every site
of its fiber**. Indeed failures are precisely what $H$ covers.
Use the fiber basis in dimension $d(\ell+1)$ to expand
$Z_H F$, of degree at most $k+h-1$. Each of the $d$ scalar
coefficient tuples is in $V$, by interpolation on the whole
fiber for each separate triple. In particular $R>0$.
Use a basis $v_1,\ldots,v_R$ of $V$ with homogenizations
$V_j(P,Q)=Q^\ell v_j(\phi)$. Then
$$
                 Z_H F=\sum_j p_j(X)V_j(P,Q),\qquad
                        \deg p_j<h .                            \tag{4}
$$
Indeed $\phi(\infty)$ cannot be a grid image, since each
such fiber already has $d$ distinct finite preimages. At
any point off the quotient grid the homogenized basis values
are independent. A dependence would again give an admissible
tuple one degree lower by division, including at infinity.
The leading vectors of the $V_j(P,Q)$ in degree $k$ are
therefore independent. Thus the maximum degree on the right
is exactly $k+\max_j\deg p_j$, proving (4). In particular
$h\ge1$.

## 4. Paying for each exceptional source

The coefficient vector $p(a)$ is nonzero for every $a\in H$.
If all coefficients vanished there, cancel $X-a$ in (4).
The right side would still satisfy the triple constraints
at $a$ of **every regular source on its fiber**, contradicting
an incoming arrow.

Vary $p$ to a tuple $q$ of $R$ polynomials of degree below
$h$. Impose the following homogeneous linear conditions.

* At $a\in H$ require $q(a)=\lambda_a p(a)$. This costs
  $R-1$ dimensions, with $\lambda_a$ uniquely determined
  and linear in $q$.
* At $x\in B\setminus H$ require $q(x)$ to be a multiple
  of $p(x)$. This costs $R-1$ unless $p(x)=0$, in which
  case the cost is $R$ and (4) makes $x$ a common hit.
* At $a\in B\cap H$ require
  $q'(a)-\lambda_a p'(a)\in Kp(a)$. This costs at most
  another $R-1$. Equivalently $q$ agrees with a local scalar
  multiple of $p$ modulo $(X-a)^2$.

Use (4) with $q$ in place of $p$ to obtain $F_q$. The first
condition gives divisibility by $Z_H$, so $F_q$ is polynomial
of degree below $k$. Away from $H\cup B$ the admissible basis
ensures (2). At $a\in H\setminus B$ subtract $\lambda_a F$
and cancel $X-a$ in the coefficient differences to obtain
(2) again. At the exceptional sources the last two conditions
give an actual scalar multiple of $F(x)$ after division, even
at a source which was also a target. So $F_q$ is proportional
to $F$. Independence over $K(Y)$ persists upon extension to
$K(X)$ via $\phi$, hence $q$ is proportional to $p$. Therefore
$$
                    hR\le 1+(h+b)(R-1)+c_B ,
$$
which proves (1). This count extends the
[coefficient argument for nominal masks](mca-fiber-defects.md#5-the-field-left-after-introducing-extras)
to different tests at the individual sources.

If $b=0$ we have $H=\{a\}$ and the $p_j$ are constant.
The tuple $\sum p_j v_j$ vanishes at $\phi(a)$. Cancel the
corresponding factor in (4) to get
$$
          F(X)=\frac{P(X)-\phi(a)Q(X)}{X-a}
                      Q(X)^{\ell-1}v(\phi(X))
$$
with $\deg v<\ell$. Thus the other $d-1$ sites on that
fiber are common. Since $a$ is a target it is not common,
so all those sites point to $a$. This also gives the field
claim.

### Where the small-target argument stops

When $h>d$, expanding $Z_H F$ requires higher-degree
admissible tuples. The generic independence in Section 3
does not apply to that larger space. The gap in (1) cannot
be continued by just using more coefficients of the same
basis. The [small example](mca-fiber-defects.md#6-a-single-extra-site-can-destroy-symmetry)
also illustrates why one exceptional source can matter.

## 5. Rigidity of the graph after one deletion

More is true if $B=\{z\}$ with $z$ not common and $h\le d$.
For each fiber $G_y$ write $H_y=H\cap G_y$. Then

* Every regular source points to **every** other site of
  $H$ on its own fiber and to no others.
* The fiber of $z$ either contains no target or has $z$ as
  its only remaining target.
* $U_z=D\cap\ker e_z$, of dimension $h-1$.

Here is the argument. Let $D_y$ be the span of the $U_x$ of
regular sources on $G_y$. Each lies in the span of
$$
                 u_a(X)=\frac{P(X)Q(a)-P(a)Q(X)}{X-a},
                         \qquad a\in H_y .
$$
Indeed every generating triple is supported on $H_y$ when
evaluated on this fiber. The displayed vectors are a rescaled
interpolation basis there. Across fibers all $h$ vectors are
independent by the
[divided-difference lemma](mca-fiber-defects.md#1-a-common-coordinate-space-for-all-the-fibers).
By Section 2 the sum of the $D_y$ is all of $D$. It is direct,
so with $r_y=\dim D_y$ we get $\sum_y r_y=r\le h$.

For every regular target $a$ its evaluation on the corresponding
$D_y$ is nonzero by the incoming arrow. Its own source therefore
contributes at most $r_y-1$, while other regular sites contribute
at most $r_y$. At $z$ evaluation on $D$ is nonzero by
noncommonness. Summing (3) now gives
$$
    dr-1\le dr-r_{\phi(z)}-h+{\bf1}_{z\in H}+r-1.
$$
Since $r_{\phi(z)}\ge{\bf1}_{z\in H}$, all inequalities are
equalities. Thus $r=h$, $r_y=|H_y|$, and every local space
reaches its allowed dimension. In particular $U_x=D_y\cap
\ker e_x$ at each regular site, proving all three assertions.

## 6. Verification boundary

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaTripleTensors.lean)
proves refitting from triple equations, the simultaneous rank
formula and local capacity bound given rigidity of the maps,
the active count implication, the two integer dimension
comparisons and the BLS budgets. The reduction to rigidity,
the polynomial and minor arguments, the construction and count
of the local conditions and the graph classification are written
proofs.

The [replay](../../../scripts/probes/probe_mca_triple_tensors.py)
uses the five genuine challenges of the 16-site example over
the BLS scalar field. All 256 placements give 12 edges,
10 active sources, tensor rank 11 on a 12-dimensional space,
and six targets before removing the exceptional source.
Afterwards there are three targets and $R=3$, so the exact
bound $h\le1+b(R-1)$ for noncommon deleted sources is attained.
