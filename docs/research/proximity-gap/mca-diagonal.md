# A rational interpolant on the graph of a power

Suppose a polynomial is observed on the fibers of $X\mapsto X^m$.
On each fiber it usually agrees with a polynomial of degree at most
$d$. The local answers may be chosen independently. How many
exceptions are necessary before the global polynomial can contain
a power outside the first $d+1$ residue classes?

The key operation is to pull apart two variables that seem to be
the same. Regard $X$ as a parameter and interpolate the local
answers in an independent variable $Y$. The interpolant can be
rational even when the answer we seek is polynomial. Returning
to $Y=X^m$ forces a divisibility. All the zeros of a denominator
must then be accounted for by intersections with the numerator.
This costs an extra $m$ per unit of degree in $Y$. The one unit
of precision that matters comes from keeping track of the leading
terms at infinity when counting those intersections.

This gives a direct proof for arbitrary numbers of fibers. It
avoids classifying singular moment matrices. It also explains
a sharp limitation. When the last degree inequality becomes an
equality, a geometric series can fit exactly in the denominator
and disappear on restriction to the graph.

## Concentration theorem

Let $K$ be a field. Let $I$ contain $s=q+h$ distinct nonzero
values $y$ for which $X^m=y$ has $m$ distinct solutions in $K$.
Here $q,h\ge1$. Write $Z(X)=\sum_{j=0}^{m-1} X^j F_j(X^m)$.
Assume
$$
    0\le d<m,\qquad (s-1)d<m,\qquad \deg F_j<q\quad(j>d).
$$
For each $y$ prescribe an arbitrary $W_y(X)$ of degree at most $d$.
Let $e$ be the number of sites above $I$ where
$Z(x)\ne W_{x^m}(x)$. Put $M=m-d$.

**Theorem.** If any $F_j$ with $j>d$ is nonzero, then
$$
 e\ \ge\
 \begin{cases}
    rM & h=2r-1,\\[2pt]
    rM+\lceil rM/(s-1)\rceil & h=2r.
 \end{cases}                                                   \tag{1}
$$

In particular the templates can be chosen **after** the polynomial,
independently on each fiber. With $d=0$ this controls the sum of the
largest value multiplicities across several fibers. They need not
come from the same value or even a fixed rational function of $y$.

## Proof

Subtract $\sum_{j\le d}X^jF_j(X^m)$ from $Z$ and its restriction
from each template. Denote the new polynomial and templates by the
same letters. Thus $\deg Z<qm$. It will be enough to show that
$Z$ contains only residues from zero through $d$.

First let $h=2r-1$ and suppose $e<rM$. We interpolate over $K(X)$
in the independent variable $Y$. Find a nonzero pair $(A,B)$ with
$$
 \deg_Y A\le r-1,\quad \deg_Y B\le q+r-1,\qquad
     B(X,y)=A(X,y)W_y(X)\quad(y\in I).
$$
There are $s+1$ unknowns and $s$ equations. We have $A\ne0$
since $B$ alone cannot vanish at all $s$ sites. There is a
polynomial solution with
$$
            \deg_X A\le(r-1)d,\qquad \deg_X B\le rd.
$$
Indeed interpolate $B$ first on $q+r$ sites using the proposed
values $A(X,y)W_y(X)$. The remaining $r-1$ equations on the
$r$ coefficients of $A$ have entries of $X$-degree at most $d$.
Take a minimally dependent set of columns. With $l+1$ columns,
use $l$ independent rows and their signed minors, including the
empty minor if $l=0$. This produces a nonzero kernel vector of
degree at most $ld$ and interpolation gives the bound for $B$.

The polynomial
$$
           B(X,X^m)-A(X,X^m)Z(X)
$$
has degree at most $(q+r-1)m+rd$ and at least
$sm-e>(q+r-1)m+rd$ distinct roots. Thus
$$
           B(X,X^m)=A(X,X^m)Z(X).                               \tag{2}
$$
Every coefficient block of $A$ has degree below $m$, so its
substitution is nonzero.

### Removing common factors

If $B=0$, equation (2) already gives $Z=0$. Otherwise cancel
the polynomial gcd in $K[X,Y]$, including any common content.
Write the reduced pair as $a,b$. Its degree bounds in both
variables can only decrease. The common factor also specializes
to a nonzero polynomial, so (2) holds for $a,b$. Let
$u=\deg_Y a$. At most $r-1-u$ of the interpolation conditions
can be lost. Each lost condition requires a different factor
$Y-y$ in the gcd. Since both reduced polynomials have $X$-degree
below $m$, the highest $Y$-block controls the degree on substitution.
Equation (2) and $\deg Z<qm$ now imply
$$
         \deg_Y b\le q+u,\qquad
         \deg_X [Y^{q+u}]b < v,\quad v=\deg_X[Y^u]a .
$$
The strict inequality uses $\deg 0=-\infty$.

There are at least $q+r+u>q+2u$ retained sites. On them repeat
the interpolation with bounds $u,q+u$ in $Y$. There is a solution,
namely $a,b$, and the same minor argument gives a polynomial
solution with first component of $X$-degree at most $ud$. It has
the same ratio, since the determinant of two such solutions has
$Y$-degree at most $q+2u$ and vanishes at every retained site.
As $a,b$ are coprime in $K[X,Y]$, this new solution is a polynomial
multiple of $a,b$. Hence
$$
         D=\deg_X a\le ud,\qquad \deg_X b\le D+d.                \tag{3}
$$
For the second inequality interpolate $b$ from $aW_y$ on any
$q+u+1$ retained sites.

### Where the last degree goes

Suppose $u>0$. Take the Sylvester resultant $R(X)$ in $Y$ with
declared degrees $u,q+u$. It is nonzero by coprimality over $K(X)$
and the exact first degree. Padding the second input only multiplies
the ordinary resultant by a power of the leading coefficient of $a$.
The Bézout identity and (2) give
$$
               a(X,X^m)\mid R(X),\qquad um+v\le \deg R .
$$
Every determinant term uses $q+u$ coefficients of $a$ and $u$ of
$b$. One of them comes from the highest-degree row. It is a top
coefficient, with $X$-degree at most $v$ in either case. Its usual
allowance was at least $D$. Thus we save at least $D-v$, obtaining
$$
 \begin{aligned}
   um+v &\le (q+u)D+u(D+d)-(D-v)\\
        &\le v+(q+2u)ud.
 \end{aligned}
$$
It follows that $m\le(q+2u)d\le(s-1)d$, a contradiction.
Consequently $u=0$. By (3) the denominator is constant and the
numerator has $X$-degree at most $d$. This proves the odd case.

For $h=2r$ delete any one fiber. Each remaining set has at least
$rM$ discrepancies by the odd case. Summing gives
$(s-1)e\ge srM$ as claimed. This proof actually needs only
$(s-2)d<m$ in the even case.

## A counterexample at equality

The strict inequality in the odd case cannot in general be replaced
by a weak one. Let $r\ge2$, $s=q+2r-1$, $q>1$, $r\mid(s-1)$.
Take $d\ge1$, $m=(s-1)d$ and a field containing a cyclic group
of order $sm$. Use that entire group, so $I=\mu_s$. Set
$$
     T=X^d,\quad U=TY,\quad
     A=1+U+\cdots+U^{r-1},\qquad
     B=T^r-Y^{s-r}.
$$
The prescribed template at $y$ is
$W_y(X)=y^{s-r}(yX^d-1)$. Then $A(X,y)W_y(X)=B(X,y)$.
The polynomials $A,B$ are coprime over $K(X)$ as polynomials in
$Y$. Indeed $U$ at a root of $A$ is a nonidentity $r$th root
of unity, and substitution into $B$ leaves a nonzero rational
function of $X$.

On the graph put $U=X^{sd}$ and $l=(s-1)/r-1$. Then
$$
 B(X,X^m)=X^{rd}(1-U^{rl}),\qquad
 Z(X)=\frac{B(X,X^m)}{A(X,X^m)}
     =X^{rd}(1-U)\sum_{j=0}^{l-1}U^{rj}.
$$
This is polynomial of degree $qm-(r-1)d$. Its lowest power
$X^{rd}$ lies strictly between $d$ and $m$. Thus it has a
forbidden residue.

The only possible discrepancies are the zeros of $A$.
There $U^r=1$ and $U\ne1$. The template is nonzero and the
ratio of $Z$ to it equals $-l$, since $X^{rd}y^{r-s}=1$.
This ratio differs from one because the characteristic does
not divide $(s-1)/r$. The map $x\mapsto x^{sd}$ has kernel of
size $sd$ and image of order $s-1$, yielding exactly
$$
              e=(r-1)sd < r(m-d).
$$
The gap is $(q-1)d$. For the particular quotient parameters
$q=128$, $s=133$, $r=3$ the construction works with $m=132d$.
It refutes the proposed endpoint extension on general split grids.
It gives no counterexample at the production fiber size $2^{22}$.

## Consequences for the MCA problem

Use $m=2^{22}$ and $q=128$. For $s=133$ the degree allowance
extends through $d=31775$. Two quite different kinds of witnesses
can be treated by the same theorem.

* For the [two-pole model](mca-all-pencils.md), take
  $Z=(X-a)f$ and prescribe the ordinary target $A_t(y)/D(y)$.
  These are constant templates. At $a$ the cleared equality
  automatically holds. Every actual agreement on the chosen
  nonpole fibers is a template agreement. If $Z$ is nonconstant
  on any fiber, at $132m+2452$ hits it must have at least the
  following numbers of actual hits outside **each** choice of
  the indicated number of nonpole fibers.

  | Fibers | Lower bound outside |
  |---:|---:|
  | 129 | $4m+2452$ |
  | 131 | $3m+2452$ |
  | 133 | $2m+2452$ |
  | 135 | $m+2452$ |
  | 136 | $\lceil 4m/135\rceil+2452$ |

  This gives another sufficient condition for the same restricted
  crossing. A witness violating any one of these dispersion bounds
  must be a quotient witness, regardless of individual repetitions.
  At the lower hit threshold for the construction the witnesses
  already have quotient form. For a monotone restricted problem,
  allow quotient witnesses and also those having more than the
  maximum number of template hits permitted by (1) on some chosen
  collection of fibers.

* For the [free intercept](mca-free-intercept.md), let $C$ be the
  cubic clearing factor used there. Multiply all the cleared
  templates by $X$, including those at both poles. They have
  degree at most three. The polynomial $Z=XCf$ has degree at
  most $128m+3$, so all high coefficients meet the hypothesis.
  At $132m+1$ agreements a polynomial supported in residues
  $0,\ldots,3$ is excluded by the
  [eligible-message result](mca-free-intercept.md#eligible-messages),
  taking the additional multiplier to be one. The repair at $c$
  can restore at most one hit. Thus for an unrestricted polynomial
  to attain this score, every union of 133 fibers must miss at least
  $3(m-3)-m=\mathbf{8,388,599}$ actual agreements. The single-fiber
  deletion estimate there gave 130,053.

The second assertion concerns one particular received pair. The
first is an obstruction for a class of pairs. Neither by itself
rules out many dispersed witnesses for an arbitrary pair.

## Verification

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaDiagonal.lean)
checks the graph degree, the degree saving in the Sylvester matrix,
divisibility under substitution, and the contradiction for a
reduced interpolant with the stated coefficient, leading-term and
nonzero resultant hypotheses. The interpolation, reduction to
these hypotheses, and applications are written proofs.
The [example verifier](../../../scripts/probes/probe_mca_diagonal.py)
expands the polynomial, computes all discrepancies and checks
their support and count on four small grids, including two with
133 fibers over the prime field of order 105337.

```sh
python3 scripts/probes/probe_mca_diagonal.py
```
