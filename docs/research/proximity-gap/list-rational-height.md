# Two root distributions for a rational transformation

## An obstruction allowing failed agreements and poles

Retain the hypotheses of the [power height argument](list-power-height.md),
with $D=k-1$. This time let $G\in K(X)(Y)$ be **rational in the
message**, of reduced degree $j\ge1$ in $Y$. Suppose each
$g_i=G(X,f_i)$ is defined as an element of $K(X)$. Fix an
arbitrary second word on the same grid. Define two costs.

* $P$ is the mean over messages of the sum of the finite pole
  orders of $g_i$ plus $( -v_\infty(g_i)-D)_+$.
* $C$ is the mean number of actual original hits at which $g_i$
  has a pole or misses the second word.

**Theorem.** For $4j\le m$,
$$
 \boxed{\displaystyle
 D+2P+2C\ge t-\frac{n}{4j}-\frac{4j^2D+jn}{m}.} \tag{1}
$$
In particular, polynomial outputs of degree below $k$ preserving
every original hit cannot have $32\le j\le 2^{59}$.
For $33\le j\le2^{59}$ even defective outputs must satisfy
$P+C>k/1060$. These statements are uniform in the degrees of
the coefficients of the rational transformation.

A check on the scale is useful. For $j=32$ the first two terms
on the right of (1) give exactly $k$ and the last term costs
less than one. For $33\le j\le2^{59}$ the sum
$2/j+(4j^2+8j)/2^{126}$ is convex, and at both endpoints it is
strictly less than $1/16-2/1060$.

### A way to remember the proof

The pair contacts of the list have a fixed global sum. At each
place a rational transformation also gives a distribution of
degree $j$ on the tree of discs. Compare the two distributions
by squaring their difference on each branch. A resultant
makes the sum over places telescope. At a grid site one can
change the distribution below a single residue by asking for
one extra digit of the output. Whether that digit has already
been obtained at the residue itself is a binary decision.
In either case the first layer of the input and the subtree
of the output together cost at least the hit fraction less
$1/(4j)$, up to the explicit defects and diagonal terms.

## 1. The finite tree at one place

Write $G=A/B$ using coprime homogeneous binary forms of degree
$j$ in the input coordinates. Work over an algebraic closure
of the constant field and extend the local valuation to a
splitting field of the forms. The parameter of the original
local field has order one. At infinity use the local forms
$$
 A_\infty(Y,Z)=u^{D+jD}A(1/u,u^{-D}Y,Z),\qquad
 B_\infty(Y,Z)=u^{jD}B(1/u,u^{-D}Y,Z).
$$
As before the inputs are the local integral $F_i$.

Here is the tree convention, including the branch at infinity.
Use pairs of homogeneous coordinates with minimum valuation
zero. The common path length from the root for two points is
the valuation of the determinant of their normalized pairs.
For finite integral inputs this is just $v(F_i-F_l)$.
These lengths define a tree by the ultrametric inequality,
as is seen in either affine chart of the projective line.
Use the paths to the messages, the roots of the forms and
the extra forms used below. All integrals below are sums of
length times a constant on finitely many intervals. The rays
can be cut off after all separations and slope changes. An
individual message on its own after the last such change
will contribute zero to the energy.

For a nonzero form $A$ let $\alpha$ start at the minimum
valuation of its coefficients at the root $o$ and increase
with slope equal to the number of roots of $A$ still below
the current point, counting multiplicity. At a normalized
point its final value is the valuation of $A$ there. This
follows by factoring into linear forms. Minimum coefficient
valuations add under multiplication by reduction modulo the
maximal ideal. Equivalently, on a path centered at an integral
$c$ in an affine chart, at depth $x\ge0$ this is the minimum
of $v(a_i)+ix$ for the expansion in powers of $Y-c$. This last
formula follows by the same product rule, first for rational
depths by scaling the variable, then by continuity.

Use $\beta$ for $B$, and put $H=\min(\alpha,\beta)$.
The outgoing slopes $s$ of $H$ are nonnegative integers.
At a branch point their sum is at most the incoming slope,
using an initial supply of $j$ at $o$. Indeed for a strict
minimum the slopes come from one form, and at a tie the
outgoing slopes are the smaller ones and the incoming slope
the larger one. Since $A,B$ have no common root all final
slopes are zero. Deposit each loss of slope at its vertex.
This gives a mass $\nu$ of total size $j$, supported on the
ties, with descendant masses $s$ on the edges.

For any continuous piecewise linear $\psi$ on this tree,
$$
 \int \psi' s=\int\psi\,d\nu-j\psi(o) .
$$
This is just summation of increments over edges. The same
formula holds for the slope of a single form and its roots,
when the test function has stabilized on the final rays.
In particular, using $H=\alpha$ on $\nu$ and $H=\beta$
at roots of $A$, we get
$$
 \begin{aligned}
 \int s^2
 &=\int \alpha\,d\nu-jH(o)\\
 &=j\alpha(o)+\int\alpha' s-jH(o)\\
 &=j\alpha(o)+\sum_{A(a)=0}\beta(a)-2jH(o)\\
 &=v(\operatorname{Res}(A,B))-2jH(o). \tag{2}
 \end{aligned}
$$
The last identity is the factorization formula for the
homogeneous resultant, which includes roots at infinity.

## 2. Summing the energy

On an edge with $b$ messages below it use density
$$
 e(s)=j\,\frac{b(b-1)}{m^2}-2\frac{bs}{m}+\frac{s^2}{j}.
$$
Let $\mathcal E_v$ be its integral. Equation (2) gives
$$
 \mathcal E_v=j E_v(p^0)
 -\frac2m\sum_i \min(v(A(F_i,1)),v(B(F_i,1)))
 +\frac1j v(\operatorname{Res}(A,B)).
$$
Here $E_v(p^0)$ is the uniform off-diagonal contact of the
[polynomial proof](list-power-height.md#1-the-contact-tree).

The denominator has order sum $jD$ on each section, by the
coordinate change at infinity. Replacing its order by the
minimum subtracts precisely the pole cost in $P$. The
resultant has order sum $jD+j^2D$. Indeed scaling the output
numerator contributes $jD$, scaling both forms contributes
$2j^2D$, and changing the input by the diagonal matrix
with determinant $u^{-D}$ subtracts $j^2D$. These factors
also follow immediately by factoring into linear forms.
The unscaled rational functions have order sum zero. Thus
$$
 \sum_v\mathcal E_v=D+2P-jD/m . \tag{3}
$$

The off-diagonal convention can cause a small negative
contribution. Uniformly for every integer slope $s\ge0$,
$$
 e(s)\ge-\frac{4j^2}{m}\frac{b(b-1)}{m^2}. \tag{4}
$$
For $b<m/(2j)$ the density is already nonnegative, by
checking $s=0$ and $s\ge1$ separately. Otherwise $b\ge2$,
and deleting the diagonal from the square
$(jb/m-s)^2/j$ costs $jb/m^2$, covered by (4).

## 3. One grid point and one extra digit

At a site replace $A$ by $A-w'B$ where $w'$ is the desired
second symbol. This leaves $H$ unchanged by the minimum
coefficient formula. Use $\alpha$ for the translated form
from here on. Define
$$
 H_1=\min(\alpha,1+\beta),\qquad U=H_1-H.
$$
The slopes $l$ of $H_1$ are descendant masses of another
distribution $\nu_1$ of mass $j$. We have $0\le U\le1$,
$U=0$ on $\nu$ and $U=1$ on $\nu_1$ by their tie conditions.

Let $Q$ be the disc of depth one centered at the original
word symbol. Write $a$ for the fraction of messages there,
$\eta$ for the fraction of all messages there failing the
second test, and $y=ja$. The entire open stem from $o$ to
$Q$ has the same message fraction $a$, since differences
from the word symbol have integer orders. Write $S,L$ for
the incoming slopes of $H,H_1$ at $Q$. The number $u=U(Q)$
is either zero or one, since both minima at this **integral**
disc use integral coefficient valuations. The final value of
$U$ on a message in $Q$ is one precisely for a successful
second test.

Below $Q$, including any deposits at $Q$, summing increments gives
$$
 \int_{\text{below }Q}(e(s)-e(l))
 =2[a(1-u)-\eta]-\frac{L(1-u)-Su}{j}. \tag{5}
$$
Indeed $U'=l-s$. The message term integrates $2U'$ against
the message fraction. The remaining term integrates
$-U'(s+l)/j$ against the two descendant counts. Their final
values of $U$ are zero and one respectively. This proves (5)
also when one of the counts is zero.

On the stem itself the original energy is
$$
 \frac1j\int_0^1(y-s(x))^2\,dx-\frac{ja}{m}.
$$
We now bound this square plus the correction (5).

**If $u=0$**, the integral of $s$ on the stem is at least
the integral of $l$, since $U(o)\ge0$. The latter is at least
$L$. Hence the square integral is at least $(L-y)_+^2$.
Adding $2y-L$ gives at least $y-1/4$.

**If $u=1$**, write $s(x)=S+T(x)$ along the open stem and
let $\bar T$ be the integral of $T$. The function $s$ is
the minimum-form slope for two translated polynomials in the
chart centered at the original word. In other words $H$ is
the minimum of lines of integral slope and integral intercept.
For every downward jump of $s$ by $h$ at $0<x<1$, the
quantity $hx$ is therefore an integer, and $h(1-x)\ge1$.
The function $T$ is the sum of the corresponding
$h\,\mathbf1_{[0,x)}$. The intervals are nested and have
nonnegative pairwise covariance. Thus
$$
 \operatorname{Var}(T)\ge\sum h^2 x(1-x)\ge\sum hx=\bar T .
$$
The square integral is at least $(y-S-\bar T)^2+\bar T$.
Adding $S$ again gives at least $y-1/4$.

In both cases the stem plus the correction (5) costs at
least $a-1/(4j)-2\eta-ja/m$. For the remaining energy use
(4) with $l$ below $Q$ and $s$ everywhere else. There is
only one such stem at a given grid place. Summing over all
places, the losses in (4) total at most $4j^2D/m$. Also
$\sum a\ge t$, $\sum\eta=C$ and $\sum ja/m\le jn/m$.
Equation (3) proves (1).

## 4. How many directions can such maps supply?

At the eighth-rate parameters all compatible degree-below-$k$
outputs obtained by maps of degree at most $2^{59}$ together
span at most **32** dimensions over $K(X)$, including constants
across the list. Indeed take any 33 such outputs. Each map
has degree at most 31 or is constant. Choose a generic linear
combination with coefficients in an infinite constant field
extension. At each pole in the $Y$ projective line the
largest pole order survives, since only finitely many linear
conditions must be avoided. The new degree is at most
$33\cdot31$, hence at most 31 by the theorem. So the common
pole divisor has degree at most 31. Clearing its finite
poles leaves a space of polynomials of degree at most 31,
of dimension 32. Evaluation and extension of constants do
not increase the possible rank of the original outputs.

This applies to a list with all actual hits preserved. With
only marked hits, failures on other original hits may contribute
to $C$. In particular the result does not exclude a list with
only a single independent direction.

The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/ListPowerHeight.lean)
checks the diagonal and boundary inequalities. The contact tree,
resultant computation and summation are written proofs. The
[arithmetic checks](../../../scripts/probes/probe_list_power_height.py)
include direct examples of the two boundary cases.
