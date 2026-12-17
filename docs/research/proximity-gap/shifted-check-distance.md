# Exact distance of the fixed site checks and defects of a lift

Consider a **realized** [punctured quartet](first-prime-punctured-four-list.md)
with four labeled error sets on $4h-1$ distinct sites over a field
$F$, $h\ge4$. Freeze the sets. At each site require the heads
designated correct to have equal values, leaving the common value
free. The unknown heads are polynomials of degree at most $2h-2$.
A site check comprises **all** those equalities at one site.

* With a common translation removed, dropping at most $h-2$ site
  checks leaves a one-dimensional solution space, except for one
  additional dimension if the all-correct site is dropped. The
  extra direction is a rational rescaling of the same quartet.
* The threshold is sharp. Dropping any $h-1$ private sites gives
  an independent solution. Section 2 gives the dimension after
  **any** set of deletions by taking the rank of at most six rows.
* At the first prime a failed lift modulo $p^2$ has a computable
  syndrome. One can locate and correct $r$ corrupted site checks
  with $t$ erasures whenever $2r+t\le268435454$, working modulo the
  one all-correct direction. This measures consistency with a
  *fixed* finite-field pattern. The [center erasure algorithm](shifted-pair-erasure.md)
  solves a different problem with unknown supports.
* For the complete sixteen-site census, all **13,023** realized
  patterns fail to lift. The smallest possible number of sites
  where a primitive lift fails the equalities is one in 48 cases,
  two in 12,662 cases and three in 313 cases.

The proof [P] uses the support-complement idea of
[Nguyen, §6.1 and Lemma 14](https://opencryptology.org/2026/2454.pdf)
and asks for the distance surviving dropped checks as in
[Gurkan, Novakovic and Rothblum, Definition 9 and Lemma 11](https://opencryptology.org/2026/2806.pdf).
Here the support condition gives an exact shortened dual, so
neither leakage averaging nor expansion assumptions are needed.
The finite census is [C]. Existence of a production quartet and
its possible lift remain open.

## 1. Two Reed–Solomon moment systems

At a site $x$ write $I_x$ for the set of correct indices and
$c_x=|I_x|$. Define
$$
     B_x=F^{I_x}/F\mathbf 1,\qquad
     \mathcal C=\{([Q_i(x)]_{i\in I_x})_x:\deg Q_i\le 2h-2\}
                   \subseteq\bigoplus_x B_x .
$$
Thus a word of $\mathcal C$ records all site checks, including
the zero-dimensional check at a triple error. Coordinate weight
counts entire nonzero blocks. The ambient dimension is
$\sum_x(c_x-1)=8h-7$.

Use the [affine locator representation](first-prime-punctured-four-list.md#an-equivalent-test-with-four-affine-functions)
with scaled locators $L_i=A+\ell_i B$, $\gcd(A,B)=1$.
Take $\ell_0=0$, $\deg A=h+1$ and write $\ell=u+Xv$ as a
four-vector. The constant vectors $\mathbf 1,u,v$ are linearly
independent. Otherwise the affine differences would all be
multiples of one function, contradicting the distinct double
sites. This locator argument uses the vanisher of the given
punctured grid, without needing a subgroup.

A dual word has coefficients $w_{ix}$, zero for $i\notin I_x$,
with $\sum_i w_{ix}=0$ at each site. With $S=\prod_x(X-x)$,
annihilating every polynomial in the $i$th head means precisely
$$
              w_{ix}=\frac{L_i(x)F_i(x)}{S'(x)},\qquad
                         \deg F_i\le h-2 .
$$
Indeed the usual interpolation of a leading coefficient gives
the dual polynomials of degree at most $2h-1$ before factoring
out the $h+1$ prescribed zeros. The dimensions agree by the
Vandermonde rank. The remaining sum condition says that
$\sum_i L_i F_i=0$ identically since the degree is below $\deg S$.
It is equivalent to
$$
          \mathbf 1\cdot F=0,\qquad (u+Xv)\cdot F=0.
$$
To see this, $A$ divides $(u+Xv)\cdot F$ by coprimality and
the latter has degree at most $h-1$.

Take a nonzero constant vector $a$ annihilated by all three rows
$\mathbf 1,u,v$. Choose constant $b_0,b_1$ whose evaluations
against the three rows are $(0,0,1)$ and $(0,-1,0)$ respectively.
Then all solutions are uniquely
$$
        F=aU+b(X)V,\qquad b(X)=b_0+Xb_1,\qquad
        \deg U\le h-2,\quad\deg V\le h-3 .
$$
In fact expand $F$ in the basis $a,b_0,b_1$ of the constant
sum-zero subspace. The $b_1$ coefficient must be $X$ times the
$b_0$ coefficient. This gives $2h-3$ dual dimensions and
$\dim\mathcal C=6h-4$.

Each block $q_x\in B_x$ maps well-definedly to the pair
$$
      (m_x,n_x)=\sum_{i\in I_x}
                  q_{ix}\frac{L_i(x)}{S'(x)}(a_i,b_i(x)).
$$
The image of $\mathcal C$ consists exactly of locally allowed
pairs satisfying
$$
    \sum_x x^j m_x=0\quad(0\le j<h-1),\qquad
    \sum_x x^j n_x=0\quad(0\le j<h-2).
$$
Indeed these are all dual equations, and any choice of local
preimages gives the same moments.

The two local column vectors on the correct indices are
independent for $c_x\ge3$. A combination vanishing there
corresponds to a vector in the span of $a,b(x)$ supported on
at most one index, hence zero by its coordinate sum. These basis
vectors are always independent by their values against $v$.
At a double site $c_x=2$ the rank is one with nonzero first
component. Indeed $a$ has at least three nonzero entries, since
any two distinct affine functions give independent columns
$(1,u_i,v_i)$. Thus the image is a nonvertical line. At a triple
site $c_x=1$ the image is zero.

Consequently only the all-correct site, when present, has an
invisible direction. Translate the given heads $P_i$ so $P_0=0$.
At an all-correct site $x_0$ the heads $P_i/(X-x_0)$ are still
polynomials, giving checks supported only there. They yield a
nonzero check there by simplicity of the pairwise roots in the
complete profile. This spans the one-dimensional kernel of the
local map.

## 2. Exact puncture formula and distance

Erase $j$ private sites, $b$ all-correct sites and $k$ doubles.
Ignore any triple since it carries no check. Put
$$
        A_0=(h-1-j-b)_+,\qquad B_0=(h-2-j-b)_+ .
$$
For each erased double choose any nonzero local image vector
$(m_x,n_x)$. Let $\rho$ be the row rank of the matrix with rows
$$
             ((m_x x^r)_{0\le r<A_0},\ (n_x x^r)_{0\le r<B_0})
$$
on those $k\le6$ sites. Then the dimension of the solution space
modulo common polynomial translation is
$$
       \boxed{4-2h+2j+3b+k+A_0+B_0-\rho}.
$$
Indeed the dependencies of the retained checks are precisely
dual words zero at the erased sites. The erased private and
all-correct sites force $U,V$ both to vanish there. Divide out
their common known vanisher. At a double the remaining condition
is one row of the matrix, since the vanisher is a unit there.
Thus the shortened dual has dimension $A_0+B_0-\rho$.
Subtract the retained rank from the $3(2h-1)$ unknowns.

If $j+b+k\le h-2$, then $\rho=k$ by the first Vandermonde
block and the answer is $1+b$. The one original direction is
the realized quartet, supplemented when $b=1$ by the rescaling
in section 1. If $j+b+k=h-1$ and $k>0$ the same conclusion holds.
At $j+b=h-1$ with $k=0$ the answer is $2+b$.

Equivalently, after projection to local pairs the minimum
block distance is **exactly $h-1$**. Indeed at weight at most
$h-2$ the two moment systems force zero by Vandermonde rank.
On any $h-1$ private sites the second moment system admits a
nonzero word with every entry nonzero, and the first coordinate
can be taken zero. In fact every minimum support avoids the
doubles since the first system still forces zero at weight $h-1$.

## 3. Locating the failure of a lift

Fix a realized residual quartet over $\mathbb F_p$ and any lifts
of the sites and heads modulo $p^2$. At each site subtract the
value of one correct head from all correct-head values and divide
by $p$, reducing modulo $p$. This defines a block $q_x\in B_x$
independent of the anchor. Varying the lifted coefficients adds
precisely a word of $\mathcal C$ to $q$. The minimum number of
failed sites is therefore the distance of this syndrome coset
from zero. It depends only on the sites' lifts and the realized
support pattern, since translating and rescaling the primitive
residual solution do not affect the minimum. All constraints
that are inequalities modulo $p$ remain inequalities modulo $p^2$.

The projected distance computes this minimum exactly. Every
choice of representatives for a projected correction gives
an element of $\mathcal C$ if it satisfies the moment equations.
In particular an invisible error at an all-correct site can be
removed independently. The minimum is always at most $h-1$ by
solving the two moment systems on any $h-1$ private sites.

There is a direct decoder up to $2r+t\le h-2$ for $r$ unknown
defect sites and $t$ known erasures. Compute the moments of the
given blocks and look for a sparse error vector with these
moments. First multiply the moment tests by the degree-$t$
vanisher of the erasures, shortening each sequence by $t$.
The surviving moments come from at most $r$ distinct sites.
For either sequence $(s_j)$ solve
$$
              \sum_{\ell=0}^r f_\ell s_{j+\ell}=0
              \quad(0\le j<r)
$$
for a monic degree-$r$ polynomial $f$. If a solution with at most
$r$ actual defects exists, their support polynomial extends to
such an $f$. Conversely Vandermonde rank on the actual sites
forces every such $f$ to vanish at each site with nonzero
amplitude in that sequence. Evaluate on the retained sites and
recover amplitudes by the same rank, accepting zero amplitudes
at extra roots. Undo the erasure factor, combine the two supports
and solve for the omitted entries from the original moments.
Check both moments, the weight and each local image constraint.
Passing gives a unique projected error pattern in the promised
radius. Representatives of the remaining word lift by solving
the original linear system. The same decoder can operate on
arbitrary check data without any lifting hypothesis.

This is a fixed-pattern distance and correction result. In
particular at $h=2^{28}$ it protects 268,435,454 known erasures
or 134,217,727 unknown defect sites in the projected checks. It
cannot compel an arbitrary finite-field quartet to lift.

## 4. Exact sixteen-site controls

Use the [complete support census](shifted-pair-specialization.md)
and the unique roots of unity lifting the same sites. The
[probe](../../../scripts/probes/shifted-check-distance.py)
computes the five moments and minimizes the number of failed
site checks over all primitive lifts.

| Prime | Double sites | One failure | Two failures | Three failures |
|---:|---:|---:|---:|---:|
| 17 | 3 | 34 | 1,334 | 0 |
| 17 | 5 | 6 | 3,302 | 61 |
| 17 | 6 | 8 | 8,024 | 248 |
| 97 | 5 | 0 | 2 | 0 |
| 337 | 5 | 0 | 0 | 4 |

For a candidate pair of sites $x,y$, the first three moments
$M_j$ must obey $M_2=(x+y)M_1-xyM_0$. The first two moments in
each coordinate fix both amplitudes. Check the local image lines
and also test all single sites. If neither works, three suffice
by section 3. The independent check builds the raw $25\times21$
matrix, takes its left kernel and tests the syndrome against the
columns from each proposed support. The two procedures agree on
all 13,023 cases.

Run `python3 -B scripts/probes/shifted-check-distance.py` to
verify the rank formula against raw elimination on every deletion
set for one example of each profile, 98,304 comparisons in total.
For the full lift census first generate `$out/supports.txt` using
the [sieve instructions](shifted-pair-specialization.md#reproduce),
then run

```sh
python3 -B scripts/probes/shifted-check-distance.py --cross-check "$out/supports.txt"
```
