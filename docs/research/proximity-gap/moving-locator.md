# Moving cofactors and common remainders

A moving cubic cofactor joins two different constant-term classes at both
16 and 32 quotient sites in each of the four fields tested. Their two
corrected products are distinct. **The best class size stays at two** in
the search below. On the production grids, a separate packing argument
rules out the uniform target for two families of paired supports, for
every cofactor degree. General supports remain open.

This addresses [#4784](https://github.com/SlopDotCash/proximityprize/issues/4784).
The [Lean file](../../../ArkLib/Research/ProximityGap/Frontier/MovingLocator.lean)
checks the fibre lift, the common-root obstruction and two identities
used to compare pairs of poles. The counting arguments below are written.
The [probe](../../../scripts/probes/sponsor_ceilings/moving_locator.py) checks
the integers and finite-field examples. Run it with

```sh
python3 -B scripts/probes/sponsor_ceilings/moving_locator.py
```

## The model and the lift

Write $n=Nh$, $k=mh$, $Y=X^h$. Reserve quotient root $1$.
Let $L_T=\prod_{x\in T}(Y-x)$ on $m+d$ distinct nonreserved sites.
For each such support take a monic $A_T$ of degree $\ell$. Fix a monic
denominator $D$ of degree $d+\ell$, nonzero on every selected root,
and a monic $R$ of degree $m+d+\ell$ satisfying
$D\mid R-C_T$, where $C_T=A_T L_T$. The leading terms cancel, so
$Q_T=(R-C_T)/D$ has degree below $m$. For $H$ a product of $h-1$ distinct
linear factors on the reserved fibre, the messages $H(X)Q_T(X^h)$
have degree below $k$. The centre takes $H R/D$ where defined and zero
elsewhere. The selected fibres and the common zeros give at least
$(m+d+1)h-1$ agreements. Equal corrected products give one message.
For fixed $T$ the cofactor is unique since $L_T$ is a unit modulo $D$
and $d>0$.

`MovingLocator.realize` takes a supplied rectangular grid of distinct
evaluation points with the stated powers. It assumes $D$ is nonzero on
all ordinary sites and $A_T$ is nonzero there, so it recovers the support
from the agreement pattern off the reserved fibre. It extends the
[fibre step of the cubic construction](new-quotient.md). Dividing the
evaluation points by a coset representative transports a scalar example
to a coset. One may place the messages and centre in the first coordinate
and pad with zeros at any positive width. The Lean theorem concerns the
rectangular scalar step only.

## Packing with any cofactor degree

`MovingLocator.shared_roots` gives a useful pruning rule. If two corrected
products share $m$ roots away from $D$, then their quotients of degree
below $m$ agree at those roots, hence coincide. Thus two distinct products
require at least $d+1$ replacements of selected sites. Choose one support
per product before counting. The following arguments require a single
reserve, denominator and residue across the family.

* At $N=256,m=128,d=3$, any class of $2^{128}$ distinct products must
  contain a pair differing by **4 to 30** replacements. Otherwise
  disjoint radius-15 balls on the 131-subsets of 255 sites would give at most
  $\lfloor\binom{255}{131}/\sum_{i=0}^{15}\binom{131}i\binom{124}i\rfloor
    =16942457285714245858377749909871842236$ supports.
* Every 131-set containing at least 64 complete antipodal pairs contains a
  64-subset of the 127 available pair indices. Sharing this subset would
  give 128 shared roots. Thus the entire contribution of these supports
  is at most $\binom{127}{64}=11975573020964041433067793888190275875$,
  below even the BLS budget. This covers up to three unmatched sites.
* At $N=512,m=64,d=4$, a fully paired 68-set selects 34 of the 255
  available pairs. Distinct products cannot share 32 pairs. Therefore
  radius-one balls for the replacement distance on pair indices are
  disjoint. The cap is
  $\lfloor\binom{255}{34}/(1+34\cdot221)\rfloor
  =299226237128797735851085641583368222915<2^{128}$.
  The reserve matters. Using 256 indices instead would put this bound
  above $2^{128}$. The cap still exceeds the BLS budget.

The two proposed error counts are 520,093,697 and 929,038,337. The
uniform target is $2^{128}$ messages. For an individual prime $p$ the
first over-budget count is $\lfloor p/2^{128}\rfloor+1$, respectively
1,073,741,825, 2,147,483,649 and 154,095,187,621,958,656,428,822,154,526,901,524,486
for P1, P2 and the BLS scalar prime. Neither paired bound excludes a
named-prime witness.

## Two antipodal pole pairs force a dichotomy

At half rate, take 65 complete pairs and one singleton $x$, a linear
cofactor $Y-b$, and four distinct poles $a,-a,c,-c$ in a splitting
field of odd characteristic. Set $s=x+b$, $p=xb$ so the corrected product
has the form $(Y^2-sY+p)P(Y^2)$. Compare it with
$(Y^2-tY+q)Q(Y^2)$. Both $P,Q$ are nonzero at both pole squares.
Eliminating their values at $a,-a$ gives
$s(a^2+q)=t(a^2+p)$ by `pair_equation`. Repeating at $c,-c$ forces
$s=t$ and either $s=0$ or $p=q$ by `two_pairs`.

If $s\ne0$, the quadratic is fixed. With off-grid cofactors its only grid
root is $x$, so the cofactor cannot move. Even with grid roots there are
at most two choices of singleton. If $s=0$, each correction adds the
missing opposite root, giving 66 complete pairs. This second case allows
different descriptions of the same product.

In the first case code a product by the 65 pairs left after dividing
out the common quadratic. In the second use the 66 corrected pairs.
For two different such sets differing by $r$ replacements, removing
the common pairs leaves a difference of two monic even polynomials
of degree $2r$, hence of degree at most $2r-2$. In the first case the
fixed quadratic can cancel at most one pole, because $x$ is ordinary.
In the second case no added opposite can be a pole, by symmetry.
At least three distinct poles remain, forcing $r\ge3$ in either case.
Even allowing all 128 pair indices, the two alternatives give a cap of
$\max_{j=65,66}\lfloor\binom{128}j/(1+j(128-j))\rfloor
=5757487029309635304359516292399171$. This argument needs the specified
pole symmetry. The preceding packing bounds do not.

## Finite incidence checks

For a fixed pole $a\ne0$ and $Y\mid D$ at $\ell=1$, put $u_T=1/L_T(0)$
and $\beta=-R(0)$. The forced cofactor is $Y-\beta u_T$. A pair requires
$\beta(u_TL_T(a)-u_SL_S(a))=a(L_T(a)-L_S(a))$. If the coefficient
vanishes, the right side must vanish and then imposes no constraint.
At 65537 take $\zeta=64$, $\beta=3$, exponent sets $(1,2,3,4)$ and
$(5,6,7,9)$, and poles $0,4483,10432,51467$. The probe checks the
formula, all three Vandermonde parity equations, and the lift at every
site. The two linear cofactors are different and have no grid roots.

Over the complex numbers a nonzero grid pole gives
$\overline{L_T(a)}=a^{-|T|}u_TL_T(a)$. Two distinct $u_T$ preclude
$R(a)=0$. The ratio $\overline{R(a)}/R(a)$ is
$a^{-|T|}(u_T/a-\bar\beta)/(a-\beta u_T)$. Equality for two distinct
$u_T$ forces $1-\beta\bar\beta=0$ by cross multiplication. This uses
complex conjugation and is absent from the finite-field search.

For the exchange control the probe enumerates every unordered disjoint
pair of quartets on all 16 roots. Monic normalizations of degree-three
differences give the same histogram at 65537, P1, P2 and BLS.

| Exchange count | 1 | 2 | 3 | 4 | 5 | 6 | 22 | 44 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Cubics | 440912 | 2432 | 832 | 96 | 96 | 96 | 8 | 8 |

For $Y(Y^2-\zeta)$ and $Y(Y^2-1)$ the exchange counts are 44 and 22.
The largest quartet classes have sizes two and seven before excluding
poles, **two and two** afterward. Neither exchange count alone identifies
a large class. The probe also lifts the equal-product example and the
negative-doubling cubic control.

For the degree comparison reserve exponent zero and enumerate every
five-subset of the other $N-1$ roots. Take $m=2,d=3$ and
$D_\ell=Y^\ell(Y^3-1)$. When $\ell>0$ fix $R\bmod Y^\ell=B$ constant.
This is **one slice** of the possible residues. Compute
$A_T=Y^\ell+(B/L_T\bmod Y^\ell)$ by truncated division, then group by
$A_TL_T\bmod Y^3-1$. The two factors of $D_\ell$ are coprime.

Choose $B$ by equating the constant coordinates of these cubic remainders
at $\ell=3$ for the exponent sets $(8,1,6,9,14)$ and $(8,2,7,10,15)$
scaled by $N/16$. These coordinates are affine in $B$. The other two
coordinates match as well in all eight runs. At 65537, $B=4079$ and an
explicit monic lift $R$ has ascending coefficients
$(4079,0,0,8704,12782,8156,64991,64993,1)$. The distinct cubic cofactors
are coprime and off the grid. The two locator constant terms differ.
The probe checks the centre above with $h=2,H=X-1$ at all $2N$ points.

Each entry below is a separate maximum. The last column requires
distinct off-grid cofactors with common gcd one and counts products.

| $\ell$ | Presentations | Products | Off-grid products | Genuinely moving |
|---:|---:|---:|---:|---:|
| 0 | 2 | 2 | 2 | 0 |
| 1 | 2 | 2 | 2 | 0 |
| 2 | 1 | 1 | 1 | 0 |
| 3 | 6 | 2 | 2 | 2 |

These results apply at $N=16,32$ in all four fields except that
$N=32,p=65537,\ell=2$ has six presentations but still just one product.
At $\ell=3$ six descriptions of a single product occur in every run.
The moving example gains a second locator class within its residue.
Its population matches the best uncorrected class in this comparison.

The [BLS proportional-multiplier census](pp26-stability.md) fixes
$D=Y(Y-1)$, a constant inverse-pair path target on 129 roots, and a
multiplier $(s+Y)V$ outside the locator difference. Its extra off-grid
zero belongs to the whole presentation. Here the target has size 131,
the denominator has degree $3+\ell$, the path vector is free, and $A_T$
multiplies only the individual locator. The common multiplier $H$ has
degree $h-1$. A common divisor of all cofactors could reduce the apparent
motion, which is why the moving witness includes the gcd check. The
three-presentation bound and its off-grid refinement cannot be transferred
by identifying those two multipliers.
