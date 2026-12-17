# A golden-ratio obstruction on the order-32 grid

On a multiplicative coset of order 32 over a field of size $q$ with
$1128\le\lfloor q/2^{128}\rfloor\le1412$, no eleven planar sites
with no four collinear can have exactly sixteen collinear triples
when a finite quotient of two linear forms maps them injectively
into the coset. The same holds in characteristic zero and in
characteristic above $4,151,944,167,424$. Combined with the existing
[seventeen-triple exclusion](affine-line-pencils.md), this gives at
most **fifteen** triples on eleven such sites.

Here the quotient is the restriction of the evaluation coordinate
to the received plane. A common scale can be removed. All arguments
allow field extensions. The finite computations are made by the
[standalone verifier](../../../scripts/probes/probe_plane_eleven.py).

## Eighteen incidence types

There are seven unused pairs. Every unused degree $10-2r_i$ is
even. The graph is a seven-cycle or a triangle and four-cycle,
edge-disjoint and sharing zero, one or two vertices. Two shared
vertices must be opposite on the four-cycle. For each normalized
leave, enumerate all triangle decompositions of its complement by
branching on one uncovered pair at a time. Take orbits under all
permutations preserving the leave.

| Leave | Decompositions | Permutations | Orbits |
|---|---:|---:|---:|
| Seven-cycle | 1,680 | 336 | 7 |
| Two disjoint cycles | 1,296 | 1,152 | 4 |
| One common vertex | 2,160 | 480 | 5 |
| Two common vertices | 2,160 | 8,640 | 2 |

Every orbit has a one-parameter projective chart. The program finds
four sites containing no listed triple and normalizes them to the
three coordinate vectors and $(1,1,1)$. Given two different listed
pairs already known through a new point, construct it as the cross
product of the two line vectors. These lines are distinct by the
four-collinear exclusion. Once per chart it is permitted to use
just one pair $P,Q$ and write the new site as $P+tQ$, since the
site differs from $Q$. The program verifies that this constructs
all eleven sites and uses the parameter only once.

All coordinates are integer polynomials in $t$. A common factor of
a vector can be cancelled since the vector must be nonzero in every
faithful realization. Impose zero determinants on the listed triples
and nonzero determinants on every other triple. The verifier computes
a necessary common factor for the zero equations. Each polynomial
remainder step multiplies the dividend by the leading coefficient
of the divisor before subtracting a shifted integer multiple. This
preserves the implication from a common root even if that leading
coefficient vanishes. When the content of a nonzero remainder or an
input is divided out, all its prime divisors are recorded separately.

From the resulting polynomial divide out any factor also dividing
a required nonzero determinant, repeating while possible. These
divisions are checked exactly in $\mathbb Z[t]$. The removed factors
cannot vanish at a faithful root. This leaves a unit on seventeen
orbits, and $t^2-t-1$ on just one. The recorded primes are
$2,3,5,7,11,13,23$. Checking all powers in the budget interval
congruent to one modulo 32 leaves only $11^{40}$ at budget 1330.
The single chart affected by this characteristic has two zero
equations with constant gcd modulo eleven. Thus it too is excluded.

## The surviving chart and its six-site projection

Use labels 0 through 10. The following are the needed vectors in the
quadratic chart, checked by polynomial proportionality modulo $t^2-t-1$.
All are nonzero and $t\ne0$.
$$
\begin{array}{c|ccccccccc}
i&0&1&3&5&7&8&10&9&4\\ \hline
P_i&(1,0,0)&(0,1,0)&(0,0,1)&(1,0,1)&(0,1,1)&(1,1,1)&
(t,t,1+t)&(1,t,1+t)&(1,2,1+t)
\end{array}
$$
Write $a,b,c,d,e,f$ for the root images of $0,1,3,5,7,8$ in this
order. Normalize $a=1$. If the denominator coefficients are $W_i$
at the three coordinate vectors in order, the numerator coefficients
are $aW_0,bW_1,cW_2$. The images of 5 and 7 force the denominator
up to scale:
$$
W=((c-d)(e-b),(c-e)(d-a),(d-a)(e-b)).
$$
Its evaluation at 8 cannot give a base point, even on reduction to
another field with the six images distinct. Indeed if the denominator
vanishes, the numerator minus $b$ times that denominator is
$(d-b)(W_0+W_2)\ne0$. The image of 8 requires
$$
(f-d)(a-c)(e-b)=(f-b)(e-c)(a-d).                     \tag{1}
$$

Put $z$ for a primitive thirty-second root. Both sides of (1) are
the same monomial times products of three factors $1-z^j$ with
$1\le j\le31$. The two exponent triples have equal sums modulo
32. The verifier enumerates all 467,856 unordered pairs of such
multisets, allowing repeated entries. There are 30,760 orbits under
odd multiplication. For each nonzero difference in
$\mathbb Z[z]/(z^{16}+1)$ it computes the absolute norm by replacing
$A(z^2)+zB(z^2)$ by $A^2-z^2B^2$ at the next level four times.
A characteristic killing this difference must divide its norm.
The odd part is checked to be a square on every input. Trial division
of its square root gives 138 possible odd prime divisors, largest
665,857. Testing eligible powers leaves just
$1601^{13}$ and $14431^{10}$, at budgets 1334 and 1151.

Away from these two cases, every six-site projection must therefore
satisfy (1) integrally. Sieve integral projections in the auxiliary
prime 2,013,265,921 with primitive root 1,835,875,777 of order 32.
Try all $31\cdot30\cdot29\cdot28$ choices for $b,c,d,e$; $f$
is forced. The no-base-point check above ensures that no integral
solution is lost. The 35,280 surviving ordered seeds have 2,484
orbits under odd multiplication of exponents. Each representative
is checked integrally against (1), and the full orbit union is
verified. Odd multiplication is used on the cyclotomic equations,
not assumed to act by field automorphisms in a given characteristic.

## The golden equation and the remaining sites

Let $g$ be the image of site 10. For $P_i+\lambda P_j$ with image
$x$, the projection gives
$\lambda=(x_i-x)W(P_i)/((x-x_j)W(P_j))$. Apply this around the
triangle $0,3,8$, using $P_5=P_0+P_3$, $P_{10}=P_3+tP_8$ and
$P_7=P_8-P_0$. The denominator ratios telescope, giving
$$
R=(a-d)(c-g)(f-e),\qquad Q=(d-c)(g-f)(e-a),\qquad
t=-R/Q.
$$
As $Q\ne0$, we need $G=R^2+RQ-Q^2=0$.

For each of the 2,484 representatives try all 26 choices of $g$.
The full norm of $G$ is checked to be a nonzero square on all 64,584
inputs. There are 2,714 distinct positive square roots, largest
4,151,944,167,424. Trial division and the field-size test leave
nine primes:
$$
401,1601,14431,14561,14591,160319,161569,161921,896449.
$$
The checker considers all 856 input and eligible prime pairs. For
each take the gcd of $G$ with $z^{16}+1$ over the prime field. For
a further site with vector $P$ its image $x$ requires
$$
(a-x)W_0P_0+(b-x)W_1P_1+(c-x)W_2P_2=0
$$
where the $P_j$ here denote the three coordinates of $P$. Clear
the denominator $Q$ and test for a common factor with that gcd.
This covers primitive roots in **every extension**. The verifier
even permits independent primitive roots at the successive tests.
All 856 retain the prescribed image of 10. Site 9 eliminates 830,
and site 4 eliminates the remaining 26. No intermediate lifting of
the received ordinates is needed.

## The two exceptional characteristics

At 1601 use the powers of 356. At 14431 the subgroup lies on the
norm-one circle in the quadratic extension since $14431\equiv-1$
modulo 32. Identify that circle with the projective line by the
Cayley parameter $s\mapsto(1+is)/(1-is)$, where $i^2=-1$.
The parameter multiplication law is $(s+t)/(1-st)$. Starting at
$s=2$ and multiplying repeatedly by parameter 408 gives 32 distinct
finite values and returns to 2, as checked directly. These represent
a translate of the whole subgroup. The postcomposition is fractional
linear, so existence of the quotient projection is unchanged. The
subgroup action still lets us send site 0 to the first value.

Both quadratic parameters already lie in the prime field at each
prime. Try every ordered five-value frame as before, and both choices
of $t$. The denominator is forced over the prime field even for an
ambient extension. Check distinct finite images successively.

| Characteristic | Six-site seeds | With parameter | Site 10 | Site 9 | Site 4 |
|---:|---:|---:|---:|---:|---:|
| 1601 | 38,448 | 76,896 | 1,128 | 40 | 0 |
| 14431 | 35,376 | 70,752 | 8 | 0 | 0 |

This completes the exclusion in all stated fields.

## Reproduction

    python3 -B scripts/probes/probe_plane_eleven.py
    python3 -BO scripts/probes/probe_plane_eleven.py

The algebraic reduction and completeness arguments above are written
proofs. The finite inventory, univariate computations and cyclotomic
sieves use standard-library integer arithmetic. This is a local plane
bound, with no separate claim about a decoding threshold.

[PlaneElevenProjection.lean](../../../ArkLib/Research/ProximityGap/Frontier/PlaneElevenProjection.lean)
verifies the base point obstruction, equation (1), the cancellation around
the triangle and the equation for $G$ over arbitrary fields. The hypotheses
are the cleared projection equations in this chart. The incidence enumeration
and the reductions by norm and gcd remain separate finite checks.
