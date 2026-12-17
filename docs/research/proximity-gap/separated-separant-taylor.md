# Charge the actual separant grade

This result improves the regular counting step for a differential interpolant.
The [original affine estimate](affine-grade-taylor.md) charges the maximum
permitted grade twice. Keeping the actual grade of the derivative with
respect to the highest jet can reduce the second contribution. Application
to a prize threshold also requires interpolation and a singular count.

## The implicit regular theorem [Lean]

Let `Q(x,Y₀,…,Yᵣ)` be a differential polynomial over any field, interpreted
using Hasse derivatives. Give `x` weight zero and `Yᵢ` weight `wᵢ=u+bi`. Put

$$
 D=\deg_w Q\le J,\qquad
 S=\partial_{Y_r}Q,\qquad \deg_w S\le s\le\delta=J-(u+br),
$$

where subtraction is truncated in the natural numbers. Define

$$
 C=\max\{u,b+\delta+s\},\quad R=\frac{nkC}{A},\quad
 M=\prod_{i=0}^r(u+bi).
$$

For a finite family `T` of degree-below-`k` polynomial solutions of `Q`,
with nonzero polynomial specialization of `S`, each agreeing with one received
word at at least `A` sites of an injective `n`-site grid,

$$
 |T|\le D\,R^r/M.
$$

The guards are `u>0`, `r<k`, `0<k≤A≤n`, every initial weight nonzero in the
field, and every `j!` nonzero for `j<k`. There is no product guard `M≤R` and
no condition `u≤b+δ`. The factorial guard implies the previous binomial
nonvanishing condition. It is stronger in some small characteristics; the
new theorem must not be applied there using the old binomial guard alone.
For prime fields of characteristic above `k`, factorial nonvanishing is
immediate. Field size alone does not imply this in extension fields.

The separant cap is on the full differential polynomial `S`, not merely
on its specialization at a chosen center.

The declarations are `ProximityGap.AffineSeparantFlow.regular` and
`regular_closed` in `AffineSeparantCount.lean`. They retain the published
`WeightedPinnedTaylor.weight`, `jetWeight`, `rate`, and `multiplicity`.
The numerator uses the **actual** grade `D`, rather than the cap `J`.
The new `cost` and `price` take the additional separant budget `s`.

At `s=δ` the cost is exactly the former `max(u,b+2δ)`. When the separant
has smaller grade, only one copy of the full loss remains. The estimate
holds for the original implicit equation; it does not assume a graph
parametrization or a polynomial expression for the highest jet.

## Why the second loss can be replaced [Lean]

Let

$$
 B=\partial_x+\sum_{i<r}(i+1)Y_{i+1}\partial_{Y_i},\qquad A=BQ.
$$

The cleared polynomial vector field is

$$
 V=S\partial_x+\sum_{i<r}(i+1)S Y_{i+1}\partial_{Y_i}
       -A\partial_{Y_r}.
$$

It raises affine grade by at most `c=b+δ`. Indeed, `B` raises grade by at
most `b`, hence `deg_w A≤J+b≤wᵣ+c`; each other velocity has grade at most
its coordinate weight plus `b+s≤c`. A partial derivative below its
coordinate weight is zero, so these statements also cover the truncated
subtraction boundary.

For every polynomial solution `P`, differentiation of `Q(P)=0` gives
`V(P)=S(P) d/dx` on every polynomial in the Hasse jets. This is a polynomial
identity and requires neither dividing by `S(P)` nor assuming its value is
nonzero at any particular point.

Starting at `N₀=Y₀`, define

$$
 N_{j+1}=S V(N_j)-2jN_j V(S).
$$

Induction gives both

$$
 N_j(P)=S(P)^{2j}P^{(j)},\qquad
 \deg_w N_j\le u+j(c+s).
$$

These are `solution_numerator` in `AffineSeparantFlow.lean` and the general
`specialize_numerator`/`numerator_degree` in `SeparatedDenominatorTaylor.lean`.
The latter module applies to arbitrary finite polynomial vector fields.

For `j<L`, put the first `L` Taylor coefficients over the denominator
`S^(2(L−1))`, using numerator

$$
 H_{L,j}=N_j S^{2(L-1-j)}/j!.
$$

Because `s≤c`,

$$
 \deg_w H_{L,j}
 \le u+j(c+s)+2(L-1-j)s
 \le u+(L-1)(c+s)\le LC.
$$

The denominator itself has grade at most `2(L−1)s≤LC`. Specialize `x` to
an off-grid center where every retained solution is regular. Each pinned
affine evaluation condition therefore has a cut of degree at most `LC`
after the weighted power lift. The short-incidence price is the existing
`R=nkC/A`.

The finite-map incidence theorem bounds the lifted family by `D R^r`.
Each initial coordinate degree is at most `R` when `r<k`, so finite-fibre
cuts cover single-image subfamilies without `M≤R`. Dividing by the exact
number `M` of lifted points per jet gives the displayed count. Injective
base change to an algebraic closure proves the result for every field.
All these steps, including the pinned cuts and field transfer, are checked.

## A strict gain with a regular trajectory [Lean]

Take `r=3`, `u=b=1`, and

$$
 Q=Y_0^{12}+Y_3^2-x^{36}-1.
$$

Here `J=12`, `δ=8`, and the separant `2Y₃` has grade at most `4`.
Thus the new cost is `13`, whereas the former cost is `17`. The regular
price is multiplied by exactly

$$
 (13/17)^3=2197/4913.
$$

The equation has the nonconstant solution `P=x³`, with separant
specialization `2`. `AffineSeparantChecks.lean` checks these claims, the
price identity at every `n,A,k`, a direct `regular` client, and recovery of
the former cost at `s=δ`. This is a price improvement on a specific support,
not a certificate that this support interpolates an arbitrary production list.

## Explicit polynomial ODEs improve further [Lean]

For an explicit equation in **ordinary** derivatives,

$$
 P^{(r)}=H(x,P,P',\ldots,P^{(r-1)}),\qquad \deg_w H\le J,
$$

only the first `r` coordinates are needed. Their polynomial vector field
raises grade by `b+δ`, where `δ=J-(u+br)`. There are no separant denominators
and no initial hypersurface. `PolynomialODE.count` proves

$$
 |T|\le
 \frac{[nk\max(u,b+\delta)/A]^r}
      {\prod_{i=0}^{r-1}(u+bi)}.
$$

Its guards are `0<r≤k≤A≤n`, positive `u`, nonzero state weights, the same
factorial condition, the actual ODE, the degree bound, and agreements.
There is no separant or product guard. This does **not** assert existence
of an explicit interpolating ODE for an arbitrary list.

`PolynomialFlow.count` proves the underlying result for arbitrary coupled
polynomial systems. Each component velocity must have grade at most its
coordinate weight plus `c`; the observed component must distinguish the
trajectories being counted. Its bound is
`[nk max(w₀,c)/A]^d / ∏wᵢ`, with coordinate-degree guards and the factorial
condition. `PolynomialFlowTaylor.lean` derives the actual Taylor charts;
`PolynomialFlowCuts.lean` proves the pinned tests. No chart or incidence
inequality is assumed as a named residual.

The nonlinear equation `P''=P²−x²` has the distinct solutions `P=x` and
`P=−x` over the rationals. With two state weights equal to one, the new
count is `(nk/A)²`. The equivalent Hasse equation
`2Y₂−Y₀²+x²=0` has actual grade two, giving former price `8(nk/A)²`.
`PolynomialODEChecks.lean` checks the factor-eight comparison and the
operational client over arbitrary fields with the stated guards.
It also checks the characteristic-five obstruction: `0` and `x⁵` solve
`P'=0` and share their initial value, while both have degree below six.
The fifth factorial vanishes, so unguarded Taylor uniqueness is false.

## Eliminating a rational highest jet [written corollary]

There is a further graph improvement for

$$
 a(x,P,\ldots,P^{(r-1)})P^{(r)}=H(x,P,\ldots,P^{(r-1)}).
$$

Assume `r>0`, use ordinary derivatives, and bound the lower-state grades by
`deg_w a≤s`, `deg_w H≤J`, with `s≤δ=J-(u+br)`. Require each retained
solution to have nonzero polynomial specialization of `a`. With the same
grid, factorial, positive-weight and agreement conditions, and `r≤k`,

$$
 |T|\le\frac{[nk\max(u,b+\delta+s)/A]^r}
 {\prod_{i=0}^{r-1}(u+bi)}.
$$

The proof below gives a written graph-count argument. Formalizing that
assembly remains open. The checked implicit theorem
retains the initial hypersurface factor, and the checked explicit theorem
handles denominator one.

To prove the corollary, work directly on the `r` lower state variables.
Use the scaled field with independent-variable velocity `a`, state
velocities `aY₁,…,aYᵣ₋₁,H`, and denominator `a`. Its grade increment is at
most `c=b+δ`: the shift velocities use `b+s≤c`, and
`J≤(u+b(r−1))+c` pays for the last velocity. Every actual solution satisfies
that this field is `a(P)` times differentiation. The checked separated
numerator recurrence therefore supplies all observed Taylor coefficients
with common cut cost `max(u,c+s)`.

Choose a center off the grid and off the roots of the finitely many nonzero
polynomials `a(P)`, after passing to the algebraic closure. Equal lower
initial states then give identical coefficients below `k`, hence identical
messages. Lift these `r` coordinates by their positive weights, choosing the
shift to avoid ramification on the finite family. Pinned cuts and the
finite-map incidence theorem apply on the whole affine `r`-space, whose
geometric degree is one. Each coordinate degree fits `R` because `r≤k`.
They give at most `R^r` lifted points. Division by the exact product of the
`r` state weights and injective field transfer give the claimed inequality.
All exceptional fibers are handled by the existing finite-map theorem;
there is no hidden bound on their cardinality. The argument applies to the
actual scalar equation, rather than to assumed polynomial auxiliary states.

For example, `(1+P)P'=P³−x³+1+x` has solution `P=x`. At `u=1,b=0`, use
`J=3,s=1,δ=2`. The former implicit price is `12nk/A`; the checked separated
implicit price is `9nk/A`; the graph corollary gives `3nk/A`. These are
comparisons of valid upper bounds for this equation, not list endpoints.
The exact probe checks the scaled derivative identities and grades on this
nonconstant regular solution. This does not infer a general interpolant
linear in the highest jet.

## Why primitive cancellation alone cannot remove the two [written proof]

This obstruction concerns universal Taylor coefficients, not a lower bound
on the size of a polynomial-solution list.

Fix any integer `r≥1`, work over the rationals, and set `d=2r+2` and

$$
 Q=Y_r^2+Y_0^d+xY_0,\quad \xi=1,\quad
 B=(Y_0,Y_1,\ldots,Y_r)=(-1,0,\ldots,0).
$$

The initial equation `g=Yᵣ²+Y₀ᵈ+Y₀` vanishes at `B`, its derivative in
`Y₀` is `1−d≠0` there, and the separant is `S=2Yᵣ`.
Use the canonical `rationalTaylorNumerator` and its denominator
`S^(2h−1)` for coefficient index `r+h`. Write

$$
 B_h={r+h\choose r}\,N_{r+h}(B).
$$

Then, for every `h≥1`,

$$
 B_h=(-1)^{h-1}\operatorname{Catalan}_{h-1}\ne0.
$$

Here is a direct proof from the canonical coefficient recursion. At `h=1`,
the uncomputed residual coefficient is `−1`, from `xY₀`, so `B₁=1`.
For `h≥2`, the clearing exponent is `2h−2`. Every surviving term from
`Y₀ᵈ` uses indices zero or greater than `r`, since the intermediate initial
coordinates vanish at `B`. If there are `q≥1` positive-index occurrences,
their index sum is `h`, and their denominator weight is
`2h−(2r+1)q≤2h−3`. A positive power of `S` therefore kills that term at `B`.
The `xY₀` terms have the same strict deficit, except for the already handled
case `h=1`. In the square of the top Taylor jet, the surviving terms have
displacements `a,b≥1`, `a+b=h`, and denominator weight exactly `2h−2`.
Thus

$$
 B_h=-\sum_{a=1}^{h-1}B_aB_{h-a},
$$

which is precisely the signed Catalan recurrence, proving the formula.

Since `N_{r+h}(B)≠0`, this numerator is a unit in the local ring of `g=0`
at `B`, whereas `S` is not. The equation defines an integral hypersurface:
`−Y₀ᵈ−Y₀` is not a square in the rational function field, because it has
a simple zero at `Y₀=0`. The local ring is regular at `B`, and `Yᵣ` is a
regular parameter there (the derivative in `Y₀` is nonzero). Consequently
the coefficient has an actual pole of order `2h−1` along `S=0` near `B`.
It cannot be represented by a regular numerator and denominator
`S^(2h−2)`, even after imposing the initial equation or reducing its leading
part. In particular a uniform replacement by exponent `h` fails for `h>1`.
Different cut constructions or extra equations are not excluded by this
coefficient obstruction.

The weighted-degree saturation also holds at every order, not just in the
computed examples. Give `Yᵢ` weight `i+1`, so `J=d`, `δ=r+1`, and the
canonical numerator bound at index `r+h` is

$$
 D_h=(2h-1)(r+1)+(1+r+h)=h(2r+3).
$$

First remove the lower-grade term `xY₀`, leaving
`Q_hom=Yᵣ²+Y₀ᵈ`. Each residual coefficient at displacement `h` is weighted
homogeneous of grade `d+h`. Induction through the canonical clearing
recursion shows that its numerator at index `r+h` is either zero or
weighted homogeneous of grade `D_h`. It is not zero: over the complex
numbers choose `a≠0` with `a^(2r)=−1` and use the formal series
`P(t)=a/(1+t)`. Its r-th Hasse derivative is
`(−1)^r a/(1+t)^(r+1)`, so it solves `Q_hom=0`; its initial jets are
`a,−a,a,…`, its separant is nonzero, and every Taylor coefficient is
`(−1)^j a≠0`. The defining triangular coefficient recursion therefore
evaluates the numerator to this nonzero coefficient times the prescribed
separant power. This argument uses a formal series only to test a polynomial
identity; it does not count it as a Reed–Solomon message.

Restoring `xY₀` changes no separant and contributes residual terms of grade
at most `h+1`, strictly below `d+h`. The same induction shows that the
highest weighted part of the full numerator is exactly the homogeneous
numerator just constructed. Consequently its grade is exactly `D_h`.
Moreover, this is the **minimum grade of any representative modulo the
initial equation** `g=Yᵣ²+Y₀ᵈ+Y₀`. Otherwise subtracting a multiple of `g`
would remove its highest part, forcing that part to be divisible by
`Yᵣ²+Y₀ᵈ`. Evaluation at the formal-series initial jets would then be zero,
contradicting the preceding nonzero evaluation. Weighted leading parts
multiply in the polynomial domain, so no additional cancellation is hidden
in this argument.

Both all-order arguments in this section are written proofs, not Lean
formalizations. The exact probe independently verifies its canonical
recursion through indices seven, seven, and six at orders one, two, and
three. All fourteen numerators saturate the old affine grade bound, have
gcd one with the denominator, retain that grade after monic remainder by
the initial equation, and have the predicted nonzero value at `B`.
These finite computations do not substitute for the all-order proof.

## Reproduction and scope

All new Lean modules print their theorem axioms and use only `propext`,
`Classical.choice`, and `Quot.sound`. Run these checks from the repository root.

```
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.AffineSeparantChecks ArkLib.Research.ProximityGap.Frontier.PolynomialODEChecks ArkLib.Research.ProximityGap.Frontier.AffineGradeFiniteMap ArkLib.Research.ProximityGap.Frontier.SeparatedDenominatorTaylor
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineSeparantCount.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PolynomialODECount.lean
python3 -B scripts/probes/probe_polynomial_flow_taylor.py
```

The probe uses exact integer/rational arithmetic. Besides the fourteen
primitive and quotient checks, it checks 28 independently evaluated implicit
residual coefficients, four explicit-flow profiles with 28 grade bounds and
38 independent series coefficients, and three separated-separant profiles
with 42 grade bounds and 21 actual polynomial-solution identities. It checks
the Catalan recurrence through order forty and retains the characteristic-five
counterexample. Eight further exact controls check the rational-graph example.
The [sparse residual computation](../../../scripts/probes/probe_affine_grade_taylor.py)
supplies an independent implementation.

These are geometric regular-count improvements for both named-prime inputs
and the broader field range whenever their guards are met. No specific
sponsor cutoff, complete singular count, or prize closure follows without
interpolation and the remaining assembly. No external computation is used
as an axiom in any Lean theorem.
