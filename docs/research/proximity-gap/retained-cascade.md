# Retained jet caps and factor-dependent interpolation at rate one eighth

For every prime at least the BLS12-381 scalar prime, every injective grid
of length $n=2^{30}$ and every positive width, **751,766,824 errors are MCA
safe at tolerance $2^{-128}$** for degree below $k=2^{27}$. The first
failure is at least **751,766,825**, adding **25,000** to the
[sparse-separant cascade](pp26-cascade.md). The argument is written with
an exact arithmetic certificate. The prize and the exact threshold remain open.

We use the notation and all preceding interpolation, rank, persistence
and survivor estimates of that cascade. In particular $D=k-1$,
$A=321975000$ is the number of agreements and the labels are counted
on their full original nonjoint supports. The label budget
$154095187621958656428822154526901524485$ is the floor of the smallest
allowed prime divided by $2^{128}$.

The new argument retains the last jet exponent when subtracting both
spaces of multiples in a proper intersection. It also retains a joint
exponent in the terminal recurrence, with a necessary parity check.
For each individual factor we can then vary the scalar height of the
auxiliary interpolant. This restores the degree-eight case where a
single choice for all heights is expensive.

## 1. The cap that was lost

For the dimension count work over any field K in the polynomial ring on
`Z,U0,U1,U2,U3`. For a cap triple v=(H,V,W), let C(v;r) be the span of
monomials with scalar-plus-jet degree at most H, jet degree at most V,
index i+2j+3l at most W, and U3 exponent at most r. Negative caps give
zero. Here i,j,l count the powers of U1,U2,U3, respectively.
Put e=(1,1,3), and let M(v) be the uncapped population. For r>=0,

    dim C(v;r) = M(v) - M(v-(r+1)e).                         (1)

Let f be irreducible, linear in U3, with actual triple g=(h,d,w), and
let Q not be divisible by f. Q has upper triple u and U3 exponent at most
lambda. Multiplication by either polynomial is injective. The kernel on
f=Q=0 includes the sum of f C(v-g;r-1) and Q C(v-u;r-lambda).
If f B=Q C, coprimality implies C=f T. Additivity of the **actual**
maxima of f bounds T by C(v-g-u;r-lambda-1). Consequently the dimension
of restrictions of C(v;r) is at most

    C(v;r)-C(v-g;r-1)-C(v-u;r-lambda)
        +C(v-g-u;r-lambda-1),                              (2)

where C in this formula means its dimension. No independence, smoothness,
or genericity of f and Q is used. Upper caps of Q suffice because the
actual caps of f bound the overlap.

For r>=lambda+1 set v=r ell, s=g-e and t=u-lambda e.
Substituting (1) in (2) gives the
ordinary two-difference expression minus

    M(r(ell-e)-e)-M(r(ell-e)-e-s)
      -M(r(ell-e)-e-t)+M(r(ell-e)-e-s-t).                    (3)

In particular the second shift in (3) is **u-lambda e**, not u. This
subtraction saves the auxiliary's U3 budget, since the corresponding
powers also disappear from the omitted multiplier tail. It does not
replace the pole order of a product by the maximum of its factors.

## 2. Leading coefficient and counting scope

In the chamber H>V>W>0 the normalized five-volume is

    216 P5(H,V,W)
      =360(2HV-V^2)W^3-330HW^4+85W^5.

The lattice population is a quasipolynomial of period dividing six in
this chamber. We need a bound on its periodic terms before differencing.
Fix $z=i+j+l$. Summing over U0 and Z gives
$(V-z+1)(2H+2-V-z)/2$ choices. The generating function marking $z$ by
$t$ and the index cap by $x$ is
$$
\frac{1}{(1-x)(1-tx)(1-tx^2)(1-tx^3)}.
$$
For the $z^u$ moment apply $(t\partial_t)^u$ at $t=1$, for $0\le u\le 2$.
At a nontrivial root of unity only one denominator factor can vanish.
Its pole order is at most $u+1$, so its coefficient at index $W$ is
$O(W^u)$. The multiplier in $H,V$ has degree at most $2-u$. Thus the
entire periodic part is $O(r^2)$ along any of the four shifted rays.
The pole at one contributes a polynomial whose top part is $P5/120$.
Taking two fixed differences now gives
leading coefficient D_g D_u P5(ell)/120 at r^3. Thus the normalized
three-dimensional degree bound from (2) is

    Jcap(ell;g,u,lambda)
      = [D_g D_u P5(ell)
           - D_(g-e) D_(u-lambda e) P5(ell-e)] / 20.        (4)

Assume ell and ell-e are in the strict chamber. The result also holds
when the second body has zero index and its contribution is zero.
For (4) as used below all shifts are nonnegative and the resulting
coefficient is positive. The verifier checks the three coefficients
in the actual g direction before replacing g by an upper triple.

For the geometric application use $K=\mathbb F_p(X)$.
For f=S U3+F, on S nonzero put

    D0 = partial_X+U1 partial_0+U2 partial_1+U3 partial_2,
    J = D0 f,
    N0=U3,
    N_(i+1)=S D0 N_i-J partial_3 N_i-i(D0 S)N_i.

Then the jet of order 3+i equals N_i/S^i. Since S is independent of
U3 and J has U3 degree at most two, deg_U3 N_i <= i+1. Each recurrence
step adds at most ell=(hbar-1,dbar-1,w-2) to the other three caps.
Thus all four terminal equations of orders k through k+3 belong to
C((k+2)ell;k+2). Products of m such sections belong to
C(m(k+2)ell;m(k+2)). Applying (2) to their restrictions bounds the
Hilbert function of the embedded threefold. Its degree is at most

    ceil((k+2)^3 Jcap(ell;g,u,lambda)).                     (5)

The embedding includes all coordinates and scalar powers through
(k+2)ell_1. Apply the existing ambient fixed-scalar rank-three theorem
and persistence argument of `mca-capped-rank.md`, section 3. Generic
proper cuts reduce through the selected points to curves. Curves on
which all terminals vanish cost at most n-A+1 labels if the scalar
varies, and at most one otherwise. The scalar powers pay the former
when (k+2)ell_1 >= n-A+1. This application retains the **original
nonjoint supports**. The rank assertion is made before restricting to
Q, and Q is not assumed smooth. Algebraic geometry and this operational
application remain written, not kernel-checked here.

At the E3 profile with w=6, ell-e has index one. Equation (4) lowers
the uncapped two-difference price from 136041226810569922465568051666272520000
to 132026450516196948724851273053988397500. For w=5 its index is zero, so this particular
subtraction does not improve that case. This prevents extrapolating the
saving to every retained factor.

## 3. The combined cap survives the terminal recurrence

The combined grading `v=j+2l` is already used for **interpolation** in
[mca-interval-minor.md](mca-interval-minor.md). Its introduction is not a
contribution of this note. The new observation is its tighter growth in the
**terminal recurrence**, and the resulting direct/proper quotient prices.

Suppose f is linear in U3 and has derivative index six. Its actual combined
maximum z belongs to {2,3} because a third-jet term gives z>=2, and
`2(j+2l) <= 6+l <= 7`. Its separant S has index at most three and no U3,
so its combined degree is at most z-2. In particular, when z=2,
S is independent of both U2 and U3. D0 raises combined degree by at
most one. Thus J=D0f has combined degree at most z+1 and D0S has
combined degree at most z-1. In J partial_3 N_i, differentiation saves
two combined units. All three recurrence terms therefore add at most
z-1. Starting from N0=U3 gives

    deg_combined N_i <= 2+i(z-1).                          (8)

The z=2 class has only one unit of growth per step. This is much
stronger than imposing a common two-unit recurrence budget on both
classes. For example, f=U1^3 U3-U2^2 attains one unit in its first
step and f=U1^3 U3-U2^3 attains two. Both are primitive irreducible
linear equations of exact index six, so dropping another unit cannot
be justified uniformly.

This implies deg_U3 N_i<=i+1, but retains additional information.
For the terminal sections it is enough to use the dilation

    kappa = k+2,    ell=(a,b,4,z-1),                         (9)

with a>=h-1, b>=d-1, b>=6, a>b, and ka>=n-A+1. The four coordinates
of ell bound total degree, jet degree, derivative index, and combined
exponent. The highest terminal numerator is N_k. For z=2 the extra step in
kappa absorbs its initial combined degree two. For z=3 it is conservative. Products of r terminal sections lie in r*kappa*ell.

Write C4(H,V,W,U) for the monomial population under those four caps,
without a separate last-exponent cap. The combined cap implies l<=U/2.
In H>V>W and W>=2U its normalized five-volume is

    P(H,V,W,U) =
      30 H V W U^2 - 35 H V U^3 - 15 H W^2 U^2
      +20 H W U^3 - (25/8) H U^4
      -15 V^2 W U^2 + (35/2) V^2 U^3
      +5 W^3 U^2 -10 W^2 U^3 +(15/2) W U^4 -(47/16) U^5.  (10)

For example, integrate first in the scalar, U0 and U1 coordinates,
then over `0<=l<=U/2, 0<=j<=U-2l`. The remaining U1 width is
`W-2j-3l`, which is nonnegative in this chamber. The verifier derives
(10) independently by exact discrete Faulhaber summation in section 4.

For actual four-degree g=(h,d,6,z), multiplication by f gives

    restrictions on f=0 <= C4(v)-C4(v-g).

The leading degree bound for the embedded fourfold is therefore

    direct(g) <= ceil(kappa^4 D_g P(ell)/5).                (11)

The directional coefficients are positive at both ell=(a,b,4,z-1)
for b>=6 and a>b. We use the actual combined class z in both the body
and the factor direction, checking the other coefficient signs before
enlarging the height/degree maxima. For z=3 the expression simplifies to

    kappa^4 [(40b-74)h+40(a-b)d+180ab-90b^2-444a+579].      (12)

Use b=max(d-1,6) and a=max(h-1,b+1,ceil((n-A+1)/k)). At h=233,d=10,
(12) is 136933532545030344339106470364145190000. The preceding
last-exponent-only price was 142358951500302571496283918563950375318.
The improvement is approximately 3.81%, despite the conservative extra
recurrence step. In class z=2, (11) gives the substantially smaller
64666004745524646092613023026614675000 at the same height and degree. Lean checks these two numerical evaluations and recurrence inequalities.

## 4. Proper cuts require a parity guard

For a proper auxiliary with upper four-degree u, the same coprime
intersection argument as in (2) gives the double difference of C4.
The Hessian of (10) alone can underestimate the price. The combined cap has weights one and two, and its
Ehrhart count has a parity term of total degree three.

Here is a reproducible derivation and a sufficient guard. Put
`q=W-2j-3l`, `t=j+l`, `A0=V+1-t`, `B0=2H+2-V-t`. The exact number
of choices of U1,U0 and the scalar at fixed j,l is

    ((q+1)A0 B0 -(A0+B0)q(q+1)/2 +q(q+1)(2q+1)/6)/2.     (13)

Sum in j from 0 to U-2l and in l from 0 to floor(U/2). Faulhaber's
identities through degree five give two exact polynomials E_even and
E_odd in H,V,W,U. Their common homogeneous degree-five part is P/120 and
they have the same degree-four part. E_even-E_odd has total degree
exactly three. `symbolic_ehrhart_controls` derives these polynomial
identities with rational sparse-polynomial arithmetic, verifies each
Faulhaber identity algebraically, and checks the resulting counts by
independent enumeration.

At the terminal dilation the combined cap is even because kappa=k+2 is even
at the sponsor size, for both z=2 and z=3. If the auxiliary
upper combined cap is even, the parity defects in each pair of the
double difference cancel to order at most r^2. Thus, **when u_U is even**,

    proper(g,u) <= ceil(kappa^3 D_g D_u P(ell)/20).         (14)

An odd interpolation cap can always be enlarged by one **for pricing
only**. The same interpolation space and signed rank comparisons remain
in use. The verifier rounds the price cap up to the next even integer.
It checks all directional coefficients before replacing actual factor
maxima by the advertised upper maxima. The numerical ledger uses the actual z in both ell and the factor
direction. At the current E3 auxiliary, its class-two price is
66253060842964031492519051196879450000, while its class-three price is
137034875734661834474122400173156095000.

The z=2 body has W>2U. The equality W=2U in the z=3 body is harmless. Fixed shifts can cross to W<2U
only by a constant amount. Write `j=U-2l-t`. The affected region has
`l+2t` bounded independently of the dilation. There are only constantly
many affected (i,j,l) offsets, with O(r^2) scalar/U0 choices. This changes
neither the quartic coefficient in (11) nor the cubic coefficient in
(14). Thus the one-sided chamber formula suffices here.

**Counterexample to dropping the parity guard.** Take

    ell=(10,7,4,2), g=(6,5,6,3), u=(13,9,9,5).

The third finite differences, with dilation step six, of the actual
four-term lattice count are 2322000. The uncorrected Hessian predicts
2301480. Both numbers are checked independently. Rounding the last
coordinate of u from five to six makes (14) agree exactly. Another
check has an even factor shift and odd auxiliary shift. It also agrees,
but the production rule uses the simpler even-auxiliary sufficient guard.

The geometric bridge for (11) and (14) is the existing monomial embedding,
proper-cut, fixed-scalar rank, and persistence argument of
[mca-capped-rank.md, §3](mca-capped-rank.md). The new section supports
contain all coordinates and enough scalar powers. On the regular chart
the original four terminal equations are in those supports. The rank
statement is applied in the ambient chart before the auxiliary cut.
The original nonjoint support is retained through every step. No
smoothness of the auxiliary is required. This geometry, as opposed to
the algebraic budgets and polynomial arithmetic, remains on paper.

## 5. Factor-dependent scalar heights

For a linear index-six proper cut take the smaller of (5) and the
parity-safe (14), with their respective hypotheses. For a direct count
use (11) in class three when advantageous and retain the cascade's
sparse elimination in class two. Other direct charges come from the
same cascade. The uniform and signed comparisons below use the
[interval determinant](mca-interval-minor.md).

For the index-six, last-degree-one, combined-degree-three, degree-eight
row use H(h)=27000 h. The fixed parameters are
(m,W,L,V,U,i,b)=(400000,382420,92511,966656,181529,10890,4), and the
weighted interval is [8D,9D], with the adaptive-excess bend D+3A.
All heights not already direct, through 560, are covered. The ordinary
E6 row now covers degrees through seven. Degree nine at delta >=9D is
already covered by E1. No degree-nine interval is lost.

Here is why endpoint checking still proves every actual integer height.
Above the chamber H-h >= max(V,m+bi+W), the outer population, its jet
moment and every outer local rank are affine functions of H. The inner
ones are affine functions of H-h. Substitution H=27000h therefore makes
the unnormalized signed inequality affine in h. Its dependence on delta
is affine on each side of the adaptive-excess bend as before. Check the
two height endpoints, both weighted endpoints, the bend, and every
nonzero local cutoff, including its zero tail. Different factors may
use different section spaces because the proper-section argument is applied
separately to each fixed irreducible factor. Its actual height is fixed
throughout that argument, including all assigned witnesses.

For pricing, enlarge H(h) to H(560)=15120000 and use the retained
last-exponent or combined-cap proper price. The latter gives the fee
187337576287074108331456702356530000, affordable with the ordinary
unreserved prefix. This uses an upper auxiliary cap and actual factor
directions, exactly as in the coprime Hilbert argument above.

The new Primary height is 3500, Peel height 330000, Tall-linear height
40000000 and Tall-five height 100000000. Their changed scalar heights
are used consistently in every source, quotient loss, reservation and
geometric fee. All other uniform parameters are listed in the verifier.

The complete replay passes 16 uniform cuts, **10864 signed comparisons**
and 183828 shapes (98452 direct, 85376 signed/uniform). Its unreserved
prefix is 11200221407338064785584219334332516079. The maximum complete
bill is 154080443274017216218772353249116625279, at (469,4,6,1,3), with
14744347941440210049801277784899206 spare labels.

## 6. Reproduction and scope

The [standard-library verifier](../../../scripts/probes/probe_retained_cascade.py)
recomputes the lattice populations and ranks, all signed and uniform
comparisons, singleton coverage, the two-factor estimate and the empty
case. The second command checks the polynomial identities and small
controls independently.

```sh
python3 -B scripts/probes/probe_retained_cascade.py --profile retained
python3 -B scripts/probes/probe_retained_cascade.py --only controls
```

Lean checks [the exponent arithmetic and sample prices](../../../ArkLib/Research/ProximityGap/Frontier/McaRetainedDenominator.lean)
and [affine substitution and the final budget arithmetic](../../../ArkLib/Research/ProximityGap/Frontier/RetainedCascade.lean).
The geometric degree bounds, operational assembly and complete finite
replay remain outside Lean.

The [Koala7014 geometric interfaces](https://github.com/jonashertner/koala7014-proximity-gaps/blob/70747ad77e0e6b601ca5292b28ceb729c1e0eaab/paper/main.tex)
motivated checking where one parameter can be used twice. Here the
saving comes from the exponent cap on the two spaces of multiples.
There is no Frobenius hypothesis and no sharing of pole orders across
products. See the [product counterexample](mca-shared-clip.md).
