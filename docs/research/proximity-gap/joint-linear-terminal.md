# Retaining both last-jet and combined-degree caps in a terminal count

For a regular factor linear in U3 and of derivative index eight, keep
both `deg_U3` and `j+2ell` during the terminal embedding. The previous
terminal bound retained only the first. At k=2^26 and actual height/jet
degree (526,23), the new all-class regular fee is

    145313422057709322409026597347434767744,

versus 147328133715504688506395356766801942110, a saving of
2014711657795366097368759419367174366 (approximately 1.37%).
The [complete graded run](sixteenth-contact-windows.md) combines this
terminal bound with the other charges at rate one sixteenth. It imposes no assumption on the
received word beyond the existing strict assignment and regularity.

## Recurrence with two retained caps

Work over K=F_p(X), keeping Z as scalar and U0,...,U3 as ordinary jets.
Let f be a primitive regular strict factor, linear in U3, of actual
four grades g=(h,d,8,z), where z=max(j+2ell). Then 2<=z<=4, because
ell<=1 and 2(j+2ell)<=i+2j+3ell+ell<=9.
Write S=f_3, R=D0 f, and

    D0=partial_X+U1 partial_0+U2 partial_1+U3 partial_2,
    partial=D0-(R/S)partial_3.

The separant S is independent of U3. On S nonzero, put
N_i=S^i partial^(3+i)U0. The exact recurrence is

    N_0=U3,
    N_(i+1)=S D0 N_i-R partial_3 N_i-i(D0 S)N_i.          (1)

Every recurrence step increases (scalar-plus-jet degree, jet degree,
index, combined degree) by at most

    (h-1,d-1,6,z-1),

and increases the U3 exponent by at most one. Indeed D0 raises the
last two grades by at most one, S has their bounds (5,z-2), and
partial_3 subtracts (3,2). Also R has U3 degree at most two and D0 S
at most one. Thus N_i has last exponent at most i+1.

Choose b>=max(d-1,7), a>=max(h-1,b+1,ceil((n-A+1)/k)), and let

    ell=(a,b,6,z-1),     e=(1,1,3,2),     kappa=k+2.

The initial U3 fits 2ell. All four terminal equations at orders
k,k+1,k+2,k+3 fit kappa*ell and last-exponent cap kappa. Products of
r terminal sections therefore fit r*kappa*ell and last cap r*kappa.
This keeps the original affine coordinates, scalar powers and the
regular open; it is not a reduction of the coordinate ring modulo an
auxiliary differential ideal.

## The simultaneous filtered count

Let C(H,V,W,U) count the five original monomial coordinates with these
four caps and no separate last-exponent restriction. For integral L,
exactly

    C(H,V,W,U)-C(H-L-1,V-L-1,W-3L-3,U-2L-2)             (2)

monomials additionally satisfy ell<=L. This follows by removing the
monomials divisible by U3^(L+1). Negative caps mean zero.

Let P=120 times the continuous five-volume of C. In H>=V>=W>=2U>=0,

    P=30HVWU²-35HVU³-15HW²U²+20HWU³-(25/8)HU⁴
       -15V²WU²+(35/2)V²U³+5W³U²-10W²U³
       +(15/2)WU⁴-(47/16)U⁵.                           (3)

This is the independently derived volume in [retained cascade](retained-cascade.md)
and checked independently below. Injective
multiplication by f in the simultaneous cap space bounds the dimension
of restrictions to f=0 by its first Hilbert difference, using the
**actual** shifts (g,1). Applying (2) gives normalized leading quartic
coefficient

    [D_g P(ell)-D_(g-e) P(ell-e)]/5.                   (4)

If z=2, the second body has negative combined cap and its contribution
is zero. At z=3 that body has combined cap zero and its directional
volume derivative is zero. At z=4 both bodies are in the chamber of
(3). No upper factor cap is substituted into a signed overlap count.

For z=4 the body and factor shift both satisfy W=2U, so the two
source counts stay on that wall; the translated tail body is strictly
inside the chamber. For z=3 the tail counts have negative combined
cap and vanish. The combined-degree parity term has degree three, so
it cannot affect this quartic first-difference coefficient. This is
why the second-difference parity correction for two equations
must not be inserted, or silently discarded, in a different-dimensional
calculation. This argument uses only a first difference of the
simultaneously capped population.

Multiplying (4) by kappa^4 bounds the degree of the embedded fourfold.
The established fixed-scalar terminal rank and persistence argument
then bounds the number of assigned regular bad scalars by its ceiling.
Use one polynomial witness per distinct scalar, its original full
nonjoint support and A marked hits throughout. The scalar powers have
k*a>=n-A+1. The old lower-order and singular charges remain necessary.
The characteristic and strict-factor degree guards are those of the
existing MCA argument; at the production instance all primes >=BLS
satisfy them. The statement does not assume a common agreement set.

## Closed formulas and exact checks

Write Q_z for (4). For the three possible actual combined degrees:

    Q_2 = 9457/8-549a-75b²-(677/8)h+150ab+29(bh+ad-bd),
    Q_3 = 2835-1388a-186b²-250h+372ab+88(bh+ad-bd),
    Q_4 = 3628-1816a-240b²-348h+480ab+124(bh+ad-bd).

In fact $0<Q_2<Q_3<Q_4$ throughout the chamber. Write
$u=b-7$, $v=a-b-1$, $x=h-3$ and $y=d-3$. All four are nonnegative.
For instance,

    8(Q_4-Q_3) = 10728 + 4352u + 3488v + 1232x + 288y
                  + 432u² + 864uv + 288ux + 288vy.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/JointLinearTerminal.lean)
checks both differences and positivity of the first coefficient, the
three evaluations of the derivative polynomial, and the integer price.
The verifier also computes the maximum directly. The comparison above uses
(a,b,h,d)=(525,22,526,23). The existing fee may also be retained when
it is smaller. Both are complete upper bounds on the same regular set.

    python3 -B scripts/probes/probe_joint_linear_terminal.py
    python3 -O -B scripts/probes/probe_joint_linear_terminal.py

The standalone verifier checks 48 raw populations by explicit monomial
enumeration, 243 polynomial identities on a determining grid, 54
quartic lattice differences on all six residue classes, and 1536
support monomials. The lattice calculation independently sums layers
using only the elementary sums of 1,i,i². Each degree-four coefficient
is recovered from a finite difference on a residue class, backed by
the written volume and periodic-degree proof. It also checks the
literal production fee. All failures raise explicit exceptions.
There is no imported repository kernel, floating-point arithmetic,
assert statement, or claim of an end-to-end Lean proof.
