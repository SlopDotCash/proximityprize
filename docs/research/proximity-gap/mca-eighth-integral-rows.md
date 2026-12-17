# Integral coefficient identities at derivative index six

The [ordinary bounds for C,P and the weighted bounds for
Q,R](mca-eighth-ordinary.md) can all be proved over any field. No upper bound on
the value degree is needed.

## The two ordinary bounds

In the free chart Y=Tv−T²u+T³w−T⁴e, let g be the order in T of the substituted
polynomial. Write H for the second Hasse coefficient in Y of f(T,Y,v,0,0)
expanded at Y=Tv. For C=[uw]f on the linear branch with [vuw]f zero, the four
expansions in [the tail calculation](e1-contact-tail.md) give the additional
identity

    T[uw]fbar+[ue]fbar+[w²]fbar = T C(T,Tv)+T⁶H.

Hence at g≤6 the ordinary order of C is at least g−1. At g>6 use the existing
four-coefficient identity giving g−2. For P=[w²]f at last degree two, expand
instead at u=0. Then

    T[w²]fbar+[we]fbar = T P(T,Tv)−T⁷H,
    [e²]fbar = T⁸H.

The first identity gives g−1 for g≤7. Multiplying it by T and adding the second
gives g−2 at every g. The order of any coefficient evaluated at Y=Tv equals its
ordinary order in T,Y because v is free. The prior finite row calculations thus
serve as independent checks of both bounds.

## Eight universal weighted identities

Take a factor of derivative index at most six and last exponent at most one,
with arbitrary dependence on T,Y,v,u,w. Put Q=[vuw]f and R=[u³]f. For both G=Q
and G=R the order of G in T,Y with weights (2,1) is at least g.

To see this, suppose g>2a+s. Fix the homogeneous block of degree t=s+3 in
Y,v,u,w. Rescale its polynomial to

    F = T⁶ f(T,Y,v/T,u/T²,w/T³).

The coefficient of Tᵃ is a sum of

    cᵢⱼₗ Y^(t−i−j−ℓ) vⁱuʲwˡ,     6−a≤i+2j+3ℓ≤6,  0≤ℓ≤1.

Absent terms have coefficient zero. The two target coefficients c₁₁₁ and c₀₃₀
are [TᵃYˢ]Q and [TᵃYˢ]R. After setting Y=v−u+w−e the rescaled polynomial becomes
T⁶fbar(T,v/T,u/T²,w/T³,e/T⁴). A monomial vᴵuᴶwᴷeᴸ in its Tᵃ coefficient comes
from an original T exponent

    a + I + 2J + 3K + 4L − 6 = a+s−3 + J + 2K + 3L.

It therefore vanishes when J+2K+3L≤a+3. Setting v=1 preserves this conclusion
because the block is homogeneous of degree t. In the formal power series ring
put b=1−u+w−e, x=u/b, y=w/b, z=e/b. This is an invertible change, with
1/b=1+x−y+z. Both it and its inverse preserve the filtration of weights (1,2,3),
since they multiply each coordinate by a unit. Divide the coefficient polynomial
by bᵗ. Its transform is

    H(x,y,z) = ∑ cᵢⱼₗ xʲyˡ(1+x−y+z)ⁱ.

Thus every Hᵦ꜀ₑ=[xᵇyᶜzᵉ]H with b+2c+3e≤a+3 vanishes. The next eight linear forms
recover the target coefficients exactly. Use three digits bce to mean Hᵦ꜀ₑ, for
example 201 means [x²z]H. Each bracketed symbol is a coefficient, including
[000].

    a=0
    Q   [110]−3[010]+4[100]−12[000]
    R   [300]−2[200]+2[100]−2[000]

    a=1
    Q   [210]+[200]+3[010]+[400]+2[020]−4[100]+2[101]+30[000]−8[001]
    R   [300]−[200]−[400]−2[100]+[101]+10[000]−3[001]

    a=2
    Q   2[120]+4[100]+3[201]+3[210]−3[101]+[310]+2[400]
        +4[020]−[010]+15[001]−30[000]+5[011]
    R   [300]−2[201]−4[100]+3[101]−[310]−2[400]−[120]−[210]
        +[010]−5[001]−[011]+10[000]

    a≥3
    Q   2[201]+2[210]+[111]+2[120]
    R   [300]+[030]+[120]+[210]

For verification it suffices to insert the individual monomials xʲyˡ(1+x−y+z)ⁱ.
For the last two rows allow the entire range 0≤i+2j+3ℓ≤6. All coefficients used
there have weight at most six, so every a≥3 is covered. The [integer
replay](../../../scripts/probes/probe_mca_eighth_integral_rows.py) checks the
108 individual monomials and separately derives forms by exact elimination for
a=0 through 6.

    python3 -B scripts/probes/probe_mca_eighth_integral_rows.py
    python3 -BO scripts/probes/probe_mca_eighth_integral_rows.py

## Formal coverage

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaEighthIntegralRows.lean)
computes the signed multinomial entries, checks all eight forms by kernel
reduction, and extends the recovery equations to finite linear combinations over
any commutative ring. It also proves the order implication for the normalized
block and the two short ordinary identities. The longer identities are in
[EighthContactTail](../../../ArkLib/Research/ProximityGap/Frontier/EighthContactTail.lean).

For the order implication in Lean, the input is vanishing whenever a+s+weight <
g+3. This follows from the same rescaling and filtration argument above.
Homogeneous extraction, that change of variables, and the connection to actual
witnesses remain written. This result simplifies the local input to the [split
calculation](mca-eighth-split.md) without changing its numerical bound.
