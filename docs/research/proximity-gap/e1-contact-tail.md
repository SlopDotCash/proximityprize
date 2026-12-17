# A sharp coefficient tail at every contact order

This result supplements [the completed eighth-rate bound](off-core-eighth.md).
It is not needed by that endpoint's two-source E1 cover.

Let f(T,Z,Y,v,u,w) be linear in w, of derivative index at most six,
where the weights of v,u,w are 1,2,3. Let

    C=[u w]f,    Q=[v u w]f,
    fbar=f(T,Z,Tv-T^2u+T^3w-T^4e,v,u,w).

If Q=0 and fbar has T-order g, then

    ord_(T,Y) C >= max(0,g-2).                           (1)

There is **no restriction on g** or on the Y degree. Coefficients may lie
in any field; the proof is integral. No assumption on [u^3]f is needed.
This recovers the correct tail beyond the old truncated ordinary bound.
At contacts four and five the existing sharper orders three and four
remain available.

## The four-coefficient identity

Write all the following coefficients as polynomials in v, retaining T,Z.
Then

    T^2 [u w]fbar + [w e]fbar
       + T [u e]fbar + 2T [w^2]fbar
       = T^2 C(T,Z,Tv),                                (2)

when Q=0. For clarity, [u w] means powers exactly one in u,w and zero
in e; v remains free. The other extractions have the analogous meaning.

Here is a proof valid in every characteristic. Expand f at Y=Tv and
u=w=0 using Hasse coefficients. Only four coefficient functions enter:
C0=[u w]f(Tv,v,u,w), B=[(Y-Tv)u]f, E=[(Y-Tv)w]f and
H=[(Y-Tv)^2]f. Linearity in w removes the direct w^2 term. The four
chart coefficients are respectively

    C0+T^3 B-T^2 E-2T^5 H,
    -T^4 E-2T^7 H,
    -T^4 B+2T^6 H,
    T^3 E+T^6 H.

Their indicated combination is T^2 C0. The index bound implies
C0=C(T,Z,Tv)+v Q(T,Z,Tv), proving (2). Hasse expansion uses no division.
Lean checks this cancellation in every commutative ring, and that the
combination lies in any ideal containing the four chart coefficients.

Every coefficient on the left is divisible by T^g. If
C=sum_s c_s(T,Z)Y^s, (2) implies T^g divides T^(s+2)c_s for every s.
Each nonzero coefficient T^a in c_s therefore has a+s+2>=g. This is
exactly (1). The argument handles identically zero C as well.

The standalone verifier also independently solves and reconstructs the
integral row identities for s=0,...,7, the entire degree-nine E1 range.
Each uses four rows. These finite checks control the extraction algebra;
the displayed identity proves the tail for arbitrary g and Y degree.

## The loss of two is sharp, already in degree nine

Set

    W=Y-Tv,
    G=vW+TYu,
    H=Y^3w+Yv(Y-2Tv)u-v^3W,
    f=GH+Z^211 Y^9.

Its actual jet degree is nine, index six, last degree one and combined
maximum max(j+2l) is three. Both Q and [u^3]f vanish identically. The
chart has contact exactly seven, while C=TY^4 has ordinary order five.
The verifier expands these identities over the integers. Thus replacing
g-2 by g-1 at every contact is false even in the relevant degree range.

This is an irreducible local example. Its separant is Y^3G. The linear
polynomial G in u is primitive: TY and v(Y-Tv) are coprime. The constant
term of f in w reduces to -T^2v^6 modulo Y and to Z^211Y^9 modulo G.
Neither Y nor G divides it, so Gauss's lemma proves irreducibility. This
local example supplies no strict global MCA witness family and is not a
counterexample to safety.

## A second way to close E1's last coefficient case

This application is a branch theorem. Assume the old E1 auxiliary fails
at A=321921000. Its exact contact schedule at A0=321974000 gives

    M_g >= 32800 at the anchor delta=9D,
    M_g >= 32800+897000 outside g in {4,5},
    partial_delta M_g >= 1/6000.

The full cascade verifier's control mode checks all **480** endpoint and
contact comparisons for these statements, using the old E1 caps and its
original anchor. Thus the number O of outside sites satisfies

    O <= n*20200/897000 =108447924224/4485.

Suppose Q=[u^3]f=0, so actual combined maximum three makes C nonzero.
Partition the assigned family into witnesses on and off C. On C, the
algebraic-descent population bound is at most 2553145114113. For every
off-C witness, the evaluation of C is nonzero of degree at most delta-2D.
At a marked site (1) gives g<=ord C+2. At contacts four and five the
sharper local identities give g<=ord C+1. Summing on that witness's own
marked sites therefore gives

    sigma <= delta-2D+A+O.

It replaces the old contact allowance A-D by A-2D+O. The normalized
signed determinant margin increases by

    17239/(400000+4*17239) * (D-O).

Its old possible deficit is at most 20200. The new margin is at least

    8465280817522669/2103267660 > 4000000.

The same source consequently has a proper auxiliary on the entire off-C
family. The original regularity and full nonjoint supports are retained.
Its proper-cut fee and the on-C fee must be **added**; their sum is
73939834941365421767878296027540736113, still below the full budget after
the prefix. The script checks that addition. This avoids the insufficient
ordinary-root test at A=321921000 without incorrectly assuming C vanishes
on every witness.

## Reproduction and proof boundary

    python3 -B scripts/probes/probe_e1_contact_tail.py
    python3 -BO scripts/probes/probe_e1_contact_tail.py
    python3 -BO scripts/probes/probe_retained_cascade.py --profile offcore --agreements 321921000 --only controls
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/EighthContactTail.lean

The standalone verifier passes 396 explicit checks. The control mode
replays the displayed marking, schedule and on/off fee. Seven Lean declarations check the
ring identity, ideal membership, order arithmetic, hit summation, contact
bootstrap and exact positive margin. The file also contains four declarations
for the quadratic full-contact argument and three for the final parameters. Their axioms are subsets of propext,
Classical.choice and Quot.sound. The coefficient interpretation and
operational geometry are written; no end-to-end MCA theorem is claimed.
