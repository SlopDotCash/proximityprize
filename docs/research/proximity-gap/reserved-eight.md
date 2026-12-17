# Repairing the reserved weight-eight coefficient comparison

At **722,293,000 joint agreements**, a new fixed support verifies all
three actual grades of the weight-eight, actual-degree-22 stratum with
shortest positive length r=8 and retained root pattern pi=1^13. This is
one component of a list proof, not a complete endpoint by itself.

Use the regular residual-synthesis setting: `n=2^30`, `D=2^29-1`, an
injective prime-field grid with `p>=P_BLS`, and arbitrary positive finite
packed width. The geometric inputs are exactly those in
[the reserved direct comparison](fibre-low-weight.md#repairing-the-weight-eight-direct-comparison).
No nonjoint MCA conclusion follows.

## Fixed certificate

The degree-22 affine comparison gives excess cutoff C=517811252.
For the retained pattern, the actual grade `mu=max_H(2t+x)` is one of
50,51,52. Use

    (m,W,V,c,Hcap)=(263625,230935,357407,48481,792000)

with the `2t+x<=Hcap` cut. The multiplier loses `(22,8,1,mu)`.
The price denominator is M=10^8, and the multiplier-rank supporting
line is taken at m-17.

| mu | Content price | Pair price | Strict normalized margin |
|---:|---:|---:|---:|
|50|154686159|4070689|706447|
|51|154686324|4070693|538102|
|52|154686489|4070697|369948|

These margins are height-comparison units, not additional agreements.
All prices satisfy `content_price>=M` and
`0<=24*pair_price<=content_price`.

Let `(Z,T,U)` and `(Y,T',U')` be the source and multiplier monomial
counts and degree/weight sums. If R is the source rank and R' the
multiplier-rank function, set

    s=R'(m-17)-R'(m-18),
    o=R-R'(m-17)-17s.

The exact triangular formula makes R' convex in its order. Thus
`R-R'(m-g)<=o+s*g` for every contact g. The full inherited inventory
has 1,992 Newton states `(g,cs,h)`. With content price cp and pair
price pp, compute

    debit=max_states [M(o+s*g)-Y(cp*h+pp*cs[0])],
    L=m*A*(Z-Y)-D(T-T')+U-U'+(21D-8)Y,
    F=M*L-Y*pp*156D-n*debit-Y*(cp-M)*(C+D).

Each displayed margin is `floor(F/(M*Y))>0`. The final term reserves
all allowed excess and the discarded singleton degree. The preceding
affine comparison covers the complementary excess range, so no gap
between ranges is introduced.

The source satisfies `W<=237675` and `V<=430090`, the caps of the
already charged weight-eight Newton source. Replacing this direct
section therefore adds no population charge. Each actual factor has
one grade, so the three alternatives are not added together.

## Reproduction

    python3 -B -m scripts.probes.fourth_order_lists.reserved_eight --report /tmp/reserved-eight.json

This command exits zero and verifies the exact cutoff, all 1,992 states,
every price and cap guard, and both cone specializations. The new code
uses explicit errors; normal Python is required for inherited state
checks. The [complete replay](combined-722293.md) handles the remaining
low-weight cases and charges the actual number of sections.
