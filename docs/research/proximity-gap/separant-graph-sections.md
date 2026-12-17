# Proper sections on the quadratic separant graph

A proper auxiliary on the sixteenth-rate index-eight, degree-thirteen
entry now costs **20495805005403262807025180844669291000** regular
labels, instead of **138382544009857212953436922149831966720**. This
is less than one sixth of the previous fee. The new statement applies
uniformly to the entire indicated support class, including nongeneric
coefficients. It is a written geometric theorem with exact, standalone
arithmetic checks. It does not by itself change the agreement threshold.

The limiting signed section in [the sixteenth-rate certificate](pp26-clips.md)
is charged there with an older three-cap bound. Its direct quadratic
terminal estimate already retains four caps. The present result retains
those caps in a **proper auxiliary intersection**, using a mixed volume
on a six-dimensional pyramid. The [combined proof](quadratic-contact-rebates.md) uses its three-grade specialization.

## The common chamber matters

For exponent vectors of `(Z,U0,U1,U2,U3)`, use the four grades

    (total degree, jet degree, index i+2j+3l, extra degree j+2l).

Let P(v) be the nonnegative real polytope with these four upper caps.
For `v=(H,V,W,U)` in the closed cone

    C = {H >= V >= W >= 2U >= 0},

the normalized volume, `120 vol P(v)`, is

    P(v) = 30HVWU² - 35HVU³ - 15HW²U² + 20HWU³ - 25HU⁴/8
           -15V²WU² + 35V²U³/2 + 5W³U² - 10W²U³
           +15WU⁴/2 - 47U⁵/16.

For fixed $U$, slice first in the last exponent $l$ from $0$ to $U/2$, then in $j$ from $0$ to $U-2l$. The remaining derivative exponent $i$ runs to $W-2j-3l$, which is nonnegative because $W\ge2U$. The zeroth jet exponent runs to $V-i-j-l$ and the scalar fills the remaining height. These nested limits give the displayed volume by integration. They also exhibit the fixed vertex formulas in the interior of the cone. Consequently `P(v)+P(v')=P(v+v')` for caps in C,
including boundaries by continuity. These are rational polytopes.
They define nef rational Cartier divisors on a common projective toric
refinement. Clearing denominators makes the usual intersection products
integral. Their mixed products are the polarizations of the displayed
volume. No polynomial formula for shifted integer cap populations is required.

In particular **all three auxiliary directions below must be in C**.
Outside this chamber the normal fan can change. An undifferenced leading volume alone does not justify taking a second or third lattice difference.

## General regular-section theorem

Work over `K=F_p(X)` with ordinary jets and `p>k+3`. Let f be the
strictly assigned irreducible equation of the existing third-order
MCA argument, of degree at most two in U3. Its evaluated separant
`S=f_3` is nonzero on the chosen witnesses. Fix upper caps

    g=(h,d,w,z),  u=(1,1,3,2),  e=(0,0,1,1),
    s=g-u,       L=s+e.

Require `g,s,L` in C, `u<=L` coordinatewise, all coordinates of L positive, and
`(k+1)L_H >= n-A+1`. The polynomial f need not attain these upper
caps. Let Q be a polynomial not divisible by f, vanishing on its
selected witnesses, with upper caps q in C. Then their number of
distinct scalar labels is at most

    ceil((k+1)^3 [D_g D_q P(L)/20 + D_g D_s D_q P(L)/60]).       (1)

The characteristic, strict assignment and `Delta(f)<p` hypotheses are
those of [third quotient](mca-third-quotient.md). Mark A agreement sites
but retain each full original nonjoint support. The theorem is for
arbitrary injective grids and does not impose a subgroup condition.

The same fee can remove one missed irreducible constituent of a
squarefree entry product of U3 degree at most two. Its caps are
bounded by the entry caps, its separant is nonzero on the retained
regular assignments, and Q is proper on the chosen constituent.
One uses that constituent's graph and derivatives throughout. No
claim is made that Q is proper on the entire product.

### Derivative graph

Put `C0=f_33`, `D0=partial_X+U1 partial_0+U2 partial_1+U3 partial_2`
and `R=D0 f`. Adjoin T with

    S T + C0 R = 0.

On S nonzero this is an isomorphic graph over f=0. Give T grade L.
Since f is at most quadratic in U3, `(C0)_3=0`. On the graph let
`delta=D0-(R/S)partial_3` and `B=S delta`. Direct differentiation gives

    B T = -(D0 C0)R - C0 D0 R - T R_3 - T(D0 S+T).

Each term has cap at most 2L. On each original coordinate, B raises
the four grades by at most L. The term `D0 S+T` fits L. Thus

    N0=U3,
    N_(i+1)=B N_i-i(D0 S+T)N_i,
    delta^(3+i) U0=N_i/S^i

has numerator caps at most `u+iL`. In the application `u<=L`, so
orders k through k+3 fit `(k+1)L` with T weight L. The inequality `u<=L` is automatic for the index-eight caps used here.
Padding smaller denominators with S stays within the same embedding.
All differentiation is ambient, before restriction to Q.

### The pyramid and its three divisors

For fixed L define

    B(v,r) = {(x,a): 0<=a<=r, x in P(v-aL)}.

When `v-rL` belongs to C and r>=0, this family has a common normal
fan. Its vertices are those of P(v) at height zero and of P(v-rL)
at height r. The vertex maps are linear. Minkowski addition therefore
adds `(v,r)`, and every such pair defines a nef rational divisor.
Its normalized six-volume is

    V(v,r)=6 integral_0^r P(v-aL) da.

Use the nef rational divisor E=B(L,1). A sufficiently divisible multiple gives a toric morphism. On the dense affine chart it retains all six coordinates among the monomial sections, so it embeds that chart. The argument needs no embedding on the boundary. Terminal sections have divisor bound `(k+1)E`. All
intersection degrees below are taken with E before denominator clearing. The three successive equations have
support bounds

    f: (g,0),    ST+C0R: (s+L,1),    Q: (q,0).

Each is in the common nef cone. For the graph equation its T coefficient
fits s, while C0R fits `s+L`. The component f=0 is integral.
The graph equation is nonzero on it because S is nonzero. After this
proper cut retain the graph closure on S nonzero, with its positive
intersection multiplicity. Discard the other components. Q cuts this
irreducible graph properly because Q is nonzero modulo f.

Nefness makes every remaining mixed degree on an effective component nonnegative. We can discard the vertical components where S vanishes before applying Q. This step requires neither injectivity modulo `(f,Q)` nor transversality of Q. The usual effective-cycle intersection inequality gives

    deg_E(graph intersect Q)
       <= D_(g,0) D_(s+L,1) D_(q,0) V(L,1)/120.

Differentiate the integral, or shift its integration variable in the
second direction. Homogeneity gives exactly

    D_g D_q P(L)/20 + D_g D_s D_q P(L)/60.

This proof allows **upper** caps for f because it is a nef divisor
bound. It does not substitute upper caps into the signed overlap term
of the earlier two-kernel proof. Rational-divisor denominator clearing
scales every side homogeneously and introduces no rounding loss beyond
the final ceiling. In particular there is no unsupported deletion of a
periodic Ehrhart term.

Use the existing ambient fixed-scalar rank-three and persistence proof
on the regular isomorphic graph. Three generic terminal cuts pay for
retained points of this threefold. On a common curve persistence gives
at least k common agreements. Its bad labels number at most n-A+1
on the original nonjoint support. The embedding supplies scalar powers
through `(k+1)L_H` to pay for a varying-scalar curve. Constant-scalar
curves cost at most one label. This proves (1). Singular assignments
remain in their old exceptional charge.

### Three caps and a boundary counterexample

Omitting the combined degree gives the same theorem in the cone
`H>=V>=W>=0`, with

    P5(H,V,W)=[360(2HV-V²)W³-330HW⁴+85W⁵]/216,
    u=(1,1,3), s=g-u, L=s+(0,0,1).

Its fee is `(k+1)^3 [D_g D_q P5(L)/20+D_g D_s D_q P5(L)/60]`,
rounded up. It applies at every derivative index provided the actual
last degree is at most two and the displayed chamber and persistence
conditions hold. In particular every factor of index at most eight
has last degree at most two. At the opening production caps the
three-cap fee is **22223421981012633109313431434885584000**. Thus
most of the saving already comes from using the separant graph for
the proper section. Retaining the extra cap gives the further saving.

A direct third-Hilbert-difference proof without saturating would be
invalid. Take `f=U3²-U2`, so `S=2U3`, `C0=2`, `R=-U3` and the
added equation is `2U3(T-1)=0`. Its main component has T=1, but
there is also a vertical component `U3=U2=0`. The proper auxiliary
Q=U3 contains that vertical component. Multiplication by Q on the
unsaturated graph ring kills T-1 and therefore fails to be injective. The nef-cycle
proof first retains the main component on S nonzero, then intersects
Q properly. It does not assume the invalid injectivity.

Nor can the linear-factor recurrence be reused for a quadratic. For
`f=U3²-U1`, at `U1=U2=U3=1`, the fourth derivative is 1/2 and the
fifth derivative is 1/4. Dropping T from the denominator derivative
incorrectly gives 1/2 for the fifth derivative. The graph recurrence
retains T and gives 1/4.

## Exact sixteenth-rate application

Take `n=2^30`, `k=2^26`, `A=213711673`, and

    g=(1350,13,8,4), s=(1349,12,5,2), L=(1349,12,6,3),
    q=(23000000000,941568,311208,140160).

These are precisely the large degree-thirteen signed section and the
entry bound in `pp26-clips.md`. All four vectors lie in C. The normalized
three-dimensional intersection coefficient is exactly

    67814927124984.

Multiplication by `(67108864+1)^3` gives the opening new price. It saves
`117886739004453950146411741305162675720` labels on this entry. All
strict assignment, field and simultaneous projection arguments remain
those of the original certificate for every prime at least BLS, every
injective grid and every positive finite width. This replaces the regular fee. Other signed entries, direct
survivors, preceding removals and singular charges must still be included
before changing an operational endpoint.

## Reproduction and status

    python3 -B scripts/probes/probe_separant_graph_sections.py
    python3 -O -B scripts/probes/probe_separant_graph_sections.py

The [verifier](../../../scripts/probes/probe_separant_graph_sections.py) is standalone, reads no files and uses only integers and
Fractions with explicit errors. It independently polarizes the six-volume
using square-free formal variables, checks six shifted lattice cubic
coefficients (including the wall and both parities), checks 2,457 explicit
monomial support transitions and the graph recurrence, and pins the
production fee and saving. The general nef-cycle and rank/persistence
proofs above are written mathematics.
