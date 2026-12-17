# Rank-two fibres exclude low-growth locator pencils

**Written theorem.** Put
\[
 n=2^{30},\quad D=2^{29}-1,\quad
 B=154095187621958656428822154526901524485.
\]
Over **every field**, on every injective grid of size \(n\), let a finite
family of \(M>B\) distinct scalar polynomials of degree at most \(D\)
agree with one word at at least \(A\) sites each. Choose **any** exactly
\(A\) marked agreements per member, and let \(r,s\) be the affine
dimensions of the messages and their monic complementary locators.
If
\[
 548055722\le A\le n,\qquad r+s=133,
\]
then, writing \(V=\langle L_i\rangle\) and \(m=s+1\), every nonconstant
rational function \(a/b\), in coprime polynomial form, satisfies
\[
                         \dim(aV+bV)\ge m+3.                 \tag{1}
\]
The parameter need not generate the ratio field of \(V\), and its height
is not assumed smaller than the marked overlap. The conclusion holds over
any extension field too. The finite-interleaving version follows by the
packing argument specified below.

This is a structural obstruction, **not a prize solution**: no upper bound
on the dimensions of arbitrary lists, or a full threshold, follows.

**Prior result and new precise coverage.** The arbitrary-pencil obstruction
in [locator-fibres.md](locator-fibres.md#a-different-obstruction-for-every-rational-pencil)
is a written result at the named predecessor \(A=549453955\), on the twelve
splits left by [pp26-sandwich.md](pp26-sandwich.md), in characteristic zero
or greater than \(n\). This note supplies usable Lean proofs of its central
local steps, extends the characteristic range to **every field**, and extends
the agreement window down to 548,055,722. All twenty splits
\(57\le r\le76\) pass with cost 48; the predecessor needs only 43.
Unlike the older small-height argument in [secant-rank.md](secant-rank.md),
the pencil parameter need not satisfy \(h<A-D\). The common-zero lemma is
also stronger than the original formulation: it does not require a
nowhere-zero element in the restricted space.

The local rank, common-zero, chain, counting and numerical statements below
are **kernel-checked** in
[PrizeFiberRank.lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeFiberRank.lean).
The assembly into (1), especially the global homogeneous-form separation,
is **written mathematics**, not an end-to-end Lean theorem.

## A general quantitative statement

Let \(0\le D<A\le n\), \(M\ge2\), and use the same scalar-list and
marked-locator construction over an arbitrary field. Set
\[
 e=n-A,\quad g=A-D,\quad m=\dim V,\quad
 \ell=\lfloor(m-1)/2\rfloor,\quad C=\lfloor A/g\rfloor.
\]
Assume \(m\ge3\), \(C\le r\), and
\[
               e<\ell A,\qquad e<2\ell g.                 \tag{2}
\]
If a nonconstant coprime pencil satisfies \(\dim(aV+bV)\le m+2\), then
\[
             M(r+1-C)\le {r+m+1\choose r}.                \tag{3}
\]
This statement has no rate, characteristic, smooth-grid or field-size
assumption. Its hypotheses, particularly the dimension restriction and
(2), are essential; it is not a uniform capacity bound.

### 1. A long chain from two extra dimensions

In the rational function field put \(t=a/b\). Multiplication by \(b\)
is injective and gives
\(\dim(V+tV)=\dim(aV+bV)\le m+2\).
Define
\[
 K_0=V,\qquad K_{j+1}=V\cap tK_j.
\]
Each \(K_j\subset V\), and the dimension formula gives
\[
 \dim K_{j+1}
 =m+\dim K_j-\dim(V+tK_j)
 \ge\dim K_j-2.
\]
Consequently \(\dim K_\ell\ge m-2\ell\ge1\). A nonzero endpoint
has a chain \(u,tu,\ldots,t^\ell u\in V\), with \(u\ne0\).
Write \(w=t^\ell u\). Then
\(a^\ell u=b^\ell w\). Coprimality implies
\(b^\ell\mid u\) and \(a^\ell\mid w\), so
\[
 \ell h\le e,\qquad h=\max(\deg a,\deg b).
\]
Together with (2), this gives both \(h<A\) and \(h<2g\).

Lean proves the chain loss for **every** injective linear map on an arbitrary
ambient vector space, with growth allowance \(c\) in place of two:
`chain_codimension_bound` and `nonzero_chain_of_small_growth`.
`chain_endpoint_height` proves the actual polynomial divisibility/degree
consequence. The identification inside the rational function field is
written here; the polynomial theorem does not postulate a height bound.

### 2. Restriction to a fibre has rank at most two

Let \(W=aV+bV\) and take any finite fibre \(F\) with \(a=\alpha b\).
The injective image \((a-\alpha b)V\) has dimension \(m\) and lies
in the kernel of evaluation of \(W\) on \(F\). Thus that evaluation
has rank at most two. Since \(b\) is nonzero at every point of \(F\),
coordinatewise multiplication by \(b\) identifies the restriction of
\(V\) with the restriction of \(bV\subset W\). Hence
\[
                         \dim(V|_F)\le2.                  \tag{4}
\]
At infinity exchange \(a,b\). These statements apply to arbitrary subsets
of the fibre and do not require separability: the number of distinct grid
points in a fibre is at most \(h\), even in small characteristic.

`fibre_rank_of_pencil_growth` proves (4) for an arbitrary allowance \(d\),
with explicit polynomial evaluation hypotheses and conclusion rank at most
\(d\). `fibre_rank_at_infinity` checks the other chart. Their proof uses
an injective polynomial multiplication map into \(W\), not an assumed
fibre-rank certificate.

### 3. Pairwise prescribed zeros have one common zero

Let \(E\subset k^F\) have dimension at most two, let \(v_j\in E\),
and let nonempty sets \(S_j\subset F\) satisfy
\(v_j|_{S_j}=0\). Suppose \(S_j\cap S_k\ne\varnothing\) for all
\(j,k\). Then there is
\[
       x\in\bigcup_j S_j\quad\text{with}\quad v_j(x)=0
                         \text{ for every }j.             \tag{5}
\]
Indeed, if all functions vanish identically choose a point of any \(S_j\).
If the nonzero functions span a line, take a zero in the prescribed set
of a nonzero member. Otherwise choose two independent members and a point
in their prescribed intersection. Both vanish there, so their span, which
contains the whole family, vanishes there.

In particular, (5) applies if every \(|S_j|\ge g\) and \(|F|<2g\).
The chosen point belongs to a prescribed overlap, not merely to an
unspecified common zero set. This is what ensures a nontrivial coordinate
cut in the next step. Zero restrictions are fully allowed, and a
nowhere-zero anchor is unnecessary.

`common_zero_of_rank_two` proves (5) for any nonempty index type, even an
infinite one. `common_zero_of_large_overlaps` supplies the finite-cardinality
criterion. `polynomial_fibre_common_zero` combines the **actual polynomial**
rank bound from Step 2 with this conclusion.

Both numerical restrictions are sharp for this local assertion. On four
sites the functions \((0,0,1,1)\), \((1,1,0,0)\) lie in a plane containing
\(1\), have two zeros each, and no common zero. On three sites the three
coordinate vectors have two zeros each but rank three and no common zero.

### 4. Count and remove the exceptional fibres

Write \(T_i\) for the \(A\) marked sites of label \(i\) and
\(u_j=y-f_j\). Distinctness and the polynomial root bound give
\[
 |T_i\cap\operatorname{supp}u_j|\ge g \quad (j\ne i).
\]
At label \(i\) enlarge the locator line to
\(P_i=\langle aL_i,bL_i\rangle\). Since \(h<A\), evaluation on the
grid preserves its dimension two. Evaluation also preserves the dimension
of \(W\), as \(\deg W\le e+h<n\).

Call a competitor bad for \(i\) when its overlap
\(O_j=T_i\cap\operatorname{supp}u_j\) is contained in one projective
fibre of \(t\). This is exactly the failure of the coordinate evaluations
on \(O_j\) to span \(P_i^*\). Distinct bad fibres contain disjoint subsets
of \(T_i\) of size at least \(g\), so their number \(c_i\) satisfies
\[
                         c_i\le C.                         \tag{6}
\]
`bad_fibre_count` is the general finite-map counting theorem behind (6).

For one bad fibre use \(F=T_i\cap t^{-1}(\alpha)\). Its size is at
most \(h<2g\), each \(L_j\) in the corresponding group vanishes on
\(O_j\subset F\), and (4) applies to the restrictions. By (5), one
site \(x\in O_j\) for some member of the group annihilates **every**
\(L_j\) in that group. Its coordinate linear form therefore annihilates
all their planes \(P_j\), and is nonzero on \(P_i\).

Process the distinct bad fibres once each. A competitor belonging to any
other bad fibre is zero at every earlier selected site: its overlap with
\(T_i\) is contained in its own, disjoint fibre. Thus a member certifying
the next cut remains in the current error-row space, and is nonzero at the
selected site. Each cut drops that space by exactly one dimension and
preserves the chosen nonzero \(u_i\). In particular the cuts are independent;
there is no assumption that arbitrary chosen factors are independent.

Let \(Q_i\) be the product of these \(c_i\) coordinate forms. It kills
all bad planes, including those whose error lines survive a cut. Any good
competitor removed by a cut also has its plane killed by that factor.
Only the remaining good competitors need to be considered afterward.

### 5. Separation after the cuts

After translating by one message, the error-row space has dimension \(r+1\):
if the received word lay in
the degree-\(D\) message span it would itself be a codeword, and more
than \(D\) agreements would force all messages to equal it.
After the bad cuts its dimension is \(r+1-c_i\).

Apply the coordinate-cut separation proof of
[shared-locator-rank.md](shared-locator-rank.md#restriction-to-whole-subspaces)
to the remaining good competitors, keeping the target line \(ku_i\).
Every surviving crossing spans \(P_i^*\). It therefore prescribes any
homogeneous form of degree \(r-c_i\) on \(P_i\) while vanishing on
all remaining competitor planes. Multiplication by \(Q_i\) gives every
form in
\[
                 Q_i|_{P_i}\operatorname{Sym}^{r-c_i}(P_i^*)
\]
as the \(i\)-th restriction of a degree-\(r\) form on \(W\), with
zero restriction at every other label. This subspace has dimension
\(r-c_i+1\): multiplication by a nonzero product is injective in the
formal binary polynomial ring. This uses formal forms, so does not presume
that distinct polynomial functions remain distinct on a small finite field.

The image of the simultaneous restriction map consequently contains a direct
sum of spaces of total dimension at least \(M(r+1-C)\). Its domain has
dimension at most \({r+m+1\choose r}\). This proves (3).

## Exact specialization and budget

At sum 133 the elementary shared-label inequality
\(M\le {133\choose r}\) leaves precisely the possible interval
\(57\le r\le76\); it does not assert that all those splits occur.
Thus \(m=134-r\ge58\) and \(\ell\ge28\).
For every \(548055722\le A\le n\),
\[
 C\le48<r,\qquad e<A,\qquad e<2\ell(A-D).
\]
The first threshold is exactly
\(D+\lfloor D/48\rfloor+1\). The inequalities extend over the entire
interval because
\(48A-49D\) and \((2\ell+1)A-2\ell D-n\) are increasing linear
expressions, positive at its lower endpoint. Lean proves the inequalities
with arbitrary \(A,m\) in this range, not just a sampled endpoint check.

For every one of the twenty splits,
\[
                 {135\choose r}<B(r+1-48).                 \tag{7}
\]
The smallest margin is
\[
 39474610852044900320401973777141830465\quad\text{at }r=66.
\]
Equations (3) and (7) contradict \(M>B\), proving (1).
The uniform allowance 49 fails at \(r=66\); this is a limitation of this
certificate, not a construction of a list. At the predecessor,
\(g=12583044\), \(e=524287869\), and \(C=43\).

`outside_split_comparisons` and `all_split_comparisons` are kernel-evaluated
finite certificates; `outside_split_inequality` and `split_inequality`
extract their quantified inequalities. `no_overflow_of_separation` checks
the final implication from an explicitly supplied dimensional inequality.
That last theorem is not advertised as constructing the separation map.

For a positive finite interleaving width, pack coordinates using independent
powers of a transcendental. The marked hits and distinct messages survive;
locator dimension is unchanged and message affine dimension can only drop.
For original sum 133, first use the original binomial bound to get
\(57\le r\le76\). The packed scalar error-row dimension is at most the
original \(r+1\); the coordinate-cut proof works in degree \(r\) by
allowing that many cuts and extending the remaining form once competitors
are gone. Thus (3) with the original \(r,m\) still follows. This argument
also applies to pencils defined after any extension of the ground field.
It does not require preservation of the packed message dimension.

## Audit boundary and remaining gap

The independent-direction descent suggested by a generic
\(R(3,3)=8\), \(R(3,4)\ge10\) can use (1) once it constructs a
nonconstant rational pencil of growth at most two. The generic direction's
descent through all shortening variables, construction of its polynomial
multiplier space, and connection to the product-rank recurrence are **not**
Lean theorems in this file. No claim of \(R(3,3)=9\), sum at least 134,
or a new unrestricted error threshold is made here.

The distinction in the [arbitrary-pencil proof](locator-fibres.md) matters.
After taking the bad-fibre cuts, a competitor still in the common kernel
need **not** cross two fibres. Its error row may survive even though its
plane was killed. For example, on one three-site fibre take error rows
\((1,1,0)\), \((0,1,1)\), with both locator restrictions zero. Selecting
the first site kills both locator planes but leaves the second error row
in the kernel. The next separation stage must discard **all already-killed
planes**, as Step 4 does. The exact probe retains this local
example. Its role is to test the separation step in isolation.

The published sandwich rank-concavity implication and degreewise recurrence
are compatible with the present result. The new argument avoids their
characteristic-dependent generic-root input, but does not replace it when
establishing generic shortened product ranks. The surviving high-growth
pencils and arbitrary high-dimensional lists remain uncontrolled.

## Reproduction and evidence status

```sh
LEAN_NUM_THREADS=4 scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeFiberRank.lean
python3 -B scripts/probes/probe_pp26_fiberrank.py
```

The Lean file has no admissions and prints axioms for the new proof steps.
All sets are contained in `propext`, `Classical.choice`, `Quot.sound`;
the closed split certificates and predecessor arithmetic use no axioms.

The standalone exact Python probe checks:

- all 514 function spaces of dimension at most two in the six specified
  small-field/length combinations, with 3,823 prescribed large overlaps
  and 37,805 overlap-pair checks;
- 388 actual polynomial-space/pencil pairs, 3,852 evaluated fibres and
  1,192 complete chain linear systems over characteristics 2, 3, 5, 101,
  1009 and the BLS scalar prime; 238 pairs have growth at most two;
- every sum-133 split, the whole agreement window via positive linear
  coefficients, and the binomial values by both `comb` and factorial ratios;
- the strict-fibre-size, rank-three and 49-fibre negative controls, and
  the surviving-error-row regression just described.

These are **reproducible exact computational evidence**, not characteristic
transfer arguments. The general local claims are supplied by Lean, and the
global theorem is the written proof above. No conjectural classification,
new axiom, or unverified numerical input is used.
