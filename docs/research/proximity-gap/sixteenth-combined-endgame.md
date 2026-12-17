# Last-degree routing at rate one sixteenth

At length $2^{30}$ and exclusive degree $2^{26}$, **213,590,000
agreements suffice** for MCA safety at tolerance $2^{-128}$. Equivalently,
**860,151,824 errors are safe** and the first failure is at least
**860,151,825**. This holds for any injective grid and positive finite
width over a prime field at least as large as the BLS scalar field.
It improves the [scaled windows](sixteenth-scaled-windows.md) by
10,000 errors, the graded calculation by 40,000 and the earlier
quadratic-contact bound by 106,000. The exact threshold remains open.

The new complete profile combines the four
[linear dense-class sections](linear-combined-sections.md) with cheaper
prices for removal sources whose selected factor has last degree at most
two. Its exact production replay is recorded below. The proof combines written geometry,
exact arithmetic and selected Lean lemmas.

## A degree guard that survives the removal process

The proper separant-graph theorem is available for an individual factor
of last degree at most two, even when its **upper index cap** is nine or
ten. The index alone no longer establishes that hypothesis, so it must
be retained from the actual case. Apply the theorem with common upper
factor triple g2=(1350,42,10), auxiliary triple u, and

    s=g2-(1,1,3), L=s+(0,0,1).

The regular section price is

    ceil((k+1)^3 [D_g2 D_u P5(L)/20
                  + D_g2 D_s D_u P5(L)/60]).           (1)

All directions are in the common nef cone. This is the three-grade
version of [separant graph sections](separant-graph-sections.md). Its
cycle argument explicitly permits upper factor caps. It does not insert
upper caps into a signed overlap calculation.

Use the following order of removal decisions. It is compatible with
all corners in the exact replay.

* At index ten and last degree at least two, use Base. Its small-delta
  window ends at 8D+2, and its other corner starts at 8D.
* At index nine and last degree three, use Base with the same overlap.
* At index ten and last degree one, use the three Ten windows. The
  retained product is a single linear factor.
* An index-nine quadratic product uses its signed intervals and Nine2.
  An index-eight quadratic product uses its signed intervals and
  Quadratic. Each constituent missed by the proper auxiliary has last
  degree at most two.
* A remaining product has index at most seven, or is linear in U3.
  Its remaining singleton is therefore of last degree at most two.
  The old separate pair-end payment remains in force.

The small Base windows may use the singleton excess estimate because
two strict factors would have total weighted degree at least 8D+6.
The original closed overlap covers the transition. Actual last degree
is additive, so a nonempty product of last degree one is a singleton.
A product of last degree three and index at most ten can have index
only nine or ten. These are exactly the Base cases above.

Thus Base's price stays unchanged. The qualified other terminal
sources use the minimum of their old complete price and (1). Nine2
and the index-nine signed entries have last degree at most two under
this routing, so their proper section and preceding-whole prices can
also use their own upper index-nine triple in (1). Survivor-conditioned
partial summation is retained unchanged. Where it is smaller the old
shared price still applies. The envelope also retains the ordinary
Base entry, which pays for every cubic case. The verifier rejects any collision
between the qualified auxiliary triples and those of the other uniform
sources or the leading-coefficient payment. In particular a Base removal
uses the index-ten upper triple even if its actual index is nine. The
index-nine preceding payment with the larger of the Base and Nine2
auxiliary caps can therefore be reserved for quadratic products.

The restriction to last degree at most two is essential. For
f=U3^3+U0, at (U0,U1,U2,U3)=(-1,1,1,1), write S=f_3, C0=f_33, R=D0 f and
T=-C0 R/S=-2 U1/U3. Then S delta(T)=-8, while the quadratic graph
recurrence, which omits (C0)_3, gives -10. The difference is the
missing cubic term. The exact verifier preserves this negative control.

## The complementary terminal classes

Use the four rows in [linear combined sections](linear-combined-sections.md).
The all-class uniform thresholds for indices seven, eight and nine are
now 29D, 25D and 19D, respectively. The new proper sections bridge
[28D,29D] at (w,d)=(7,28), [24D,25D] at (8,24), and
[17D,19D], [18D,19D] at (9,17),(9,18).

For these actual (w,d) pairs, the densest combined class takes its
proper-section fee. Every complementary class takes the direct quartic
fee with both the last exponent and combined degree retained. The
maximum over those mutually exclusive actual classes bounds the one
remaining factor. The script checks all four joins with the corresponding
uniform source. In particular, an unbounded-delta assertion is unnecessary.
The original direct fee is still available when it is smaller.

## The literal profile at A=213590000

Start from [scaled windows](sixteenth-scaled-windows.md) and make the
following changes, all spelled out in the new driver's `configure`.

* Primary height is 5600. Early's degree/index height is 10400, and its
  separate height-corner source has height 9900. Middle's degree/index
  source has height 4000000.
* Ten uses (m,W,H,L,U)=(192000,221488,8000000000,55168,109344).
  Its three original singleton excess windows are retained.
* Quadratic is scaled by four, to m=48000. Nine2 is scaled by four,
  to m=192000, and its height is 3200000000.
* Nine, Eight and Seven have the new thresholds 19D,25D,29D.
  Short8's first height corner is 624. Short8d's degree-21,22,23
  corners have heights 541,533,525. Short7's height corner is 646.
  Short9 is scaled by four.
* The six affected signed index-seven upper heights become 646. The
  new index-eight combined-five body receives degrees 13 through 17,
  with source jet caps 165000,160000,154154,154154,154154.

The common entry triples are (5600,254,94), (2200,85,22) and
(1350,42,10). The leading-coefficient-zero payment and every lower-order
and singular payment stay in the accounting. Source scaling multiplies
m,W,H,L,U. Actual factor corners are not scaled. V is always recomputed
from A. Every changed source is checked through all division debits.

## Scope and exact checks

Use n=2^30, exclusive message degree k=2^26, every prime at least BLS,
any injective grid and any positive finite width. Scalar projection
avoids the proper subspaces for B+1<p selected witnesses. Marked hits
are used for interpolation while original full nonjoint supports remain
in the persistence argument. No multiplicative subgroup is assumed.

    python3 -B scripts/probes/probe_sixteenth_combined_endgame.py
    python3 -O -B scripts/probes/probe_sixteenth_combined_endgame.py
    python3 -B scripts/probes/probe_linear_combined_sections.py
    python3 -O -B scripts/probes/probe_linear_combined_sections.py
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/LinearCombinedSections.lean

The new small drivers reuse the in-repository exact lattice/accounting
kernel, whose SHA-256 during verification is
`380287a9c9198c986bcb42eda6060b12d7e16d7c84a742f80aedf51946278271`.
They read no saved search outputs and use integer/Fraction arithmetic
with explicit errors. The local complementary population and residue
checks are independent layer counts.

The Lean companion checks ten cap-exhaustion, odd-cap redundancy,
finite-window and actual-class selection lemmas. All audited axiom sets
are subsets of propext, Classical.choice and Quot.sound. The local rank
formula, geometry and whole operational MCA theorem remain written inputs.

## Complete replay result

Both normal and optimized-mode complete replays pass all 18 uniform sources and their
finite division debits, 149 quadratic signed intervals and 3204
height/contact checks, the four additional linear sections and their
318 contact/height checks, and all 801151 shapes. Of these, 255353 take
a terminal factor bound, including the four new class-dependent fees.
It checks 598 populations/moments and independently rechecks 158835
strip/graph counts. The largest bill occurs at (h,d,w,a)=(456,20,7,2).

    total = 153912575774752896267986915440957254837
    budget = 154095187621958656428822154526901524485
    spare =    182611847205760160835239085944269648.

The uniform, signed and pair-end totals are respectively
152090671390932995242079937247142712134,
134218048462083930592079425189960075564, and
132766478892417654901169807460564906553, all below the same budget.
Every reported source,
interval, component total and final count agrees across the two modes.
No claim is based on a conditional or truncated contact scan.

## What remains open

The largest current bill is still the index-seven quadratic with
(h,d)=(456,20), followed closely by the linear index-eight degree-20
case. The four dense linear section fees are no longer the controlling
cost. Advancing this certificate further requires rechecking both the
quadratic join/direct fee and the removal comparisons. Its small positive
margins cannot be extrapolated to a lower A. Other sources or techniques could still improve the bound.

In the sponsor field range on smooth domains, the previously proved
ceiling in [the review table](full-prize-review.md) remains
1000341505. The new lower endpoint 860151825 is strictly smaller, so
the operational threshold and the full prize remain unresolved.
