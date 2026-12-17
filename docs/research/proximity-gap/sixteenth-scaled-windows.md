# Larger exact sources and separate removal windows at rate one sixteenth

At n=2^30, exclusive message degree k=2^26, **213,600,000 agreements
suffice**: **860,141,824 errors are MCA safe**, and any first failure is
at least **860,141,825**. This adds **30,000** safe errors to
[sixteenth contact windows](sixteenth-contact-windows.md). This is a
written-proof bound with a complete exact arithmetic replay, not an
end-to-end Lean theorem or a solution of the prize.

The scope is every prime at least the BLS12-381 scalar prime, every
injective length-2^30 grid, every positive finite interleaving width,
and every received pair. The count is at most
154095187621958656428822154526901524485 labels, hence probability at
most 2^-128. Full original nonjoint supports are retained independently
of the A chosen interpolation marks. For arbitrarily large primes,
existence of a first failure is not asserted.

## The finite-scale loss and the actual obstruction

The graded predecessor is limited by three different effects: short
linear removal strips, the index-eight quadratic join, and the direct
index-seven quadratic fee. Increasing all source dimensions can reduce
finite-multiplicity losses, but every resulting auxiliary must be priced
again. One attempted configuration passed every interpolation comparison
and failed the global budget: its uniform total was
190670851003224994759582456365333513634, above the allowed count.
Reducing the index-nine source's scalar height, while keeping its larger
multiplicity and other caps, repairs that failure. No asymptotic limit
or approximate scaling rule is used in the certificate.

The source `early` now checks only its degree and index corners with
height 10200. A separate source `early_height`, with height 10000 and
identical other caps, checks the height corner. Both have
(m,W,L,U)=(144,171,41,82), and V=floor((mA-1)/D)=458.
Their common pricing envelope is (10200,458,171). At this A, a single
source of height 10200 fails the height corner; height 10000 fails the
other two. Choosing the source according to the applicable removal
corner is legitimate: the selected source still vanishes on all pending
assigned witnesses and misses a constituent by the same division proof.
No degree allowance is spent twice, and the existing envelope covers
both choices.

The final source `short9` has (m,W,H,L,U)=(6000,7360,220000,1730,3491)
and corner (h,d,w,delta/D)=(540,17,9,17). Its final bill belongs in the
maximum over terminal sources, rather than being added to every other
terminal bill. The complete shape enumeration selects it only where its
hypotheses hold.

## Literal source and interval data

The small executable addition is
[probe_sixteenth_scaled_windows.py](../../../scripts/probes/probe_sixteenth_scaled_windows.py).
Its `configure` function gives all changes from the graded profile.
It reuses the existing exact lattice and accounting kernel instead of
copying a large verifier. No saved counts, searches, or external package
are inputs to a verification run.

The Primary source has height 5500. Middle's degree/index source has
height 2500000. The original Base and Ten shapes are scaled by two and
four respectively, after changing their heights to 100000000 and
250000000. Quadratic's height is 50000000 and its index-eight threshold
is 21D. Nine has pre-scaling (W,L,U,H)=(13966,3432,6860,200000000),
Eight has (14133,3448,6893,100000000), Seven has
(14300,3458,6914,100000000); all three are scaled by four.
Nine2 is scaled by two after setting its height to 200000000.

Short8 uses pre-scaling (W,L,U,H)=(7386,1764,3520,174817) and corners
(620,3,8,4), (560,3,9,16), (551,16,9,16). Short7 uses
(7405,1760,3520,168931) and (642,3,7,4). Both, and the unchanged
Short8d shape, are scaled by eight. Short6 and Short6d are scaled by
four. Scaling multiplies m,W,H,L,U; V is recomputed from the actual A.
Factor corners are not scaled. Every original division debit is summed
through its finite termination; all these sources have strictly positive
net dimensions.

The signed index-seven interval begins at height 457 instead of 459.
Its existing body 24 receives degree-22 and degree-23 instances with
source jet caps 1240000 and 1220000. These cover all of [22D,24D]
and [23D,24D], respectively, at both height endpoints 360 and 642.
The previous body alone left gaps at these degrees after lowering A.

Two additional index-eight signed bodies have data
(w,hlo,hhi,q0,W,L,H,i,z; U,j):

    (8,3,1350,115222,103904,23550,20000000000,3523,4; 46833,696)
    (8,3,1350,60320,59797,12529,2000000000,1686,5; 25012,119).

The first is used at degrees 13 through 20, with source jet cap
313955-2000(d-13). The second has cap 154154 at degrees 18,19,20.
The driver also retains the two old degree-20 bodies and adds the two
lower-degree instances of body 25. Each exact interval is recomputed
from its signed affine inequality, including both height endpoints and
every contact through the first zero tail. The complete interval unions,
not individual source extrapolations, establish coverage.

Use the same two contact budgets, coefficient-zero-locus payment,
proper separant-graph prices, simultaneous linear terminal cap, projected
Early/Middle prices and survivor-conditioned partial summation as the
predecessor. In particular, the fee for the leading-coefficient zero
locus remains 275490750800680022026581608235008. No regularity assumption
on that coefficient has been silently added.

## Exact reproduction

    python3 -B scripts/probes/probe_sixteenth_scaled_windows.py
    python3 -O -B scripts/probes/probe_sixteenth_scaled_windows.py

Both runs verify all 18 uniform sources, 144 signed intervals,
3204 height/contact comparisons and 801151 shapes, with 253479 direct
cases. Each checks
578 populations/moments and independently rechecks 80310 strip/graph
counts. The maximum is the quadratic shape (h,d,w,a)=(456,20,7,2):

    total = 153769271736217466228221594633388584933
    spare =    325915885741190200600559893512939552.

The complete output of the two runs agrees byte for byte. The
verifier uses explicit exceptions and exact
integer and rational arithmetic, including its inherited negative control rejecting a
misleading truncated contact scan. Geometry, rank and persistence are the
written inputs already cited by the predecessor; these arithmetic checks
do not turn them into kernel proofs.
