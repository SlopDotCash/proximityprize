# List floors without a source lookup cutoff

At length $2^{30}$ and tolerance $2^{-128}$, the following are lower
bounds on the **first failing list error count**. They hold on every
supplied smooth injective domain over every prime
$P_{\mathrm{BLS}}\le p<2^{256}$, at every positive interleaving width.
The closed ball through one fewer error is safe on every injective domain
for every prime $p\ge P_{\mathrm{BLS}}$.

| Rate | First failure at least | Gain over published resultant floor | Source module |
|---|---:|---:|---|
| $1/8$ | 755,903,577 | 846,634 | [SaturatedBlsEighth](../../../ArkLib/Research/ProximityGap/Frontier/SaturatedBlsEighth.lean) |
| $1/16$ | 862,312,162 | 1,278,050 | [SaturatedBlsSixteenth](../../../ArkLib/Research/ProximityGap/Frontier/SaturatedBlsSixteenth.lean) |

The [recursive proof](recursive-resultants.md) gives 346,562,532 and
593,416,493 at half and quarter rate. The verifier here also includes a
weaker quarter-rate check at 593,384,974. The upper bounds are unchanged.
The two new `bracket` theorems prove existence
of the actual `RankReview.listAnswer` and bounds its returned integer.
No rank, irreducibility, or arithmetic residual is an input to that theorem.

## Source counting at arbitrary degree and derivative weight

For total jet degree $t$, derivative-weight limit $W$, and highest-jet
exponent cap $c$, the exact number of positive-derivative columns is
$$
C(t,W,c)=\sum_{b=0}^{\min(t,c)}
 C_2(t-b,\max(0,W+1-3b)).
$$
Here $C_2(s,l)$ is the established closed count of pairs
$(i,j)\in\mathbb N^2$ with $i+j\le s$ and $i+2j<l$.
The [unrestricted adapter](../../../ArkLib/Research/ProximityGap/Frontier/UnrestrictedResultantList.lean)
uses this sum directly. Its source lower bound is
$$
\sum_{t=0}^\nu C(t,W,c)\max(0,mA-(k-1)t).
$$
The equalities with the existing combinatorial source count hold for
all natural parameters. Neither a finite lookup table nor a bound on
$W$ or $\nu$ is needed. The resultant counting and all-width transfer
use the same hypotheses as `SaturatedResultantList`. The new evaluator
handles larger supports.

The verifier checks the following three fixed certificates.

| Rate | $A$ | $m$ | $W$ | $\nu$ | $c$ | Rank upper bound | Source lower bound |
|---|---:|---:|---:|---:|---:|---:|---:|
| $1/4$ | 480,356,851 | 203 | 163 | 362 | 53 | 1,349,480,097 | 1,448,993,225,185,802,154 |
| $1/8$ | 317,838,248 | 200 | 198 | 471 | 65 | 2,101,140,585 | 2,256,082,540,039,949,390 |
| $1/16$ | 211,429,663 | 190 | 228 | 594 | 74 | 2,648,109,556 | 2,843,385,997,093,709,304 |

The sixteenth-rate derivative weight exceeds the previous evaluator's limit. The rank bound includes
even the highest-jet columns removed by the cap. The smaller source
count uses the cap exactly. The strict source surpluses are
4,381,325,226, 15,821,622,350, and 12,282,439,160.
The required integer budgets are respectively
153633078696549723948373245002827544879,
153220408780339146020199256822915985445, and
153972883308768517945671336189783822799. Each is at most
$\lfloor P_{\mathrm{BLS}}/2^{128}\rfloor=
154095187621958656428822154526901524485$.

## A sharper singular-resultant theorem

[SharpSingularJet](../../../ArkLib/Research/ProximityGap/Frontier/SharpSingularJet.lean)
also retains the subtraction in the weighted Sylvester degree bound.
Let a differential equation $Q$ have total jet degree $t\le\nu$ and
positive highest-jet degree $b\le c\le\nu$. At any positive derivative
order $r+1$, the resultant of $Q$ with its highest separant has lower-order
jet degree at most
$$
 (b-1)t+b(t-1)-b(b-1)
 \le R=(2c-1)\nu-c^2.
$$
The second inequality is proved for all natural parameters with the
stated guards. It is strictly smaller than the previous envelope
$2c\nu$. This degree theorem requires neither irreducibility nor a
characteristic restriction.

For **irreducible** $Q$, `singular_card` bounds any finite set of actual
polynomial solutions on which the highest separant vanishes by
$$
 R^2 P_r\bigl(1+2K(R-1)\bigr)^r,
 \qquad
 P_r=\prod_{j=1}^r\frac{n-k+j}{A-k+j}.
$$
The formal statement uses natural subtraction at $R=0$. Its hypotheses
are $r<K$, $k\le K$, $k\le A\le n$, an injective evaluation domain,
and characteristic zero or
$\operatorname{char}F>\max(K-1,\nu,R)$.
Every member must be a degree-below-$k$ solution with at least $A$
agreements and vanishing separant. Irreducibility and the characteristic
guard ensure that the eliminated equation is nonzero.

This sharper singular count is **not used** in the operational
floors above. A new sum over irreducible factors is still needed to
replace the operational charge. Directly substituting the smaller $R$
into the old per-degree charge is not justified by this theorem alone.
The arithmetic verifier includes sparse equations attaining the degree
envelope, plus repeated-factor and characteristic-two failure controls.
The Lean proof establishes the general claim.

## Validation and scope

Run from the repository root. Check each rank block separately before
building the imports to bound peak memory usage.
The final proof normalizes the block indices and combines the equalities
while the row function is symbolic. This avoids recomputing the closed
rank expressions during definitional equality checking.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/UnrestrictedResultantList.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.UnrestrictedResultantList
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SharpSingularJet.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/WideSixteenthRank0.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/WideSixteenthRank1.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/WideSixteenthRank2.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/WideSixteenthRank3.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.WideSixteenthRank0
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.WideSixteenthRank1
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.WideSixteenthRank2
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.WideSixteenthRank3
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SaturatedBlsEighth.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SaturatedBlsSixteenth.lean
python3 -B scripts/probes/replay_unrestricted_resultant.py
```

Each new Lean module prints its theorem axioms. Only `propext`,
`Classical.choice`, and `Quot.sound` occur. The verifier independently
sums individual contact contributions, counts capped source columns in
two orders, and checks the rational charge by a cleared denominator.
One fewer agreement fails these fixed source certificates. This leaves
actual list failure and global optimality open.

Combined with the independent recursive half- and quarter-rate results,
the four list floors are 346,562,532, 593,416,493, 755,903,577, and
862,312,162. This note adds the last two. It changes neither MCA bounds
nor the two smaller named-prime benchmark thresholds. It
does not prove exact first failures, the stronger written geometric
bounds, or either grand challenge. The open structural task remains a
stronger uniform bound on actual solution families or their agreement
incidences, with every geometric step connected to the operational code.
