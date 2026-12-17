# A smaller scalar budget at each derivative

[Degree-dependent supports](grade-dependent-half-mca.md) improve half rate.
[Rebalanced classes](rebalanced-class-mca.md) improve quarter and sixteenth
rate. The [full review](full-prize-review.md) gives the current brackets.

At tolerance $2^{-128}$ and length $2^{30}$, [Lean proves these MCA
bounds](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedCubicMca.lean).
The safe counts hold on every injective grid in every prime field of size
at least the BLS scalar prime and at every positive interleaving width.
The last column uses the existing failure witnesses on smooth grids
with the additional constraint $p<2^{256}$.

| Rate | Safe errors | Gain over shaped cubic | First failure at least | First failure at most |
|---|---:|---:|---:|---:|
| 1/2 | 334,677,595 | 3,724 | 334,677,596 | 520,093,680 |
| 1/4 | 576,699,985 | 3,850 | 576,699,986 | 792,723,457 |
| 1/8 | 739,433,443 | 3,398 | 739,433,444 | 926,941,185 |
| 1/16 | 848,180,422 | 3,132 | 848,180,423 | 1,000,341,505 |

## Why the charge decreases

The [previous certificates](shaped-cubic-mca.md) bound the degree of
every scalar coefficient by a common $H$. Interpolation gives more
information. A term of total jet degree $t$ already has scalar degree at
most $H-t$. Each derivative with respect to a jet variable lowers the jet
degree by one and cannot increase the scalar degree. After $z$ such
derivatives every surviving term therefore satisfies

$$
  \deg_{\rm scalar}(\text{coefficient})+\deg_{\rm jet}(\text{term})+z\le H.
$$

For example, with $H=1080$ the eight top-order stages at half rate can
use scalar degree bounds $1080,1079,\ldots,1073$ in turn. The proof still
pays the full $H$ for the initial exceptional set and uses the original
lower-order price. The same Taylor supports, displacement covers and
common parents work throughout. We change the agreement requirement,
interpolation height and incidence cutoff.

| Rate | Required agreements | Height | Incidence cutoff | Scalar interpolation surplus |
|---|---:|---:|---:|---:|
| 1/2 | 739,064,229 | 1,080 | 547,008,121 | 157,107,855 |
| 1/4 | 497,041,839 | 1,468 | 281,346,203 | 167,214,985 |
| 1/8 | 334,308,381 | 1,938 | 146,215,636 | 1,111,491,017 |
| 1/16 | 225,561,402 | 2,312 | 77,288,845 | 965,029,988 |

## Proof and checks

1. [The primitive kernel](../../../ArkLib/Research/ProximityGap/Frontier/CubicParentCertificate.lean)
   keeps its per-coefficient degree guarantee. The [slot theorem](../../../ArkLib/Research/ProximityGap/Frontier/CubicParentSlots.lean)
   transfers it to the selected interpolation support. Both original
   interfaces remain available.
2. [Differentiation](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedJetHeight.lean)
   preserves the inequality above, including when terms vanish in positive
   characteristic. [The agreement proof](../../../ArkLib/Research/ProximityGap/Frontier/ActualHeightAgreement.lean)
   uses the maximum surviving coefficient degree at each stage.
3. [The chain estimate](../../../ArkLib/Research/ProximityGap/Frontier/ShiftedHeightChain.lean)
   applies the decreasing height to the cubic and quadratic prices.
   The production file checks the graded counts, scalar payment and
   all-width transfer.
4. [The arithmetic replay](../../../scripts/probes/probe_shifted_cubic_mca.py)
   checks the inherited support witnesses and every rounded price.
   Holding the height constant across stages at these new parameters
   exceeds the scalar budget at all four rates. Allowing it to decrease
   and then adding one more error also exceeds the budget at each rate
   with the other choices fixed. These tests leave global optimality open.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ShiftedCubicMca
python3 scripts/probes/probe_shifted_cubic_mca.py
# Optional matrix replay using python-flint
python3 scripts/probes/probe_shifted_cubic_mca.py --all-ranks
```
