# How the choice of Taylor support changes MCA safety

At length $2^{30}$ and tolerance $2^{-128}$, the following safety counts hold
on every injective grid over a prime at least the BLS scalar prime, at every
positive interleaving width. Gains are over the [cubic parent proof](cubic-parent-mca.md).
A safe count $s$ places the first failure at or above $s+1$.

| Rate | Safe errors | Gain | First failure at least | First failure at most on smooth grids¹ |
|---|---:|---:|---:|---:|
| 1/2 | 334,673,871 | 0 | 334,673,872 | 520,093,680 |
| 1/4 | 576,696,135 | 458 | 576,696,136 | 792,723,457 |
| 1/8 | 739,430,045 | 8,825 | 739,430,046 | 926,941,185 |
| 1/16 | 848,177,290 | 15,785 | 848,177,291 | 1,000,341,505 |

¹ The inherited upper bounds use $p<2^{256}$. The list estimates are unchanged.

## What changed

In a monomial of total jet degree $t$, let $b$ be the exponent of the second
derivative and let $a$ be that of the first. Each layer allows
$0\le a\le\min(t-b,f_b)$ up to a degree cap $t\le C_b$. Increasing $f_b$
can add both interpolation columns and rank constraints. Increasing $C_b$
can raise the scalar cost of the separant chain. We varied these two sequences
alongside the weight window and the incidence cutoff.

At quarter rate the same rank certificate supports a different cap. At
eighth and sixteenth rates both the first-derivative profile and the
row prices were recomputed. Half rate retains the old safe count.
The [counting lemma](../../../ArkLib/Research/ProximityGap/Frontier/CubicSupportBudget.lean)
counts the first-derivative exponents in each displacement window and takes
the smaller of the cover and common-parent bounds. It works with a supplied
profile, so the proof of this counting rule need only be given once.

| Rate | Multiplicity | Weight window | Scalar height | Sum of rank bounds | Interpolation surplus |
|---|---:|---:|---:|---:|---:|
| 1/2 | 45 | 19 | 1,077 | 75,223 | 10,637,763 |
| 1/4 | 41 | 25 | 1,464 | 92,004 | 470,670,125 |
| 1/8 | 40 | 31 | 1,933 | 109,984 | 582,772,917 |
| 1/16 | 39 | 39 | 2,306 | 132,034 | 2,730,032,738 |

The last column counts scalar coefficient slots left after the graded
constraints. The constraints charge each rank at grade $t$ for $H+1-t$
coefficients on each of $2^{30}$ coordinates. A positive surplus suffices
to start interpolation. The separate scalar bad-set estimate must also
fit within $\lfloor P_{\mathrm{BLS}}/2^{128}\rfloor$.

## Verification

[ShapedCubicMca](../../../ArkLib/Research/ProximityGap/Frontier/ShapedCubicMca.lean)
checks the row counts, recovery, gains and operational statements in Lean.
The [independent replay](../../../scripts/probes/probe_shaped_cubic_mca.py)
reads the support choices, verifies matching and cover certificates and
recomputes every scalar budget using integers and rational arithmetic.
The optional matrix check performs elimination modulo $2^{61}-1$ on each
nonempty block. The Lean upper bound holds uniformly across the allowed fields.

For each of these four fixed profiles the next error exceeds the scalar
budget when the minimum admissible height is recomputed. Other choices
could still certify that error.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ShapedCubicMca
python3 scripts/probes/probe_shaped_cubic_mca.py
# Optional, with python-flint installed
python3 scripts/probes/probe_shaped_cubic_mca.py --all-ranks
```
