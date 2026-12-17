# Pinned agreements sharpen all four list bounds

For subsequent improvements, see the
[weighted Taylor profiles](weighted-list-profiles.md) and the
[current operational bounds](full-prize-review.md).

Fix $n=2^{30}$, a prime $p$ at least the BLS scalar prime, an injective
evaluation grid and an arbitrary interleaving width. Every closed ball
through the error count in the second column has list size at most
$\lfloor p/2^{128}\rfloor$. For a smooth domain, positive width and
$p<2^{256}$, Lean also proves existence of the first failing count and
the following inclusive intervals.

| Rate | Safe errors | First failure at least | First failure at most | Additional safe errors |
|---|---:|---:|---:|---:|
| [1/2](../../../ArkLib/Research/ProximityGap/Frontier/PinnedBlsHalf.lean) | 347,262,783 | 347,262,784 | 524,287,996 | 700,252 |
| [1/4](../../../ArkLib/Research/ProximityGap/Frontier/PinnedBlsQuarter.lean) | 594,075,856 | 594,075,857 | 794,820,609 | 659,364 |
| [1/8](../../../ArkLib/Research/ProximityGap/Frontier/PinnedBlsEighth.lean) | 756,446,318 | 756,446,319 | 931,135,489 | 542,742 |
| [1/16](../../../ArkLib/Research/ProximityGap/Frontier/PinnedBlsSixteenth.lean) | 862,745,373 | 862,745,374 | 1,002,438,657 | 433,212 |

The comparison uses the [recursive half and quarter estimates](recursive-resultants.md)
and the [unrestricted eighth and sixteenth estimates](unrestricted-resultant-floors.md).
The half-rate theorem also preserves the field-dependent lower bound.
The two smaller designated primes have different budgets.

## How the improvement works

At a stage with $a$ already shared agreements, each difference of messages
is divisible by the product of their $a$ linear factors. Recovering the
remaining quotient takes only $k-a$ coefficients. In the
[incidence proof](local-pinned-jet-cuts.md) this shorter prefix compensates
for choosing the next agreement among just $A-a$ remaining hits. The
uniform price then uses $kn/A$ in place of the more expensive incidence
product. The bound applies again to the equations for singular solutions.

At order three, write $R=2cV$, $T=2R^2$, $U=2T^2$, and
$h(v)=kn\max(1,2(v-1))/A$. The list cost on these profiles is
$$
 V h(V)^3+R h(R)^2+T h(T)+U.
$$
The four terms correspond to the four possible stopping orders. Lean
checks the rational cost, field budget and characteristic guard. The
[arithmetic replay](../../../scripts/probes/replay_pinned_list_floors.py)
also checks that the previous unshortened recursive cost exceeds the
BLS budget at each of these same profiles.

| Rate | Agreements $A$ | Multiplicity $m$ | Index $W$ | Degree $V$ | Top cap $c$ | Column surplus | Deficit at $A-1$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 726,479,041 | 330 | 194 | 443 | 64 | 9,681,731,895 | 15,383,693,985 |
| 1/4 | 479,665,968 | 307 | 248 | 546 | 82 | 45,796,080,516 | 12,972,147,555 |
| 1/8 | 317,295,506 | 286 | 284 | 674 | 94 | 77,621,148,988 | 25,213,287,860 |
| 1/16 | 210,996,451 | 267 | 321 | 834 | 107 | 123,774,897,178 | 50,518,768,310 |

Each surplus is the number of source columns minus $n$ times the
triangular rank bound. The kernel evaluates rank slices in separate
modules and adds contiguous ranges of highest-jet exponents. It checks
both source counts for each row. Losing one agreement defeats the
strict interpolation surplus for that particular profile. A different
profile could succeed, so this boundary supplies no failure witness.

## Replay

Build the desired entry point on a warm checkout. The full set is split
into four targets so that one machine need not evaluate all rank tables
concurrently.

```sh
for rate in Half Quarter Eighth Sixteenth; do
  ./scripts/lake-locked.sh build "ArkLib.Research.ProximityGap.Frontier.PinnedBls${rate}" || exit 1
done
for den in 2 4 8 16; do
  python3 scripts/probes/replay_pinned_list_floors.py "$den" || exit 1
done
```
