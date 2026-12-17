# Splitting the early contact allowance at rate one eighth

At **321,700,000 agreements** this written proof covers **752,041,824 errors**, so
the first failure is at least **752,041,825**. This gains 150,000 errors under the
hypotheses and definitions of [the ordinary-order
calculation](mca-eighth-ordinary.md). Set n=2³⁰, k=2²⁷, D=k−1 and A=321700000. Use
its scalar reduction, original nonjoint supports, marked witnesses, geometric
counting and order tests throughout. In particular the grid can be any injective
length-$2^{30}$ grid in a prime field of size at least the BLS12-381 scalar prime.
The claim holds at tolerance $2^{-128}$ for every positive finite interleaving
width.

## A better strip loss before the terminal cases

Use [the uniform division test](mca-capped-rank.md) on the current product of
strictly assigned regular factors. For a lower corner (x,y,z,b) the product has
height at least x, jet degree at least y, derivative index at least z and weighted
degree δ≥bD. Every regular factor costs at least 4D+3 in weighted degree, which
adds on products. Consequently **δ<8D forces a singleton**. The contact bound on
the marks of any assigned witness then improves from δ+A−D to δ+⌊(δ−4D)/3⌋.

Split the first Middle corner (561,1,3,4) and the Peel corner (3,3,8,4) as
follows. Use the same x,y,z in every piece.

| Actual weighted degree | Lower bound bD | Contact excess η |
|---|---:|---:|
| 4D≤δ<7D | 4D | D |
| 7D≤δ<8D | 7D | ⌊4D/3⌋ |
| 8D≤δ | 8D | A−D |

For the first two ranges these allowances follow from the single-factor bound. For
the third, use the general separant bound even for a product. In each range use
that range's lower weighted degree and upper excess together in the division
telescope. With multiplicity parameter m, V=⌊(mA−1)/D⌋ and source caps H,V,W,L,U,
its loss is bounded by

    η ∑_{j≥1} N(H−jx, min(V−jy,⌊(mA−1−jbD−(j−1)η)/D⌋),
                 W−jz,L−j,U−2j).

Here N counts monomials excluding powers of X. The actual product and the marked
sets remain fixed during the divisions of this test. After a successful cut,
recompute the range for the reduced product. The alternatives use the same source
and geometric price. The other Middle corners and both Early tests keep their
original contact allowances.

## Interpolation sources and remaining signed rows

Use the following exact sources, keeping the same reservation triples after the
primary entry as in the ordinary-order calculation.

| Source | m | H | V | W | L | U |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 66 | 4640 | 158 | 64 | 16 | 32 |
| Early height | 121 | 3800 | 290 | 119 | 29 | 60 |
| Early degree and index | 121 | 6600 | 290 | 119 | 29 | 60 |
| Middle | 1200 | 44700 | 2876 | 1200 | 300 | 605 |
| Peel | 2200 | 295000 | 5273 | 2112 | 528 | 1118 |
| Tall linear | 12000 | 250000000 | 28762 | 11490 | 2959 | 6000 |
| Tall quadratic | 12000 | 250000000 | 28762 | 11490 | 2959 | 6213 |
| Tall five | 12000 | 250000000 | 28762 | 11490 | 2959 | 5900 |
| Short and WideSix | 18000 | 364500 | 43143 | 18180 | 4545 | 9429 |

The late corners for Tall linear are (3,3,7,10) and (2,2,6,16). Tall quadratic
uses (2,2,6,14) with last exponent at least two. Tall five uses (2,2,5,20). Short
at index five uses (350,15,5,15), (380,14,5,14), (410,13,5,13), (450,12,5,12) and
(500,11,5,11). At index six or seven the same source also handles (520,15,6,15).
This last corner, WideSix in the verifier, covers the outstanding index-six case
of combined maximum two at degree 15 and large height. Its maximum proper-cut
price at either index is 497412891811005000913508281394135040, below the Tall
linear price already paid.

Relative to the ordinary-order calculation make the following signed changes.

* Extend J7 and K7 through jet degree nine and weighted degree 10D. Change the K7
  slope to 1614.
* Extend Q1, Q2 and Q2high through weighted degree 14D. Extend Q2high through jet
  degree thirteen.
* For E1, E2d, E3, E3twelve and E3x use upper weighted degree 16D. Keep the E1
  split at 12D.
* Add E3x15 only at degree 15, from 15D through 16D. It uses E3x's source with
  height reduced from 90000000000 to 85000000000 to pay its proper-cut price. Its
  direct pointwise comparisons are strict. E3x itself retains its original height
  for degrees 13 and 14.
* Change the E5 upper height to 350, upper jet degree to 19 and upper weighted
  degree to 20D. Use slope 16900.

The coefficient schedules and partition prices are those of the ordinary-order
calculation with Q2high extended through degree 13. The value degrees remain at
most 11 for P,C and 10 for Q,R. With δ≤16D, coefficient X degree at most 14D gives
the new characteristic guard 25D<p. Recompute every inequality at A and the new
endpoints. The following are the smallest normalized margins rounded down.

| Row | Ordinary | Weighted |
|---|---:|---:|
| E2d | 482433 | 2161253 |
| E3 | 336909 | 1286608 |
| E3twelve | 122258 | 255843 |
| E3x at degree 13 | 96448 | 316468 |
| E6 | 326787 | 403976 |
| Q1 | 315986 | — |
| Q2 | 1132705 | — |
| Q2high | 113557 | — |

Run the [verifier](../../../scripts/probes/probe_mca_eighth_split.py) in a fresh
process with assertions enabled.

    python3 -B scripts/probes/probe_mca_eighth_split.py

It shares the [coefficient
tests](../../../scripts/probes/eighth_ordinary_sections.py) and [integer
prices](../../../scripts/probes/eighth_ordinary_prices.py) with the preceding
calculation. The verifier reconstructs 22 degree-specific coefficient certificates
from 4,452 rank comparisons. It checks 374 partitions and 56,377 local states.

The full cover checks 21 uniform cuts and 17,316 signed or coefficient
comparisons. Among 183,828 singleton shapes, 101,983 are direct and 81,845 covered
by intervals. The empty and pair cases are included. The maximum is direct at
height 343, jet degree 31, derivative index five, last exponent one and combined
maximum two.

    Unreserved prefix    11426309011413364717286486349859778449
    Additional pair cost 126874437900016307300944448469058662912
    Largest total        154092132459570859908778611442956330681
    Budget               154095187621958656428822154526901524485
    Spare                     3055162387796520043543083945193804

This contradicts the choice of one more label than the budget. Monotonicity gives
the same safety conclusion for all smaller error counts. These exact checks
support a written proof. The full geometric assembly is not formalized in Lean.
The exact first failure remains open.
