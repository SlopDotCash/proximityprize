# Kernel-checked second-prime MCA safety from the polar component price

At length $n=2^{30}$ with bad-label budget $2^{31}$ (the second designated prime), MCA is safe through **309,812,500 errors at half rate** and **529,407,000 errors at quarter rate**, on every injective domain and at every positive interleaving width. Both statements are kernel-checked end to end. They include the two windows of [Tangent determinants and three second-prime safety bounds](tangent-polar-windows.md), 309,800,000 and 529,350,000 errors, which until now had Lean interpolants and allocations but no assembled safety theorem. [Lean assembly](../../../ArkLib/Research/ProximityGap/Frontier/SecondPrimePolarSafety.lean) · [Polar component cap](../../../ArkLib/Research/ProximityGap/Frontier/PolarNonlinearComponentCap.lean)

| Rate | Previous kernel-checked safety | Kernel-checked safety now | First failure at least | Written lower endpoint ([review](full-prize-review.md)) |
|---|---:|---:|---:|---:|
| $1/2$ | 306,780,000 | **309,812,500** | 309,812,501 | 313,250,001 |
| $1/4$ | 525,150,000 | **529,407,000** | 529,407,001 | 534,425,001 |

The characteristic must exceed $(2b_1-2)(r_1t-1)$ for the primary shape below, about $1.09\cdot10^{12}$ at half rate and $6.66\cdot10^{11}$ at quarter rate, and the field must have at least $2^{31}\cdot2^{128}$ elements. `second_prime_polar_rates` discharges both for the literal subgroup codes of the second designated prime.

## A guarded per-component price

The factor accounting engine `TwoSurfaceFactorAccounting.two_surface_accounting` takes any per-component price satisfying `NonlinearComponentCap`. The earlier assemblies used the logarithmic price. The polar price of `PolarNonlinearComponentCap` is sharper but needs three arithmetic conditions: $a\le s$, a positive Veronese determinant gap, and $m(m-1)\le\max(A,b)$ so that the characteristic bound already covers the polar step. The new price `guardedPolarPrice s a` is

- $0$ when $W<bd$ or $m<b$, since then no factor of value degree $b$, total degree at most $m$ and weight at most $W$ exists (its leading coefficients would violate the bounds);
- the polar price when the three conditions hold;
- the logarithmic price otherwise.

`guarded_polar_component_cap` proves `NonlinearComponentCap (guardedPolarPrice s a)` for every $(s,a)$ from the two existing caps. In the production tables the conditions hold at every non-vacuous point, so the fallback never prices anything there.

## The assembly

`polar_badCount_le` is one generic theorem for length $2^{30}$. Its inputs are two mixed-Hasse interpolation shapes $(r,b,s)$ with positive counts, the head cutoff $L\ge b_1s_2+b_2s_1$, a core size $c\le t-\lfloor e/L\rfloor$ with $n+2d<3c$, the affine-extraction gap, and a finite allocation table. Every bad-scalar family then has at most the table budget of labels. Head labels use the kernel-checked bounds of `SecondPrimeEighthAssembly`: at most $e+1$ per head, and for three or more large heads collinearity and the core-union bound $\min(j(e+1),\,jn-(j-1)\lceil jc^2/(c+(j-1)d)\rceil)$. The allocation tables and interpolation counts are checked by `decide +kernel`, the remaining side conditions by `decide`.

| Rate | Errors | Primary | Companion | $L$ | $c$ | Polar $(s,a)$ | Largest table count |
|---|---:|---|---|---:|---:|---|---:|
| $1/2$ | 309,800,000 | (23, 32, 85457) | (46, 65, 1093) | 5,589,682 | 763,941,769 | (8, 7) | 2,101,561,132 |
| $1/2$ | 309,812,500 | (23, 32, 542798) | (37, 52, 1170) | 28,262,937 | 763,929,314 | (9, 8) | 2,144,399,201 |
| $1/4$ | 529,350,000 | (18, 35, 27103) | (34, 68, 896) | 2,067,774 | 544,391,569 | (7, 5) | 2,136,814,778 |
| $1/4$ | 529,407,000 | (18, 35, 236515) | (30, 60, 935) | 14,223,626 | 544,334,787 | (8, 6) | 2,145,973,624 |

The first and third rows are the shapes of the tangent-polar note. With the sharper polar price their largest counts drop from 2,110,558,412 and 2,141,997,998 to the values shown. The second and fourth rows re-optimize the shapes for the same pipeline. The table is checked against the budget $2^{31}=2{,}147{,}483{,}648$ directly.

## Where this pipeline stops

For the primary shapes $(23,32)$ and $(18,35)$ the interpolation count stays positive only while $t$ exceeds about $763{,}926{,}989$ and $544{,}327{,}452$, and the required total degree $s_1$ grows without bound as that limit approaches. A larger $s_1$ raises the cutoff $L$, and with five collinear heads the remaining linear factors each cost $L$. At 309,812,600 and 529,407,100 errors the best shapes found exceed the budget by about 10 million and 1.5 million labels. The best neighbouring primary shapes, $(23,33)$ at half rate and $(18,36)$ at quarter rate, are already over budget at 309,812,500 and 529,407,000 errors, by about 4.2 million and 1.6 million labels. At 309,900,000 errors the best half-rate shape found, $(24,34)$, is over by about 126 million. The scan covered only these two-surface windows; it is not a proof that no other window works.

## What remains written

The written endpoints 313,250,001 and 534,425,001 come from [Second-prime MCA safety from received-line multiplicities](core-multiplicity-mca.md). That argument conditions the interpolation surfaces on up to five chosen heads with site-dependent vanishing orders and uses a third surface and a multiplicity defect. None of it is assembled in Lean. On the benchmark subgroup domain `SecondPrimeSmoothSeed.dom`, where `SecondPrimeCyclicCubics.half` and `SecondPrimePlanarQuartet.quarter` prove failures at 380,283,564 and 553,648,129 errors, the first failure is therefore kernel-checked to lie in $[309{,}812{,}501,\ 380{,}283{,}564]$ at half rate and $[529{,}407{,}001,\ 553{,}648{,}129]$ at quarter rate.

The rate-$1/8$ window of the tangent-polar note (671,088,639 errors) equals the existing kernel-checked floor and is not repeated. A sharper price cannot move that floor: at rate $1/8$ three large heads are not forced to be collinear at this agreement, and the four-head, five-head and six-head bounds of `SecondPrimeEighthAssembly` are proved only at $t=402{,}653{,}185$.

[Integer mirror of the Lean price, head bound and table](../../../scripts/probes/probe_second_prime_polar_safety.py) re-checks all four windows in a few seconds. With `--edge` it repeats the edge checks for the primary shapes $(23,32)$ and $(18,35)$; the comparisons with neighbouring shapes come from a broader scan of the same functions.
