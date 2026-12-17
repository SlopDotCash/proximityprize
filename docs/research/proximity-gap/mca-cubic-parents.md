# Using three entries in the Taylor parent

On a grid of $n=2^{30}$ distinct points in $\mathbf F_p$, with prime
$p\ge P_{\rm BLS}$, the following bounds hold at tolerance $2^{-128}$
and every positive interleaving width. The last column gives the gain
over the [previous one-cubic proof](../../../ArkLib/Research/ProximityGap/Frontier/_S16L30OneCubicProduction.lean).

| Rate | Agreements $A$ | Safe errors $n-A$ | Gain |
|---|---:|---:|---:|
| 1/2 | 733,878,764 | 339,863,060 | 565,329 |
| 1/4 | 490,820,424 | 582,921,400 | 762,062 |
| 1/8 | 328,801,143 | 744,940,681 | 507,355 |
| 1/16 | 221,287,896 | 852,453,928 | 379,673 |

[`Cubic18.all_width`](../../../ArkLib/Research/ProximityGap/Frontier/Cubic18Production.lean)
states the safety result. For a smooth grid with $p<2^{256}$,
`Cubic18.production` also provides an upper bound on the first failing
count on that grid. At half rate it uses
[adjacent poles](../../../ArkLib/Research/ProximityGap/Frontier/McaPoleProduction.lean)
to obtain 520,093,677. The [written polar argument](mca-polar-compression.md)
goes further on safety. The two proofs have different interpolation
spaces and recovery arguments.

## How the rank saving works

The [cubic Taylor identity](cubic-parent-mca.md) produces dependencies
among the local constraints. One can translate a whole triangular set
of monomials through this identity. The useful quantity is the number
of surviving translated monomials less the number of rows they can
still meet. It can pay to translate in two different directions at
once. In a parent $(h,i,j,0)$ the coordinate $i$ costs one unit of
total degree and shifts the lower weight limit by two. The coordinate
$j$ costs two units of total degree and shifts that limit by one.
Their sum also controls the last exponent. A single choice based on
total degree alone can waste much of the available support.

Here are the exact counts used in the proof. Take all subtractions of
exponents and bounds in the natural numbers. At grade $t$ and displacement
$z$ put $L=W-z$, $c=W+m-(z+t)$. Let $P(t,u)$ count pairs $a,b\ge0$ with
$a+b\le t$ and $a+2b<u$. Define $F(t,l,u,q)$ by imposing
$l\le a+2b<u$ and $b<q$ in that triangle. For $l\le u$, translating
$b$ down by $q$ on the omitted part gives

    F(t,l,u,q) = P(t,u) − P(t,l)
                 − [q ≤ t] (P(t−q,u−2q) − P(t−q,l−2q)).

The [rank calculation](../../../ArkLib/Research/ProximityGap/Frontier/Cubic18Cost.lean)
uses this bijection twice. In a grade with cap $W-2b$ the whole column
count is $C=F(t,L,W+1,e+1)$. Put $d=h+i+2j$. For $0<d\le t$,
$d+i\le W$ and $i+j\le e$, the parent price is

    C + P(t−d,c−d) − F(t−d,L−(2i+j),W+1−(d+i),e+1−(i+j)).

To verify the final term, the translated cap for every intermediate
$0\le s\le j$ reads
$a+2(j-s)+h\le W-2(b+i+s)$. The upper band constraint gives
$a+2b+2i+2j+h\le W$. This ensures the subtraction is exact and proves
all intermediate constraints together. The remaining inequalities
are the degree, lower band and last exponent constraints displayed
in $F$. Conversely the residual predicate contains all four.
`residual_eq` proves equality with the actual residual set.
`block_cost` takes the cheaper of the parent and the chosen cover.

## From local counts to recovery

The following parameters are multiplicity $m$, index bound $W$, last
exponent bound $e$, last grade $v$, scalar plus jet height $H$, first
trimmed grade $T$ and rounded price parameter $R=\lceil kn/A\rceil$.

| Rate | $m$ | $W$ | $e$ | $v$ | $H$ | $T$ | $R$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 149 | 66 | 31 | 203 | 9172 | 180 | 785498615 |
| 1/4 | 137 | 86 | 42 | 250 | 10556 | 251 | 587242018 |
| 1/8 | 131 | 100 | 45 | 320 | 14354 | 321 | 438305010 |
| 1/16 | 125 | 116 | 48 | 412 | 19795 | 413 | 325628267 |

Below $T$ compare pure rows, pure columns and a cut $(0,q)$, where
$q=c-(2z+2)$. Try the parent above when the guards hold, with

    h = c − (2e+2)
    i = max(q, (c+2L+h−(2t+1)) / 3)
    j = 2c − (W+z+2).

Division rounds down. Only half rate reaches $T$. There the exponent
cap becomes $66-2b-(\lfloor(t-178)/2\rfloor-b)$, again with natural
subtraction inside the parentheses. Use no parent in those grades,
and cut at $t+1$ for $t+2z<184$ and at $\max(q,12-z)$ otherwise.
The caps decrease with grade, so a column contributing to an earlier
row still lies inside that row's support. The
[index proof](../../../ArkLib/Research/ProximityGap/Frontier/Cubic18Index.lean)
retains this support through the kernel construction and proves
the index bound required by the one-cubic recovery theorem.

For $D=k-1$, grade $t$ and exponents $a,b$ of the two positive jets,
there are $mA-Dt+a+2b$ possible location exponents. The guard $Dv\le mA$
keeps the count exact. Both the source count and the per-site rank
have scalar multiplier $H+1-t$. The four certificates evaluate the
sums in the Lean kernel. The surplus is the source minus $n$ times
the rank bound at one site.

| Certificate | Source | Rank per site | Surplus |
|---|---:|---:|---:|
| [Half](../../../ArkLib/Research/ProximityGap/Frontier/Cubic18Half.lean) | 82838522458227360325 | 77149385932 | 87121740357 |
| [Quarter](../../../ArkLib/Research/ProximityGap/Frontier/Cubic18Quarter.lean) | 118259132394066750857 | 110137399625 | 30102334857 |
| [Eighth](../../../ArkLib/Research/ProximityGap/Frontier/Cubic18Eighth.lean) | 182132767065163461668 | 169624357168 | 404767667236 |
| [Sixteenth](../../../ArkLib/Research/ProximityGap/Frontier/Cubic18Sixteenth.lean) | 281371174612961305705 | 262047326157 | 650821215337 |

A positive surplus produces a nonzero interpolation certificate.
Each rate file also proves the escape condition, the support region
condition and the payment bound for `line_onecubic`. The latter
charges the cubic term once over the top stages. Thus at most
$\lfloor P_{\rm BLS}/2^{128}\rfloor$ scalars can fail exact recovery.
Dividing by $p$ and applying interleaving invariance proves safety.
This argument does not determine the first failing count.
