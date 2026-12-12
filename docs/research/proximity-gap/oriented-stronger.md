# Tighter signature counts for both orientations

At half rate and length $2^{30}$ the [orientation argument](oriented-list.md)
allows an arbitrary score on the 125 possible sibling triples.
The following three choices improve its first-failure ceilings at
all positive widths on every smooth grid over the indicated finite fields.

| Field size | Assignments before doubling $N$ | Signature vectors $V$ | Extra hits | First failure at most |
|---|---:|---:|---:|---:|
| $q<2^{256}$ | 46014420222617220091686736315075566501888 | 403,506 | 5 | 524,287,996 |
| $q<2^{255}$ | 21878471549202104667215190029239056334848 | 80,658 | 26 | 524,287,975 |
| $q\le P_{\rm BLS}$ | 19777978495315661628144164300101093687296 | 56,646 | 37 | 524,287,964 |

For a triple $t$, let $f_t(X)$ count the pairs of admissible
14-bit masks giving that triple by total size. A signature vector
$(t_1,\ldots,t_9)$ contributes $[X^{129}]\prod_i f_{t_i}(X)$
assignments. Grouping identical polynomials makes it inexpensive
to rank the contributions and select scores favoring the heavy ones.
Splitting a group of identical polynomials across two scores also
allows a fraction of the tied vectors to fit. For example, the
second row has $26V=2097108$, only 44 below $2^{21}$.

The [tables](../../../ArkLib/Research/ProximityGap/Frontier/SiblingCensusStronger.lean)
use the following permitted score totals in order.

* $7,9,17,19,21,23,25,27,29,31,33,35$
* $5,7,11,13,15,17,19,21$
* $7,9,15,17,19,21,23,25,27,29$

In each case $2N>256\lfloor q/2^{128}\rfloor$. Thus a single
phase supplies too many locators and their remaining values occupy
at most $2V$ labels. As in the orientation argument, the last fibre
contributes at least $\lfloor 2^{21}/V\rfloor$ extra hits. Subtract
this number from $125\cdot 2^{22}+1$ to obtain the stated ceilings.

[OrientedListStronger](../../../ArkLib/Research/ProximityGap/Frontier/OrientedListStronger.lean)
applies the original transfer with these counts. The
[independent replay](../../../scripts/probes/sponsor_ceilings/oriented_stronger.py)
enumerates all masks and convolves histograms directly. It needs no
input from the score search. The larger [written pole family](pole-palette.md)
still gives smaller ceilings. The exact first failure remains open.
