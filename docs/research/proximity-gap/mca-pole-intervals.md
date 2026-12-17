# Half-rate MCA failure as the field size varies

For $2^{254}\le q<2^{256}$ the [signed pattern
construction](mca-pole.md) gives a field-dependent threshold across
the entire range. This works for every field with a smooth coset of
length $2^{30}$, at half rate, positive width and tolerance $2^{-128}$.
The [integer calculation](../../../scripts/probes/probe_mca_pole_intervals.py)
gives 159 nonempty intervals for this construction. The actual first
failure can be smaller. In particular the [pole derivative](mca-pole-derivative.md)
gives a stronger result at BLS itself.

For $20\le g\le178$, let $s=\lfloor2^{21}/g\rfloor$.
Take the largest $s$ pattern counts in each of the two families
$(7,7)$ and $(7,8)$ of the cited construction. Use all patterns of
unweighted absolute difference at most five as candidates. Let $M_g$
be the larger sum divided by 256, rounded up. One product and
positive-anchor class has at least $M_g$ masks. Each pattern
requires at most two negative-anchor values there, and $2sg\le2^{22}$.

Set $d=1+\lfloor64M_g/2^{128}\rfloor$ and
$$
 Q_g=\min(2^{256},(M_g-d+1)2^{128}).
$$
For $q<Q_g$, keep $K=B+d\le M_g$ masks with $B=\lfloor q/2^{128}\rfloor$.
For each $g$ the verifier checks at $B=2^{126}$ that
$$
 128\binom K2\le64M_g(B+d-1)<d(2^{128}B-256)\le d(q-256),
$$
and checks that the right affine function of $B$ in the strict
comparison has greater slope. Some evaluation therefore loses at
most $d-1$ labels. The cited construction supplies strictly more
than $B$ bad labels at **$520093697-g$ errors**. Use the largest
$g$ with $q<Q_g$. Among the two families the larger sum comes from
$(7,7)$ through $g=38$, then $(7,8)$ through $142$, then $(7,7)$
again. The cutoffs strictly decrease. Some examples use the
following sufficient field ranges, rounded down.

| $q/2^{256}$ strictly below | Gain $g$ | First failure at most |
|---:|---:|---:|
| 1 | 20 | 520093677 |
| .97259 | 21 | 520093676 |
| .62930 | 40 | 520093657 |
| .49801 | 60 | 520093637 |
| .44965 | 70 | 520093627 |
| .35631 | 100 | 520093597 |
| .28540 | 140 | 520093557 |
| .25033 | 178 | 520093519 |

~~~sh
python3 -B scripts/probes/probe_mca_pole_intervals.py
~~~
