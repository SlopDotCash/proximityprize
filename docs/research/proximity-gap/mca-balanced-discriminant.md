# Balancing the two extreme site orders in the MCA determinant

At half rate and length $2^{30}$, on every injective grid over a prime
field of size at least the BLS12-381 scalar prime, the first failing
Grand MCA error count at tolerance $2^{-128}$ is at least **342,376,625**.
The increase is 16,400 over the
[separant discriminant argument](mca-separant-discriminant.md).
This written bound applies at every positive width. The
[two-chart proof](mca-local-charts.md) gives a stronger result.
Both methods use the same discriminant and their gains overlap.

Use the notation, factor assignments and determinant argument of that paper
with $A=731365200$. In §2 and §3 the discriminant controls the entire
grid. Its coefficient in the local comparison can therefore be chosen
to balance the small and large values of $g$, independently of the
number of marked hits. Two other changes keep the earlier comparisons
positive at this $A$.

* In §1 increase $W$ from 94 to 95 for Early, charging this same
  increase in §7. Keep all division corners and the other caps.
* In §5 use the discriminant for **all four** index-three degree-eight
  cases, with $\lambda=24,24,32,24$ in increasing order of the actual
  $t+x$ maximum. Use $.138$ in place of $.13$ in (8). All other
  signed comparisons still have $\lambda=0$.

For (4) in §6 take $C_*=734711000$ at $r=4,5,6$ and $C_*=A$ otherwise.
Keep the same chords in §3. The new $\eta_r$ for $r=0,\ldots,7$ are
$$
 (.20,.20,.20,.20,.1664,.1536,.1343,.138).
$$
In fact the minima of (5) for $r=4,5,6$ are respectively
$366922843/2204133000$, $22573211/146942200$, $24675929/183677750$.
The first is at the intersection $x=1/3$, the others at zero.
For $r=7$ the minimum is $101270377/731365200>.138$.
For (8) we need $.138$ at scale $A$ in every case.
Decreasing $C_*$ to $A$ only increases (5), and for $r=6$ the new
value at zero is $6D/A-17/4>.138$. Thus both uses of (4) hold.

The normalized floors in (8) are all at least 18,938.
All 148 comparisons (9) have positive margin, the minimum floor
being $344257917458739792563717876$, or 6 after normalization.
At $s=a=r=6$, $b=0$, the normalized floors at $g=0,10$ are 8 and 6.
These nearly equal values explain the choice of $C_*$.

The prefix payment is $32005625444037569338053116934857153086$.
Last removal costs at most $22311341978952603116739313389118124928$.
The remaining three final payments are unchanged. The prefix plus
the largest final payment is
$83082022733645620998242369721132427390$, strictly below
$154095187621958656428822154526901524485$. Thus $n-A=342376624$
errors are safe.

Run the [exact comparisons](../../../scripts/probes/probe_mca_balanced_discriminant.py)
and the [independent tensor and cost calculation](../../../scripts/probes/probe_mca_balanced_checks.py)
with assertions enabled. These calculations use the mathematical
arguments of the cited paper. The proof is not formalized end to end.

~~~sh
python3 -B scripts/probes/probe_mca_balanced_discriminant.py
python3 -B scripts/probes/probe_mca_balanced_checks.py
~~~

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaBalancedDiscriminant.lean)
checks the chord inequalities after clearing denominators and shows
that any of the four indicated payments gives the desired tolerance,
assuming the prefix and final payment bounds. The
[vertical tangent calculation](mca-vertical-tangent.md) provides a
different use of the discriminant, with a general two-block
Sylvester permutation lemma.
