# Limit of the constant-seven mask count

For the [half-rate pole construction](mca-pole.md), suppose we keep
target seven on every path, take 131 ordinary positions, charge two
negative-anchor values per signed pattern and require
$256(2^{128}+256)$ masks before fixing the locator values. The greatest
gain certified by this test is **20**, even with arbitrary pattern
selection and no cost restriction.

Indeed, gain 21 permits at most $\lfloor 2^{21}/21\rfloor=99864$
patterns. The largest total number of masks on that many patterns is
$$
 84725112030084137860166271165155287784580 < 256\cdot 2^{128}.
$$
The [integer verifier](../../../scripts/probes/probe_mca_pole_limit.py)
first sorts the patterns of total absolute difference at most five.
The last included pattern has weight
$602279437541889320413763297373968384$.

To rule out higher costs, retain a coefficientwise upper bound for
every subtree depth, remaining path target and exact absolute cost.
The leaf table is unchanged. At a fork fix the signed difference and
the two child costs. Sum the products of the child bounds with the
usual nonnegative occupancy weights. Maximize each coefficient
separately over the choices at the fork. This gives an upper bound by
induction even when different coefficients use incompatible choices.
At the root keep the fork choices fixed while summing over the root
occupancy and extracting the size-131 coefficient.

Of the cost splits above five, only six exceed the cutoff under this
relaxation, up to root reflection. All have cost six. With the more
occupied child on the left, the triples of difference and child costs
are $(0,0,6),(0,2,4),(0,3,3),(1,0,5),(1,1,4),(1,2,3)$.
Direct enumeration within those classes gives maximum weight
$371426813833847172186566399503011840$, below the cutoff.
Run `python3 -B scripts/probes/probe_mca_pole_limit.py` to reproduce.

This limits a sufficient counting test. It leaves open different path
targets, a sharper analysis of actual anchor values or phase sizes, and
other MCA constructions.
