# The two-channel velocity matrix can have full rank on split triples

For a degree-\(m\) split triple as in
[the velocity obstruction](quarter-static-velocities.md), define
\(\rho\) to be the smallest common degree bound for polynomials
\(S,b,c\), with \(S\ne0\), satisfying
\[
                  S v_A=b\text{ on }A=0,\qquad
                  S v_B=c\text{ on }B=0 .
\]
These equations include the possibility of common zeros at tested sites.
They are equivalent to a polynomial matrix connection of the same
degree. In particular \(\rho\) is unchanged by invertible constant
changes of the two rows when the two new selected fibers are full.
Counting \(3(q+1)\) unknowns against \(2m\) equations gives
\(\rho\le\lfloor 2m/3\rfloor\), because at degrees below \(m\)
a kernel vector with \(S=0\) is zero.

**This count can be sharp at production length and field.** Take the
[known three-head witness](quarter-three-heads-32-fibers.md#attainment)
on the first named prime, in its reduction to three cubic fibers on
\(\mu_{16}\). Their exponent sets are \((0,1,8),(2,9,10),(3,5,7)\).
For this cubic \(\rho=2\). The
[exact rank probe](../../../scripts/probes/probe_velocity_rank_barrier.py)
checks disjointness, the full third fiber and rank six at degree one.
For any pullback \(X\mapsto X^s\) from \(\mu_{16s}\), we have
\(\rho=2s\) at degree \(3s\). In particular at \(s=2^{26}\),
\(\rho=134217728\). Both the grid identity and all three simple
fibers hold at the exact production length and prime. The degree is
\(3n/16\), strictly below the first unresolved degree \(n/4-2\).

Indeed for any split triple and such a pullback, velocity values on
the inverse image of a root are constant at \(s\) times the old
value. Substitution gives the upper bound \(s\rho\). Conversely
decompose \(S,b,c\) by exponent modulo \(s\). At each old root
the equations hold at all \(s\) distinct lifts. After replacing
\(X^s\) by the old root they are polynomial identities of degree
below \(s\), so they hold on each residue separately. Any nonzero
component of \(S\) therefore gives an old solution at degree at most
\(\lfloor q/s\rfloor\), after dividing the right sides by \(s\).
This proves equality.

The probe also verifies maximal rank in the
[degree-seven example](quarter-split-wronskian-suborbits.md#necessity-of-the-large-characteristic-hypothesis)
on \(\mu_{32}\) over \(\mathbf F_{97}\), and on **both**
triangle pencils in each of the missing-edge and triple examples
over \(\mathbf F_{17}\) from the
[marked quartet controls](half-quartet-exceptional-ratios.md).
These latter examples have small characteristic. No production
impossibility follows. An improvement via a common kernel must
use more than mere splitting, and an argument from small hole count
alone must also account for the field.
