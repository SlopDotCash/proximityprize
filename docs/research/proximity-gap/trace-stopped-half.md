# Two more stops after trace reconstruction

Keep the hypotheses and notation of [trace reconstruction](trace-half.md).
At **723,235,525 agreements** the list is at most the budget. Thus
**350,506,299 errors are safe** and first list failure is at least
**350,506,300**, gaining 925 further errors for every positive width
on any injective grid over a prime field of order at least the BLS scalar
prime. This is a written bound with [exact checks](../../../scripts/probes/fourth_order_lists/trace_stopped_half.py).

Use the trace schedule at the new $A$, with the following changes.

* Take $U=5000000$ in the tight-word tests throughout. The trace
  reserve is now $10556483271/1250>0$; the same five partitions
  use the trace and the others use the previous dual tests.
* For Light, $(4,12,1,12)$, raise the order from 1100 to 1102
  with the same jet caps, using slope $9/26$. The normalized
  floor is 1150. The auxiliary degrees for the population charge
  are unchanged.
* For Adaptive, $(15,8,2,45)$, in the stopped comparison change
  the excess threshold to $150000000$ and slope to $5/8$.
  The terminal minimum has floor 17360.
* Use the [stopped argument](stopped-half.md#three-stopped-comparisons)
  on two more cells, as follows. Keep the same notation $J,E,V,K$
  and the same normalized margins as there. In both cases the lower
  and upper grade of the terminal test coincide. Use $V=1/10000$,
  $K=150000000$, $J=179200$ and centre $h=H$.

For $(21,7,1,63)$ take High. Use $E=20000000$ with slope $3/8$
for the large-excess test and the default slope $1/3$ for the others.
Grade at least 64 passes directly. In order of large excess, higher
grade, weighted, terminal, the normalized floors are
$702,578,25379,308400$. The limiting contact is 15. This applies
to the whole remaining product. If the actual degree exceeds 21
then excess is already at least $D>E$.

For $(10,9,1,36)$ keep the original marked comparison for excess
below $e_0=965000000$. Use the second support of
[the shift schedule](shift-half.md) for its large-excess comparison,
now stopped. This is the branch with **known** grade at least 36
and excess at least $e_0$. Put $E=50000000$. Test excess at least
$e_0+E$ with slope $20/9$. Use slope $15/7$ and excess lower
bound $e_0$ throughout the other comparisons in this branch,
including the grade-at-least-37 test. For the terminal test set
$$
        B=10D-9+\gamma+e_0,\qquad H=B/A,\qquad
        e=\Delta+9-10D-e_0\in[0,E].
$$
Indeed $B+e=\Delta+\gamma$ gives exactly the same contact bound and
the same cutoff $mA-J(B+e)+W_1$ as in the stopped proof. The
remaining grade cap is $C-36J$ for **both** the source and local rank
counts since the actual grade is now 36. Neither the convexity bound
nor the summed site inequality requires the grade to equal three
times the degree. They use the exact grade decrement and
$C-36J\ge3(v-10J)$, checked in the verifier. The first $J$ width
losses have $D(15/7)\le\gamma+e_0$. The same four floors are
$2247,636,26526,51205$, limiting contact nine. The marked test on
the original support has floor 1080.

The remaining deletion and population checks are unchanged with all
parameters evaluated at the new agreement count. The largest rounded
charge is $153456709937632970539668365577484027942$. This is strictly
below the minimum budget. As before the scalar decision implies the
claim for every positive width.

    python3 -B scripts/probes/fourth_order_lists/trace_stopped_half.py
