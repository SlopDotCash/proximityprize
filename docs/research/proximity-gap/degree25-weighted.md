# A weighted actual-degree schedule for degree 25

Both actual-degree-25 residual triples are excluded at **722,281,590 joint
agreements**, 16,393 below their integrated endpoint 722,297,983. This uses the same
signed quotient and marked-hit proof as
[multigrade contact](multigrade-contact.md), now with a single `3t+2x`
cut and actual degree 25. The limiting row is q=2,
mu=88; the full schedule has 1,410 agreements of margin at 722,283,000.
The one-section charge is

    1535722101943589745504963184677355520 < R.

For the limiting row, rho=9469 and the chosen price is
437296883088397095183338. At A0=722281590 its constant surplus is

    S=13003614485436353953151131188,
    marking slope K=13100101650539934362532069516.

Thus `0<S<K`: this chosen comparison succeeds at A0 and fails at A0-1.
This predecessor failure is not a list-failure construction.

All 46 production-size rows pass at both exact cone specializations, with
146 direct support controls and 438 independent chart-matrix controls.
The verifier checks strict positivity at the common endpoint for every row.

Let H be the primitive irreducible factor supplied by residual synthesis,
with actual derivative weight 11, total jet degree 25 and last degree
q in {1,2}. Its actual grade `mu=max_H(3t+2x)` lies in 75 through 97.
For each q and mu use

    W=577460, V=980545, c=118635, b=907750,
    t<=V, weight<=W, last exponent<=c, 3t+2x<=Hcap.

Choose Hcap=3480000 for mu<=84, 3450000 for 85<=mu<=88, and 3420000
otherwise. The multiplier subtracts the actual tuple `(25,11,q,mu)`.
After computing source and multiplier counts Z and Y, choose

    rho=floor(99Y/(100(Z-Y))).

At contact g the source order is b-rho*g and the multiplier order is
b-(rho+1)*g. The verifier checks all 37 contacts, all 46 last-degree/grade
pairs, and both exact cone specializations. At fixed t this is just the
positive-slot cap `x<=floor((Hcap-3t)/2)`, so the triangular rank formula
applies with equality to both ranks.

Use the notation of the linked proof: `sigma=Y-rho(Z-Y)`,
`C(g)=R_M(b-rho*g)-R_M'(b-(rho+1)*g)`, and
`B=25D-11+A-D+4`. Every chosen price lambda lies in `[0,sigma]` and
is checked at all contacts. The resulting constant term has positive
marking slope and nonnegative coefficient of unrestricted height excess.
The polynomial support yields one proper section for the entire regular
population. Alternative grades are not charged together, and there are
no extra coefficient-root or mean exceptions.

The scope is `n=2^30`, `D=2^29-1`, all injective grids over primes at
least the BLS scalar prime, and positive finite packed width. These are
regular **joint LIST** trajectories from residual synthesis, including
its independent Taylor tails and characteristic hypotheses. The required
population is R=146759943553630590310599705471681762236. The proper-section
charge uses the actual support caps and the same conservative formula
as the multigrade note.

Reproduction uses only the standard library, the new reusable engine,
and its single in-tree exact cone dependency. All checks raise explicit
errors and remain active with Python optimization enabled:

    python3 -O -B scripts/probes/fourth_order_lists/degree25_weighted.py --report /tmp/degree25-weighted.json

The grade range, signed geometry, separant estimate, and regular population
bound are written proof inputs. This component alone is not an improved
whole-list endpoint, an MCA statement, or prize closure.
