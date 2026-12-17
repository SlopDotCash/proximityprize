# A retained quadratic at quarter rate

At $n=2^{30}$ and $k=2^{28}$, for every injective grid over a prime
field $p\ge P_{\rm BLS}$ and every positive width, at most
$\lfloor p/2^{128}\rfloor$ words agree with the same centre at
**474,344,126** or more sites. Thus **599,397,698** errors are safe,
giving a first-failure floor of **599,397,699**. This written
argument improves [the previous estimate](vertical-quarter.md) by
430 errors. It leaves the exact threshold open.

## When is it cheaper to keep an equation?

Interpolation has two uses for the graded degree of the equation.
In the quotient step, a high degree removes many possible monomials
from a cofactor. This saves constraints. In the last step, a low
degree bounds the number of trajectories. The difficulty is to make
these two ranges meet. A cap on $t+4x$, with $t$ the total degree in
jet variables and $x$ the degree in positive slots, also forces a
cap on $t+3x$ by integrality. Keeping both caps throughout the
Taylor graph construction is enough to count the low-degree case
directly. This avoids any hypothesis on the distribution of hits.

## Quotient tests

Set $A=474344126$, $D=k-1$ and $\gamma=A-D+4$. Use the scalar
packing and [previous schedule](vertical-quarter.md#interpolation-schedule)
through the fifteen ordinary Late tests, with this new $A$.
The primary, Early and Middle minimum margins are
$3576966465135005476094$, $4469750169685099158$ and
$174367828039701587501270$. The ordinary Late minimum is
$4961069796933247119426810089389410189729123875$ at $(9,13,3)$.

As before the only remaining product with total, weight and last
degrees at least $(23,11,2)$ has exactly those three degrees. Write
$\mu$ for the maximum of $t+4x$ in this product.

* If $\mu\ge41$, use the [graded quotient estimate](shifted-quarter.md#deletion-before-the-quadratic)
  with graded reduction 41, slope $23/30$ and
  $(m,W,v,c,C)=(24000000,23457299,42409669,3915180,115438928)$.
  Indeed $23D\le30\gamma$. The signed surplus minus loss is
  $42620455247188899659392471696542911276074$.
* If $\mu\le40$, retain the product and stop. It cannot dominate any
  of the three Final tests.

For every other product use [the three remaining deletions](vertical-quarter.md#the-three-remaining-deletions)
with the same supports as before. All direct and adaptive comparisons
are recomputed at $A$. No weight-eleven exceptional population needs
to be set aside. At $A-1$ the grade-41 comparison has margin
$-352932790709547956036585389675514109988710$. This only limits
the fixed calculation.

## Population

Use the [aggregate charges](tilted-quarter.md#accounting-for-all-trajectories)
with starting caps $(130,73,13),(64,23,5),(47,15,3),(18,13,2)$
and Late caps $(v,W)=(42410400,23457299)$. The 600 old terminal
triples still fit, even retaining the earlier reserve of
$10^{34}+13+8+14$. Their maximum ceiling is
$152960487768915419376087422991323383557$ at $(16,12,2)$.
All 84,660 cofactor checks apply unchanged to the enlarged set
of terminal triples since neither maximal total nor maximal weight
increases.

For the additional terminal triple $(23,11,2)$ the outside caps are
$(215,124)$. A deletion in Final would reduce last degree below two.
The other three stages allow aggregate deletions with caps
$(107,62),(41,12),(24,4)$. The separate ceilings are as follows.

| Charge | Ceiling |
|---|---:|
| Small components, singular and outside | 723652123524047323240183128362712195 |
| Early | 159494249663130995441731805308922880 |
| Middle | 2922685852162422980391691238203392 |
| Late | 760930711032754312538528227421644800 |
| Two linear factors | 8554197985433182725425093077175640384 |
| One irreducible quadratic | 152380803531576472732818167355728018375 |

The last two rows are alternatives. The regular solutions of a
split product belong to the union for its linear factors. Maximize
over all additive splits of $(23,11)$ with both weights at least
four and at most four times the corresponding total degrees.
In the irreducible case apply [the four-cap graph bound](four-cap-graph.md)
since $7(A-k)\ge n$. The Taylor graph counts regular solutions
only. Singular solutions were already covered in the first row.

Adding the larger alternative and allowing another $8+14$ coefficient
roots, the ceiling after summing the unrounded terms is
$154027803301648567787019002208059501664$. This leaves
$67384320310088641803152318842022821$ below the minimum budget.
The [verifier](../../../scripts/probes/fourth_order_lists/graph_quarter.py)
checks the schedule and arithmetic. Run both commands with assertions
enabled to include the independent lattice and boundary checks.

~~~sh
python3 -B scripts/probes/fourth_order_lists/four_cap_graph.py
python3 -B scripts/probes/fourth_order_lists/graph_quarter.py
~~~
