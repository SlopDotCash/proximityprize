# All-grid compression of difference-root sets

Consider any injective evaluation grid in a prime field of size at
least the BLS12-381 scalar prime and any positive interleaving width.
Use the same parameters as the [half-rate list result](content-reserve-half.md),
$A=722281590$, $D=2^{29}-1$, $n=2^{30}$. Write $Z(f,g)$ for the
set of grid sites where two different messages agree, whether or
not the received word agrees. For a fixed subset $S$ of $n/2$
sites and allowance $e$, let $E_S$ consist of unordered pairs with
$|Z(f,g)\setminus S|\le e$.

**For every $S$** we obtain $|E_S|\le10919n$ at $e=0$ and
$|E_S|\le237006n$ at $e=\lfloor n/200\rfloor$. No assumption
about the size of any member's root set is needed. In particular,
choose $S$ by extending the roots of any particular difference to
a half-grid. This bounds the concentration around **each** realized
difference, including those with more than $3n/8$ roots.

First, by the [adjacent-pair inequality](list-pair-projection.md), two edges sharing a vertex $f$ have union of their root sets
of size at least $3A-n-D=556232035$. Indeed their two other vertices
cannot hit at any of the hits of $f$ outside that union, and can
share at most $D$ hits. In our two cases
$n/2+2e<3A-n-D$. Thus $E_S$ is a matching. This argument applies
to arbitrary classes, including representatives selected one per
class.

Give sites inside $S$ order $r$ and those outside order $t<r$.
Choose one endpoint of each edge as follows. Both words have at
least $A$ hits. At most $n/2+e$ hits in total for the two words
lie outside $S$, counting a simultaneous hit twice. Thus at least
one endpoint has weighted hit count at least
$$
 T=rA-\lfloor(r-t)(n/2+e)/2\rfloor .
$$
All chosen endpoints are distinct by the matching claim. Each
also retains $A$ ordinary hits on the same received word.

Use [first-order interpolation](first-order-integral-families.md)
with columns $X^iY^jV^h$ where $j+h\le b$, $h\le v$ and
$i+Dj+(D-1)h<T$. At an order-$m$ site impose its usual translated
coefficient equations to order $m$. Their rank is at most
$$
 C(m,v)=\sum_{i=0}^{m-1}\sum_{j=0}^{i+v}
 \min(m-i,\min(i,j)-\max(0,j-v)+1).
$$
The table gives the actual column count less
$n(C(r,v)+C(t,v))/2$. Thus one nonzero interpolant works for all
chosen endpoints. On an endpoint $f$, substitution of $f,f'$ has
degree below $T$ and zeros with total multiplicity at least $T$.
It therefore vanishes identically.

| $e$ | $r,t,b,v$ | $T$ | $C(r,v),C(t,v)$ | Surplus |
|---:|---:|---:|---:|---:|
| 0 | 152,96,176,35 | 94754416144 | 337758,122046 | 14875928244 |
| 5368709 | 695,448,811,163 | 435019111857 | 31832564,11963390 | 115492156834 |

The [normalized curve count](first-order-normalized-curve.md)
only uses the weighted polynomial degree cutoff in its Taylor truncation
argument and the **ordinary** hit count in its incidence argument.
Take truncation length $T+1$ and apply the latter at $A$. The
characteristic exceeds $T+1$ and $2b^3+2$. The population cap is
$$
 2bv-v^2+b+D(4bv-2b-2v^2)+v(n-D)/(A-D).
$$
Rounding down gives **11724186965790** and **254483254504031**,
respectively. The checks in [the rank verifier](../../../scripts/probes/probe_list_root_cover.py) use
two different rank formulas and a separate lower bound on source
dimension. Run `python3 -B scripts/probes/probe_list_root_cover.py` from the repository root.

For a list with $X$ members, greedily choose a pair, extend its
root set to a half-grid, and delete all edges whose roots have
at most $e$ sites outside this half-grid. This yields at least
$\binom X2/254483254504031$ realized pairs with root sets separated
by more than $n/200$ sites in symmetric difference. If the pairs
are taken in decreasing order of root count, both one-sided
differences exceed $n/200$. This is a global necessary condition on
the list, with no assumed cover. The ambient number of such root
sets is still too large to derive a new unrestricted threshold by
this argument alone.

[Simultaneous separation](list-separated.md) instead extracts an entire
sublist on which **every** pair satisfies the directed separation tests.
