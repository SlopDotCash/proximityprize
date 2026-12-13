# Half-rate safety at 722,800,000 agreements

On every injective grid of size $n=2^{30}$ over a prime field of
size $p\ge P_{\rm BLS}$, with dimension $k=2^{29}$, one centre
and any positive interleaving width, at most $\lfloor p/2^{128}\rfloor$
distinct messages lie within **350,941,824 errors**.
Thus the first failing radius is at least **350,941,825**, a gain
of 200,000 over the [723-million proof](combined-below-half.md).
This is a written proof with exact arithmetic checks. It leaves the
first failing radius undetermined and the full formalization open.

## How to use a stronger result on one class of equations

The main interpolation proof leaves a short list of possible
equations but places no simple bound on the number of solutions
of one equation. We can count those solutions at a weaker agreement
requirement if that makes the argument easier to reuse. In particular
a word with 722,800,000 hits has a subset of 722,000,000 hits.
The counts used on the subset must either have their own lower
contact proof or work without one. Restrictions on the original
marking need not hold on the subset.

This distinction leaves just five degrees where the new agreement
count matters in the terminal comparison, all linear in the last
jet variable and of derivative weight eight. There we keep the
individual local contact in both rank estimates, including the
multiplier rank. The budgets on the other equations follow from
the weaker agreement requirement alone.

## Proof

Suppose the list overflows. By [primary interpolation of multiplicity 35](primary-7228.md)
including the scalar packing, outside population, split-factor
and quadratic calculations, one irreducible fourth-order equation
must carry at least
$$
 151193809559160462672404024305490001058
$$
distinct regular trajectories with the required hits. The following
table lists the 61 remaining possibilities by last degree $q$,
derivative weight $w$ and total degree $d$. The last column includes
all exceptional roots on the equation. It is a maximum over the
indicated degrees.

| $q$ | $w$ | $d$ | Proof | Regular solutions at most |
|---:|---:|---|---|---:|
| 1 | 8 | 17 | [Eight intervals](seventeen-ranges.md) | 10673717648212172873668208086846590 |
| 1 | 8 | 18–20 | [Newton polygons](eight-ranges.md) | 1191659135893973402112824238272426642 |
| 1 | 8 | 21–25 | [Signed comparisons](eight-middle.md) | 215783627440885858516174893062186666 |
| 1 | 9 | 11–22 | [Weight nine](nine-ranges.md) | 7092903367614428862392379541584281619 |
| 1 | 10 | 8–18 | [Weight ten](ten-ranges.md) | 24670657103696676310805311486051479 |
| 1 | 11 | 7–12 | [Higher weights](higher-weights.md) | 885192094753080833799693257555312649 |
| 2 | 9 | 11–22 | [Weight nine](nine-ranges.md) | 14185806735228857724784759083168563219 |
| 2 | 10 | 10–17 | [Weight ten](ten-ranges.md) | 131933751568319097314123167309781398 |
| 2 | 11 | 9–11 | [Higher weights](higher-weights.md) | 590128063168720555866462171703541768 |

Each bound is strictly smaller than the required population.
In particular the terminal maximum plus the earlier charge is
$17087184798027051481202889304580086647$. Including the isolated
and split alternatives of the primary proof, the largest ceiling is
$146295311703084195092761508219863815351$. This leaves a margin of
$7799875918874461336060646307037709134$ below the minimum budget.
The contradiction proves safety through $n-722800000$ errors.

## Arithmetic

The [combined verifier](../../../scripts/probes/fourth_order_lists/combined_7228.py)
checks the equality of the case sets and the population calculations.
The second command additionally runs the supporting verifiers,
including the local moment inequalities. Keep assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/combined_7228.py
    python3 -B scripts/probes/fourth_order_lists/combined_7228.py --full
