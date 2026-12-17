# Five and eight affine messages on thirty-two roots

Let $F$ be any field containing a primitive 32nd root of unity. Take
a nonzero coset of the order-32 subgroup and message dimension two,
so the rate is $1/16$. For every positive finite interleaving width,
counting joint agreements, the exact first failures are as follows.

| List budget | Last safe errors | First failure | Excluded supremum |
|---:|---:|---:|---:|
| 4 | 23 | **24** | $3/4$ |
| 5, 6, 7 | 24 | **25** | $25/32$ |

The maximum list at eight agreements is **exactly five**. At seven
agreements the construction gives at least eight. These results apply
in every characteristic admitting the subgroup.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PrizeSmallNext.lean)
proves both operational resolutions at tolerance $2^{-128}$ for
finite fields in the indicated budget ranges and the five-word maximum.
The [standalone checker](../../../scripts/probes/probe_pp26_smallnext.py)
verifies each support and four prime-field specializations.

The earlier [budget-three result](mu32-list-threshold-large-characteristic.md)
and [residue-degree specialization](mu32-residue-degree-list.md) give a
first failure of 23 in their respective regimes. Padding suitable
subsets of the [six-line construction on sixteen sites](../../../ArkLib/Research/ProximityGap/Frontier/ShortListExtension.lean)
also suffices for budgets four and five. The eight-line arrangement
below reaches budgets six and seven.

## The upper bound

Suppose $M$ distinct interleaved affine words each have at least $t$
joint agreements with a centre on 32 distinct sites. Mark exactly $t$
hits of each word. Write $c_x$ for the number of marks at $x$. Any
two distinct words share at most one marked site, since some row
of their difference is a nonzero polynomial of degree at most one.
Summing $c_x\le 1+\binom{c_x}2$ over sites gives
$$
 Mt=\sum_x c_x\le32+\sum_x\binom{c_x}2\le32+\binom M2. \tag{1}
$$
At $(M,t)=(5,9)$ this would require $45\le42$, and at $(6,8)$ it
would require $48\le47$. Thus nine agreements allow at most four
words and eight allow at most five. This argument works on any
injective 32-site domain.

## Constructing the lines

Normalize the domain to $x_j=z^j$ with $z$ primitive of order 32
and $j\in\mathbb Z/32$. For distinct exponents $e_i$ set
$a_i=z^{e_i}$ and $\ell_i(X)=a_i+X/a_i$. Then
$$
 \ell_i(X)-\ell_h(X)=(a_i-a_h)\left(1-\frac X{a_i a_h}\right).
 \tag{2}
$$
Each pair agrees at exactly one site, with index $e_i+e_h\bmod32$.
Three lines cannot meet at the same point. Fixing one parameter and
the product determines the other parameter uniquely.

For each occupied sum take the lexicographically first pair of line
indices with that sum and receive their common value. Use the remaining
sites to fill deficits one line at a time. The following tables list
the resulting agreement exponents, so they specify the entire centre.

### Five words at eight agreements

Take $(e_i)=(0,1,2,4,7)$. All ten pair sums are distinct. Every
line initially has four hits. Give each line four of the 22 unused
sites and give the final two to line zero.

| Line | Agreement exponents |
|---:|---|
| 0 | 0, 1, 2, 4, 7, 10, 12, 13, 30, 31 |
| 1 | 1, 3, 5, 8, 14, 15, 16, 17 |
| 2 | 2, 3, 6, 9, 18, 19, 20, 21 |
| 3 | 4, 5, 6, 11, 22, 23, 24, 25 |
| 4 | 7, 8, 9, 11, 26, 27, 28, 29 |

Thus five distinct words fit at 24 errors. Together with (1) this
gives the exact maximum at that radius.

### Eight words at seven agreements

Take $(e_i)=(0,1,2,4,7,13,17,25)$. The 28 pairs give 26 distinct
sums. The two repeated sums are $2+4\equiv13+25\equiv6$ and
$0+17=4+13=17$ modulo 32. Keep the pairs of line indices $(2,3)$
and $(0,6)$ respectively. Assign sites $12,16,22,23$ to lines
$3,5,5,7$ and give sites 28 and 31 to line zero.

| Line | Agreement exponents |
|---:|---|
| 0 | 1, 2, 4, 7, 13, 17, 25, 28, 31 |
| 1 | 1, 3, 5, 8, 14, 18, 26 |
| 2 | 2, 3, 6, 9, 15, 19, 27 |
| 3 | 4, 5, 6, 11, 12, 21, 29 |
| 4 | 0, 7, 8, 9, 11, 20, 24 |
| 5 | 13, 14, 15, 16, 20, 22, 30 |
| 6 | 10, 17, 18, 19, 21, 24, 30 |
| 7 | 0, 10, 23, 25, 26, 27, 29 |

Equation (2) certifies every overlap. Thus eight words fit at 25
errors while at most five fit at 24. For a coset $c\langle z\rangle$
replace each line by $\ell_i(X/c)$ and reindex the centre. Repeat
the same scalar data in every row. The upper proof already treats
arbitrary interleavings. Monotonicity of closed balls gives safety
at all smaller radii.

## Four concrete fields

At tolerance $2^{-128}$ set $p=(B\,2^{61}+c)2^{67}+1$ and
$z=a^{(p-1)/32}\bmod p$.

| $B$ | $c$ | $a$ | $p$ |
|---:|---:|---:|---|
| 4 | 33 | 3 | 1361129467683753858723438865186394472449 |
| 5 | 1 | 3 | 1701411834604692317464446989748517470209 |
| 6 | 545 | 3 | 2041694201525630861208051805964254314497 |
| 7 | 75 | 3 | 2381976568446569255311668696248108449793 |

For each row the checker confirms $v_2(p-1)=67$,
$a^{(p-1)/2}\equiv-1\bmod p$, $p<2^{134}$ and
$\lfloor p/2^{128}\rfloor=B$. For every prime divisor $r$ of $p$,
the order of $a\bmod r$ has 2-part exactly $2^{67}$. Thus
$r>2^{67}>\sqrt p$, ruling out a composite $p$. Also $z^{16}=-1$
and $z^{32}=1$. The checker evaluates every support on this subgroup
and its coset multiplied by seven.

## A separate check of the cubic centre

At the budget-five prime, specialize the [five cubics at dimension
four](pp26-small.md). The optional audit interpolates the unique
polynomial of degree below four through each of the
$\binom{32}4=35960$ four-subsets, deduplicates coefficient tuples and
evaluates all 32 sites. This includes every cubic with at least four
agreements and gives the following histogram.

| Agreements | Distinct cubics |
|---:|---:|
| 4 | 33,850 |
| 5 | 92 |
| 11 | 5 |

Indeed $33850\binom44+92\binom54+5\binom{11}4=35960$.
The five rich coefficient tuples are precisely the original five.
This particular centre supplies no sixth cubic at eleven agreements
in this field. The unrestricted cubic budget-five question remains open.

## Verification

```sh
python3 -B scripts/probes/probe_pp26_smallnext.py \
  --audit-cubic-center --certificate /tmp/smallnext-lines32.json
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/PrizeSmallNext.lean
```

Lean checks `five_lower`, `eight_lower`, `four_upper`, `five_upper`,
`exact_five`, `resolution_four` and `resolution_five_seven`. Their axiom
reports use only `propext`, `Classical.choice` and `Quot.sound`.
The four numerical prime certificates and the cubic audit use exact
integer computations outside Lean.
