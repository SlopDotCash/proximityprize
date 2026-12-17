# An absolute exceptional-set bound extends both width comparisons

Let $n=2^{30}$, let $k$ be the indicated rate times $n$, and let $F$
be a finite field of characteristic at least $k$. Take **any injection**
of $n$ points into $F$. Define

$$
B=\lfloor P_{\rm BLS}/2^{128}\rfloor
=154095187621958656428822154526901524485.
$$

For $|F|>B$, the following two equalities hold at every positive finite
interleaving width. Each entry is an inclusive error count.

| Rate | Any generator preserves its error | Full list maximum equals the scalar one |
|---|---:|---:|
| 1/2 | 334,447,656 | 435,659,284 |
| 1/4 | 576,430,941 | 690,868,655 |
| 1/8 | 739,320,306 | 839,422,201 |
| 1/16 | 847,967,370 | 927,300,165 |

The [third-order estimate](third-graded-bridge.md) separately extends
the half-rate entries to **344,548,885** and **440,709,899** on fields
of characteristic at least the dimension and order above
$176050406148209811637536270370096070653843242300121251$.

The hypotheses of the table include both named primes and every prime at least
$2^{127}$. They allow extensions whose characteristic is much smaller
than this order threshold. No upper bound on the field order or
smoothness assumption is used.

## Proof

The [cover theorem](positive-jet-covers.md) bounds the number of
exceptional scalars of every received pair by $B$. At the first radius
$L$ in each row, the normalized affine-line error is therefore at most
$B/|F|$. Since $B<|F|$, at least one scalar works simultaneously for
all agreement witnesses of that pair.

The [arbitrary-generator theorem](operational-generator-lossless.md)
uses this strict inequality to preserve each generator's own error
through $L$. A generator may have more seeds than field elements.
Its error can exceed the affine-line error.

Independently, put $D=n-k+1$ and $E=\lfloor(D+L)/2\rfloor$. In all four
rows $E<D$. Suppose a fold collapses two different codeword pairs
in the ball of radius $E$. Their two agreement sets intersect in at
most $n-D$ positions by distance, so their union misses at most
$2E-D\le L$ positions. The folded word fits on this union. A good
scalar forces a joint explanation on the union, which agrees with
each original pair on at least $n-E>n-D$ sites. This makes them equal,
a contradiction. The [full-list projection theorem](../../../ArkLib/Research/ProximityGap/Frontier/McaListProjection.lean)
iterates this argument across rows. The reverse inequality repeats
a scalar centre and its list. This proves the second column of
comparisons even when the common maximum exceeds the prize budget.

## What the count says about security

For any $b$ with $B\,2^b\le |F|$, the same proof bounds the affine-line
error through $L$ by $2^{-b}$. At the two named primes $p_1,p_2$,

$$
B2^{31}\le p_1<B2^{32},\qquad B2^{32}\le p_2<B2^{33}.
$$

Thus the count alone gives 31 and 32 bits respectively. The width
comparisons at these radii require only a strict bound below one.
The separate 128-bit security results for the two benchmark primes
remain as in the [review](full-prize-review.md).

[FieldSizeProjection.lean](../../../ArkLib/Research/ProximityGap/Frontier/FieldSizeProjection.lean)
checks the count-to-probability step, both comparisons, the four
integer ranges and the order inequalities. Its axiom reports use only
`propext`, `Classical.choice` and `Quot.sound`.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.OperationalGeneratorProduction
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FieldSizeProjection.lean
```
