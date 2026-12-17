# The rigidity threshold below the norm band is the first-moment (counting) bound

Lane 02 (norm-band, Step B). This note reports a certified computational determination of the
exact threshold for the Step-B rigidity object, and the consequence that the current proved norm
band (AM-GM) is loose by a factor that grows like `log m`. Evidence labels: [L] Lean, [P] written
proof, [C] exact/certified computation, [H] heuristic. **Nothing here proves a prize statement.**
The rigidity statement below is confirmed as a conjecture with an explicit constant and certified
small-instance data; it is not proved at production length.

## The object

`n = 2^nu`, `m = n/2 = phi(n)`, `Z[zeta_n] = Z[X]/(X^m + 1)`. `p` prime, `p == 1 (mod n)`, `g` of
order `n` in `F_p`. For odd `j` the ideal `P_j = (p, zeta - g^j)` is a degree-one prime above `p`,
and `A = sum_{i<m} a_i zeta^i` lies in `P_j` iff `A(g^j) == 0 (mod p)`. With

```
a_r = prod_{odd j, 1<=j<=r} P_j ,   z = #{odd j <= r} = ceil(r/2) ,
L_r = { a in Z^m : sum_i a_i g^{j i} == 0 (mod p), all odd j <= r } ,
```

`L_r` is a q-ary lattice with `det = p^z` (the `z` evaluation constraints are independent mod `p`
at every prime tested). **Step B asks for the least `r` (equivalently the least `z`) such that
`a_r` contains no nonzero vector with coefficients in `{-W,..,W}`** — i.e. `L_r` has no nonzero
vector of `ell_infinity <= W`. The grand-challenge note states this for `W = 2`; the folded
indicator-difference form of `low-degree-center-list-rigidity.md` is `W = 1`.

Write the threshold in the normalized variable `T = (z*/m) * log2 p` (note `z/m = r/n`). Two
classical bounds:

- **AM-GM / norm (current proved band).** Any nonzero `a in L_r` has
  `prod_t |A(zeta_t)|^2 = |N(A)|^2 >= p^{2z}` and, by AM-GM over the `m` embeddings,
  `prod_t |A(zeta_t)|^2 <= (||a||_2^2)^m`. Hence `||a||_2^2 >= p^{2z/m}`. A `{-W,..,W}` vector has
  `||a||_2^2 <= W^2 m`, so `a_r` is rigid once `p^{2z/m} > W^2 m`, i.e.

  ```
  T_AMGM = log2(W^2 m) / 2 = (log2 m)/2 + log2 W .
  ```

  This is exactly the Hadamard bound on the negacyclic multiplication determinant used in
  `DyadicFoldedNorm.lean` / `low-degree-center-list-rigidity.md`. It is the wall this lane attacks.
  It **grows with `m`**.

- **First moment (counting).** There are `(2W+1)^m` vectors in `{-W,..,W}^m` and `p^z` residue
  tuples, so the expected number of nonzero solutions is about `(2W+1)^m / p^z`. This drops below
  `1` when

  ```
  T_fm = log2(2W+1) ,     z_fm = m * log2(2W+1) / log2 p .
  ```

  `T_fm` is an **absolute constant**, independent of `m`.

The unproved band is `T_fm < T < T_AMGM`, of multiplicative width `~ (log2 m)/(2 log2(2W+1))`.

## Relation to the concurrent generalized-Fermat result (lane 15)

[digit-rigidity-generalized-fermat.md](digit-rigidity-generalized-fermat.md) (committed the same
day) **proves** [P], by a carry argument in base `g` and with no use of norm size, that at a
generalized Fermat prime `p = g^m + 1` the threshold is an absolute constant: a `{-2,..,2}` vector
in `z` conjugate primes is excluded once `z >= 2` (for `g = 2`) or `z >= 1` (for `g >= 3`), for
every `m`. That is the rigorous confirmation that the `log m` factor in the AM-GM band is spurious
— at those special primes, where each prime `P_j` is the principal ideal `(X^u - g)` with a short
generator. Its exact counts also observe the first-moment agreement at general primes (e.g.
`m=16, p=65089, z=1, c=2`: count 2,343,680 vs first moment 2,344,000), and its Proposition 5
(dual certificate) shows that the known proof methods — norm size and the dual short vector — only
reach down to the norm band `|J| log p > m log n` at a general prime, so they do not move the wall.

This note is complementary and was obtained independently by a different method (certified lattice
SVP rather than meet-in-the-middle counting). Its additions are: (i) the **systematic scaling law**
`z* = round(z_fm)` over a 384-case grid in `(m, p, W)`, showing the threshold is flat in `m` while
AM-GM grows, i.e. quantifying the looseness across the whole band rather than at point samples;
(ii) the negacyclic **BCH weight floor** at general primes (a `>= z+1` Hamming-weight bound,
distinct from the stronger `ell_infinity` carry bound available only at Fermat primes); (iii) the
translation to the prize window. The shared conclusion — the true threshold is the first-moment
line and no current method reaches it below the norm band except at generalized Fermat primes — is
stated in both notes.

## Result [C]: the true threshold is the first moment, not AM-GM

A certified SVP probe (`scripts/probes/probe_norm_band_svp.py`) builds the exact integer basis of
`L_r`, BKZ-reduces it, and exhaustively enumerates every lattice vector with `ell_2^2 <= W^2 m`
(the maximum an `ell_infinity <= W` vector can have). Enumeration within that radius is exact and
exhaustive, so the "rigid" verdict (no nonzero `ell_infinity <= W` vector) is a certificate, not a
heuristic. The verdict was cross-checked against brute force over `{-W,..,W}^m` at `m = 8`
(`scripts/probes/probe_norm_band_bruteforce.py`): agreement in every case (e.g. `z* = 2` at
`n = 16, p = 257`).

Sweeping `m in {8, 16, 32}`, prime sizes `2^8..2^64`, four primes each, `W in {1, 2}` (384 cases):

| | finding |
|---|---|
| `|z* - z_fm| <= 1` | **384 / 384** cases |
| `z*` vs nearest integer to `z_fm` | equal, or off by one; no case approaches `z_amgm` |
| mean `T*` at `z* >= 4`, `W = 1` | **1.62** (target `log2 3 = 1.585`; AM-GM would give 2.0 at m=16, 2.5 at m=32) |
| mean `T*` at `z* >= 4`, `W = 2` | **2.39** (target `log2 5 = 2.322`; AM-GM would give 3.0 at m=16, 3.5 at m=32) |
| drift of mean `T*` with `m` (`W=2`) | m=16: 2.45, m=32: 2.43 — **flat**, while `T_AMGM` rises 3.0 -> 3.5 |

Representative `W = 2` line (first prime of each size):

```
 m   bits   z*   z_fm   z_amgm       m   bits   z*   z_fm   z_amgm
 32    8     9    9.28    14          32   16     5    4.64    7
 32   10     7    7.31    12          32   20     4    3.72    6
 32   12     6    6.16    10          32   24     3    3.10    5
```

`z*` sits at `round(z_fm)` and is `~1.5x` below `z_amgm`, the gap widening with `m` exactly as
`T_AMGM - T_fm = (log2 m)/2 - log2 W - log2(2W+1)/1` predicts. The small-`m` (m=8) rows cannot
separate the two bounds because the integer floor `z >= 1` dominates there; the separation is
clean and growing at m=16 and m=32.

A small, bounded positive offset (`T* - log2(2W+1)` about `0.05-0.07`) is visible and expected:
one needs the expected count to fall a little below 1, and the `a = -a'` symmetry halves the
candidate count. The offset does not grow with `m`.

### Robustness of the floor across primes (is there a dangerous surplus?)

Generalized Fermat primes are **deficit** outliers (fewer short vectors, more rigid). The
security-relevant tail is the opposite: a prime at which `a_r` has a **surplus** of short vectors,
so that structured rigidity fails earlier than the counting line and the list floor drops. A
sweep of the exact threshold `z*` (least `z` with no nonzero `{-2,..,2}` vector, by exact
meet-in-the-middle counting) over **840 primes** `p == 1 (mod 32)` at `m = 16`, in seven size
ranges `2^12 .. 2^24` (120 primes each), gives (`scripts/probes/probe_norm_band_zstar_dist.py`,
data `norm_band_zstar_dist.txt`):

```
z* - round(z_fm):   -1: 0    0: 721    +1: 119    >=+2: 0      (840 primes)
```

**Zero anomalies.** `z*` is always `round(z_fm)` or `round(z_fm)+1`, never below and never two or
more above. So no prime in the sweep — including near-Fermat forms — has the list floor shifted:
monomial-centre rigidity never fails more than one granular step from the counting bound, and is
always at least as rigid as the bound predicts (the one-sided `+0/+1`, never `-1`, is the small
positive offset again). The surplus probe `probe_norm_band_surplus.py` confirms the count ratio to
first moment stays in `[0.75, 1.32]` with mean `0.993` over primes of a fixed size; the extreme
single-prime surpluses (ratio up to ~1.3 in the count at a fixed `z`) are far too small to move the
integer threshold `z*`. The floor is robust.

### Interpretation

The structured ideal lattice `L_r` of `z` **consecutive** conjugate primes has no short
`ell_infinity` vector beyond what uniform counting predicts: it is "random-like" for this problem.
Equivalently, the AM-GM/Hadamard bound is loose precisely by its flatness defect — Hadamard is
tight only for an orthogonal (flat-spectrum / perfect-autocorrelation) vector, which a bounded
integer vector in `z` consecutive primes is not — and the true loss is the full `sqrt m`-type
factor, here `(log2 m)/2` in the exponent.

The referee verdict of `surveys/2026-11-28-transfer-wall-verdict.md` ("no single-element size
argument can work, by pigeonhole of `2^{m}` candidates against `p^2` residue classes") concerns
pencils unramified at `0, infinity`, which force conditions at only **two** primes. Consecutive
power sums are different: they put one small element in `z = Theta(r)` consecutive primes, so the
candidate/condition balance is `(2W+1)^m` against `p^z`, and the pigeonhole crossover is the
first-moment line `T_fm`, not a constant. This is the structural gap the brief flagged, and the
data confirms the balance is exactly first-moment.

## A provable companion [P]: the negacyclic BCH weight floor

The reduction of `L_r` mod `p` is the negacyclic code `C` of length `m` over `F_p` with zeros
`g, g^3, ..., g^{2z-1}`. These are `z` elements of the arithmetic progression of odd powers, so
`C` is a negacyclic BCH code of designed distance `z + 1`:

**Proposition [P].** Every nonzero `a in L_r` with `a != 0 (mod p)` has Hamming weight `>= z + 1`.

*Proof.* The `z x m` check matrix has rows `(g^{(2t-1) i})_{i<m}`, `t = 1..z`. For columns
`i_1 < ... < i_z`, column `i_l` equals `g^{-i_l} * ((g^{2 i_l})^1, ..., (g^{2 i_l})^z)^T`, so the
`z x z` minor is `prod_l g^{i_l}` times a Vandermonde in `x_l = g^{2 i_l}`. Since `g^2` has order
`m`, the `x_l` are distinct and the Vandermonde is nonzero. Every `z` columns are independent, so
the minimum distance is `>= z + 1`. ∎ (Verified exactly, and shown tight — a weight-`(z+1)`
codeword exists — by `probe_norm_band_svp.py --check-bch` / `probe_norm_band_bruteforce.py`.)

This is a correct, previously unrecorded structural fact (the campaign had no negacyclic / BCH /
Roos / Hartmann-Tzeng entry). **It does not by itself beat AM-GM for the existence question:** the
floor permits a weight-`(z+1)` vector with entries `+-1` (`ell_2^2 = z+1`, `ell_infinity = 1`),
and indeed minimum-weight codewords exist over `F_p`. What rules out the small-coefficient lift is
the counting balance above, not the weight. The weight floor is recorded so the BCH route is not
retried as a rigidity argument. (At generalized Fermat primes lane 15's carry lemma gives the
strictly stronger `ell_infinity >= z+1` for `g = 2`; the BCH bound here is the `ell_0` shadow that
survives at a general prime, where no short principal generator is available.)

## Consequence for the prize window (translating to `r/n`)

If the first-moment law holds at production length — a conjecture, not proved — then for monomial /
rational centres the exact (characteristic-0) list persists down to

```
r/n  >  log2(2W+1) / log2 p   (+ o(1)) ,
```

against the current proved norm band `r/n > log2(2n) / (2 log2 p)`. At `n = 2^30`:

| `p` | proved band (AM-GM) | conjectured true threshold (first moment) |
|---|---|---|
| `2^158` | `r/n > 0.098` | `r/n > 0.0100` (`W=1`) ... `0.0147` (`W=2`) |
| `2^256` | `r/n > 0.0605` | `r/n > 0.0062` (`W=1`) ... `0.0091` (`W=2`) |

i.e. a factor `~7-10` improvement, and it is **tight**: below the first-moment line the forbidden
vectors provably exist (the probe finds them), so no argument pushes rigidity lower. The sponsor
regime attack threshold `r/n = 2/256` (`T = 2.0`) lies inside `[log2 3, log2 5] / log2 p`, i.e.
essentially **at** the true structured-rigidity boundary. For structured (monomial/rational)
centres the list ceiling and floor therefore meet at the counting bound, as the brief anticipated.

## What a proof needs, and what it does not

A proof of rigidity at `T = log2(2W+1) + eps` is exactly a "no first-moment-anomalous short
`ell_infinity` vector in the consecutive-prime ideal lattice `L_r`" statement. The data says the
lattice is random-like, so the statement is believable; it is in the same hardness class as the
analytic walls `W1 / W7` (no unexpected small relation among `~r` reductions of cyclotomic
integers modulo one fixed prime), now with the BCH structure that defeats the two-prime pigeonhole
obstruction. Dead for this purpose: AM-GM / Hadamard / Minkowski single-norm size (loose by
`(log2 m)/2`); the negacyclic BCH weight floor alone (permits `+-1` minimum-weight words);
Mason-Stothers / abc on the two-divisor form (vacuous — gives `r <= n - 2`; consistent with the
record's C19).

Probes and data: `scripts/probes/probe_norm_band_svp.py`,
`scripts/probes/probe_norm_band_bruteforce.py`, `scripts/probes/norm_band_sweep.tsv`,
`scripts/probes/probe_norm_band_surplus.py`, `scripts/probes/probe_norm_band_zstar_dist.py`,
`scripts/probes/norm_band_zstar_dist.txt`.
