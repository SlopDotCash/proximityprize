STATUS: IN PROGRESS

# Lane 24 — the rigidity band (ternary vectors with consecutive vanishing power sums)

Branch `claude/pp1216-l24-rigidity-band`. No bracket endpoint moved; none can move from this
lane (Section 1.4). Every statement below is about **centres of low interpolation degree**
(polynomial centres of degree at most the agreement count `t`, and the rational centres of
`low-degree-center-list-rigidity.md`), never about arbitrary received words.

Evidence labels: **[L]** kernel-checked Lean (axioms `propext`, `Classical.choice`,
`Quot.sound` only), **[C]** exact computation with a script in `scripts/probes/`, **[P]** written
argument in this report, **[H]** heuristic, **[T]** already in tree.

## 1. One statement (task 1)

### 1.1 Objects

`n = 2^a`, `h = n/2`, `p ≡ 1 (mod n)` prime, `g ∈ F_p` of order `n`. Index `μ_n` by
`j ↦ g^j`.

* **Window vector.** `b ∈ {-1,0,1}^n` with `Σ_j b_j g^{uj} = 0` for `u = 1, …, K`. For two
  list members of a centre of low interpolation degree, `b = 1_S − 1_{S'}` with `|S| = |S'| = t`
  and `K = t − k − deg B` (`B` the denominator; `B = 1` for polynomial centres): Newton's
  identities turn equal top locator coefficients into equal power sums (`SplitFiberNewton`,
  [T]).
* **Characteristic-zero type.** `b_j` depends only on `j mod M_K`, `M_K = n / 2^{⌊log₂ K⌋+1}`.
  Over `C` (Galois plus Lam–Leung for 2-powers) every window vector is of this type, and every
  vector of this type is a window vector in every field [T, `LamLeungTwoPow`; the second half
  is the geometric-sum identity].
* **Rigidity** `R(n, p, K)`: every window vector is of characteristic-zero type.
* **Folded (top-level) object.** `B_j = b_j − b_{j+h}` lies in
  `A_z = ∏_{i<z} (p, ζ − g^{2i+1}) ⊂ Z[ζ_n] = Z[x]/(x^h + 1)`, `z = ⌈K/2⌉`, with entries in
  `{−2..2}`. This is lane 17's folded vector and the in-tree Step B
  (`grand-challenge-theory.md` §7) object. `R(n,p,K)` follows if `A_{z_N}` has no nonzero
  `{−2..2}` element at every level `N = n/2^s` with `z_N = ⌈⌊K/2^s⌋/2⌉` (descent, [T]/[L]).
  Conversely a nonzero **ternary** `c ∈ A_z` gives a genuine counterexample to `R(n,p,2z)`:
  `b = (c, −c)` is `1_S − 1_{S'}` for disjoint equal-size `S, S'`, all power sums `1..2z` agree
  (odd ones by `c ∈ A_z`, even ones because `b` is antisymmetric), and an antisymmetric nonzero
  `b` is never of characteristic-zero type [P].

So the band question has one exact form: **for which `(z/h, p)` does `A_z` contain a nonzero
element with entries in `{−1,0,1}` (genuine accident) or `{−2..2}` (obstruction to the
proof)?** Since `A_{z+1} ⊂ A_z`, existence is monotone in `z`.

### 1.2 Regions at `n = 2^30` (`K/n = z/h`)

| Region | `p ≈ 2^158` (named fields) | `p ∈ [P_BLS, 2^256)` (sponsor) | Status |
|---|---|---|---|
| rigid, kernel-checked before this lane | `K ≥ n/8` (period 4), `p > (2n)^4` | same | [L] `LowDegreeCenterListRigidity.period_four` |
| rigid, kernel-checked by this lane | `K/n` above the norm edge, every level checked by `window_period` | `K ≥ n/16` gives period 8 for every `p > 2^248` | [L] `_S16L24WindowNormDescent` |
| norm edge `log₂(2n)/(2 log₂ p)` | 0.0981 | 0.0608 | [L] (general theorem), [T] analysis |
| **open band** | 0.0063 – 0.0981 | 0.0039 – 0.0608 | — |
| counting threshold for ternary accidents `log₂3 / log₂ p` | 0.0100 | 0.0062 | [H], confirmed at `n = 64, 128` [C] |
| accidents provably exist (pigeonhole on `t`-subsets, `t = n/2`): `K/n < H(t/n)/log₂ p` | 0.0063 | 0.0039 | [P], standard |

Lane 17's theorem (`ℓ₁(B) ≤ 2z ⇒ B = 0`, any characteristic `> 2z`) and the MDS/BCH bound
(`wt(c) ≥ z+1`) are minimum-distance statements: they exclude light accidents at every `p`,
but the window vectors of list members have weight of order `n`, far above `2z ≈ K`. They do
not enter the table.

### 1.3 What the brackets look like in this coordinate

`K/n` of the current list brackets (sponsor regime, `full-prize-review.md` table; centre
denominator 1):

| Rate | list floor (errors) | `K/n` there | list ceiling | `K/n` there | named-field ceiling `K/n` |
|---|---:|---:|---:|---:|---:|
| 1/2 | 346,562,532 | 0.177 | 524,287,996 | 0.0117 | 0.0391 |
| 1/4 | 593,416,493 | 0.197 | 794,820,609 | 0.0098 | 0.0391 |
| 1/8 | 755,056,943 | 0.172 | 931,135,489 | 0.0078 | 0.0195 |
| 1/16 | 861,034,112 | 0.136 | 1,002,438,657 | 0.0039 | 0.0156 |

Every floor sits inside the proved region; every ceiling sits inside (or, at rate 1/16 in the
sponsor regime, just below) the open band. This matches lane 12's reading on `main`
(`swarm-2026-12-16-paley.md`: field arithmetic can matter at rational centres only for
`0.008 ≤ r/n ≤ 0.061`).

### 1.4 What closing the band would give for the brackets: nothing

**No bracket integer, at any rate, on either field class** [P]. Reasons:

1. *Lower ends* need every received word. Rigidity constrains only pairs of list members of a
   centre whose interpolation degree is at most `t` (or a rational centre with denominator
   degree at most `t − k − cn`). A generic word has interpolation degree `n − 1`; the
   reduction from arbitrary centres to rational ones is Step A of `grand-challenge-theory.md`
   §7 (an inverse theorem), which nothing in tree or in this lane proves.
2. *Upper ends* are explicit constructions (reserved-fibre, anchored, congruence allocations),
   characteristic-free coset exchanges. A rigidity theorem only forbids list members; it
   cannot produce a failure witness. Accidents (failures of rigidity) are prime-specific and
   add single pairs, while a ceiling needs `> 2^30` (named) or `> 2^127` (sponsor) members.
3. What it *would* give is a class statement, the extension of the in-tree sentence "a centre
   exceeding the budget at these counts must have higher interpolation degree" (review line
   548) from the eight first-unresolved counts to every count up to the band edge: for
   polynomial centres of degree `≤ t` the list is the coset-exchange count
   `binom(F+E, F)` over `M_K` classes, at most `binom(M_K, M_K/2)`. At sponsor primes the
   whole band has `K ≥ n/161 > n/256`, so `M_K ≤ 128` and the class list is at most
   `binom(128,64) ≈ 2^124.2 < 2^127`: closing the band would prove **every polynomial centre
   of degree ≤ t safe at every count of every sponsor bracket**, and would show that the
   ceilings' witnesses necessarily have higher interpolation degree or a denominator. On the
   named fields (budget `2^30`) the class maximum exceeds the budget once `M_K ≥ 64`
   (`binom(64,32) ≈ 2^60.7`), i.e. for `K < n/64 = 0.0156 n`; there the class answer would be
   the characteristic-free construction itself.

Decision. The lane is not worth anything for the brackets. It is still worth a bounded amount
of exact data, because Step B is the cleanest instance of the transfer wall cited across the
tree (§6 of the theory note: "no unexpected small relation among reductions of cyclotomic
integers modulo one fixed prime"), and whether its truth is the counting law or the norm law
had only been tested at `z ≤ 3` (lane 17). I also formalised the norm band, which the tree
stated but had not kernel-checked beyond `K = n/8`.

## 2. Exact data (task 2)

Probe: `scripts/probes/s16_l24_band_census.gp` (PARI/GP; BKZ helper
`s16_l24_bkz.gp`), analysis `scripts/probes/s16_l24_band_analysis.py`. For each `(n, p, z)` the
lattice `A_z` (basis from the kernel of the `z × h` matrix `(g^{(2i+1)j})` mod `p`, Hermite
normal form, LLL or BKZ-20) is **enumerated exactly** (Fincke–Pohst, `qfminim`) up to squared
length `W`; ternary elements have squared length equal to their weight, so the enumeration to
`W = h` decides existence of a ternary element exactly. Recorded: shortest vector, minimum
ternary weight, minimum squared length of a `{−2..2}` element (within the radius), the radius
reached. Sanity: reproduces lane 17's accident primes at `n = 32` (`z = 2`: 97, 193, 257 have
weight-6 accidents; `z = 3`: 97 has a `{−2..2}` accident of `ℓ₁ = 8`).

Models (`h = n/2`): ternary vectors of weight `w` number `N_w = binom(h,w) 2^w`; the ideal is
stable under multiplication by `ζ`, so solutions come in orbits of `n`; expected number of
accident orbits `μ = Σ_w N_w / (n p^z)`, model probability `1 − e^{−μ}`. Norm law (AM–GM +
Parseval, in tree): a ternary element of weight `w` forces `p^z ≤ w^{h/2}`, so none once
`p^z > h^{h/2}`.

### 2.1 `n = 64`: complete

`_out_s16_l24_band_census_n64.txt`: 195 primes `p ≡ 1 (mod 64)`, three per bit size from
`2^7` to `2^72`, every `z` from the `{−2..2}` norm ceiling down to 1; 649 `(p, z)` instances,
all complete (enumeration to `W = h = 32`). Analysis `_out_s16_l24_band_analysis_n64.txt`.

Calibration of existence against the counting model:

| `log₁₀ μ` | instances | with a ternary accident | model expectation |
|---|---:|---:|---:|
| `< −3` | 384 | 0 | 0.01 |
| `[−3,−2)` | 24 | 0 | 0.09 |
| `[−2,−1)` | 20 | 1 | 0.61 |
| `[−1,0)` | 31 | 14 | 8.82 |
| `[0,1)` | 21 | 20 | 19.26 |
| `≥ 1` | 169 | 169 | 169.00 |

* Largest accident window per prime: `z*` equals the counting prediction for 105 primes, is
  one above it for 10 and one below for 2. The exponent `α = z* log₂ p / h` never exceeds
  1.563; the counting law predicts at most `log₂ 3 = 1.585`, the norm law allows up to
  `log₂(h)/2 = 2.5`. **In 183 instances where the norm law permits a ternary accident
  (`p^z ≤ h^{h/2}`) but the counting law expects fewer than `10^{-3}` accident orbits, there
  are none.**
* Minimum ternary weight against the counting prediction (least `w` with expected orbits
  `≥ 1/2`): within `±2` in 185 of 204 accident instances. Ratio to the norm lower bound
  `p^{2z/h}`: median 2.7, minimum 1.5.
* The outliers are the two arithmetic families lane 17 found: primes for which a small power
  of 2 lies in `μ_64` (`641 | 2^32+1` with `ord_p 2 = 64`; `577`, `2^9 ∈ μ_16`; `449`,
  `2^7 ∈ μ_32`), which carry accidents at `z = 5` of weight 14–16 against a predicted 20–33;
  and the single-congruence tail (`z = 1`: six accidents at `p ≈ 2^46 … 2^50`, against about
  five expected from `Σ μ` over those primes).

### 2.2 `n = 128`

(running)

### 2.3 `n = 256`

Not reachable with exact enumeration: at the counting threshold the accidents have weight
about `2h/3 ≈ 85`, far above the Gaussian-heuristic length of `A_z` (`≈ 52` at `p ≈ 2^30`), and
complete enumeration to squared length 128 in dimension 128 is beyond this machinery (and
beyond BKZ-20 heuristics, whose output is about 1.6 times the Gaussian heuristic there). I
record no `n = 256` numbers rather than heuristic ones.

## 3. Attack (task 3)

All four routes end at the in-tree Step B no-go (single-ideal volume = AM–GM).

* **(a) Several norms / determinants.** The conditions are `c ∈ 𝔭_j` for `j ∈ J = {1,3,…,2z−1}`.
  The norm argument already uses all of them: `p^z = [Z[ζ] : A_z]` divides `N(c) = det(mult by
  c)`. Products of Galois conjugates `∏_{b∈B} σ_b(c)` lie in `∏ 𝔭_{j/b}` and have norm
  `N(c)^{|B|}`: the same inequality to the power `|B|`. Rotations `ζ^k c` span the principal
  ideal `(c) ⊂ A_z`, of index `|N(c)|`: AM–GM again (recorded in tree, Step B). Several list
  members give several elements of one coset of `A_z`; their differences are elements of
  `A_z`, so a family of `L` members is bounded by `#(A_z ∩ [−2,2]^h)`, and the only available
  bound on that count is a packing bound by `λ₁(A_z) ≥ p^{z/h}`, which is non-trivial exactly
  when `p^{2z/h} ≳ h`: the norm edge. Dead [P].
* **(b) BCH / Roos / Hartmann–Tzeng.** These bound Hamming weight of codewords of a cyclic code
  over `F_p`. Here the code `{c ∈ F_p^h : c(g^{2i+1}) = 0, i<z}` is a generalised Reed–Solomon
  code, already MDS: every such bound is at most `z + 1`, which is the in-tree `bch_support_ge`.
  The band is about the `{−1,0,1}` restriction, which Hamming-weight bounds over `F_p` cannot
  see; lane 17's odd Newton theorem (`ℓ₁ ≥ 2z+1`) is the best structural version and stops at
  the minimum distance. Dead [P].
* **(c) 2-power tower with lane 17 as base case.** The descent can only start after the top
  level is forced to zero, and the top level is the binding one (the norm condition at level
  `N` is `K/n > log₂(2N)/(2 log₂ p)`, weakest at `N = n`; the counting condition is the same
  at every level). An induction from below would need the zero set at the top to contain
  antipodal frequency pairs `j, j + h` (so that `c_e(x²)` and `c_o(x²)` vanish separately); the
  window `{1,3,…,2z−1}` with `2z < h` contains none. And the base case (weight `≤ 2z`) is far
  below the weights of actual accidents (data: `≈ 0.6–0.7 h`). Dead [P].
* **(d) Weight-sensitive norm.** Parseval + AM–GM with the exact energy `E = ‖c‖²` (= weight
  for ternary `c`) is already weight-sensitive: an accident of weight `w` needs
  `w ≥ p^{2z/h}`. Mahler-measure bounds are weaker (`|N(c)| = |Res(c, x^h+1)| ≤ 2^{deg c}
  M(c)^h`, and `M(c) ≤ ‖c‖`). The best possible improvement replaces `w^{h/2}` by the
  maximal norm of a weight-`w` ternary element; random ternary elements have
  `log|N| ≈ (h/2)(log w − γ)`, and near-flat ones approach `w^{h/2}`, so at most a constant
  inside the logarithm is gained: the edge moves from `log₂(2n)/(2 log₂ p)` to
  `(log₂(2n) − O(1))/(2 log₂ p)`, not to `log₂ 3/ log₂ p`. Data: minimum weights sit at a median
  2.7 times `p^{2z/h}`. Dead [P]+[C].

## 4. Lean (task 4)

`ArkLib/Research/ProximityGap/Frontier/_S16L24WindowNormDescent.lean`, commit `b7cdf6fbec`.
Imports only `LowDegreeCenterListRigidity` (and through it `DyadicFoldedNorm`). Axioms of every
theorem: `[propext, Classical.choice, Quot.sound]`.

| Theorem | Statement |
|---|---|
| `equal_halves_gen` | one descent step with `c` odd tests and the bare comparison `(4m)^m < p^{2c}` |
| `window_period` | ternary `b` on `μ_{2^(l+r)}`, power sums `1..K` zero (`K < n`), comparison `(2·2^(l+r−s))^(2^(l+r−s−1)) < p^(2·c_s)` at every level `s < r` with `c_s = ⌊(⌊K/2^s⌋+1)/2⌋` ⇒ `b i = b (i mod 2^l)` |
| `level_comparison` | for `K = κ·2^r` all level comparisons follow from `(2n)^(2^(l−1)) < p^κ`, i.e. `K/n > log₂(2n)/(2 log₂ p)` |
| `window_period_dyadic` | that window gives period `2^l` |
| `window_period_dyadic_sharp` | with one more single-test level (`(2^(l+1))^(2^(l−1)) < p²`) period `2^(l−1)`, the characteristic-zero period for `κ = 1` |
| `production_sixteenth_window` | `n = 2^30`, any prime `p > 2^248` (every sponsor prime): first `n/16` power sums zero ⇒ period 8 |

Consequence for lists [P] (the note's class-exchange argument with quarter classes replaced by
eighth classes): at every sponsor prime, a polynomial centre of degree at most `t` with
`n/16 ≤ t − k < n/8` has at most `binom(F+E, F) ≤ 70` list members, where `F`, `E` count full
and empty eighth classes of one member. On the errors axis this extends the in-tree
degree-restricted classification from `n − k − n/8` to `n − k − n/16` errors: 469,762,048,
738,197,504, 872,415,232, 939,524,096 in descending rate order. For centres of higher
interpolation degree nothing changes.

## 5. Verdict (task 5)

(pending the `n = 128` data)

## 6. Open leads, ranked

(pending)

## 7. Reproduce

```
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/_S16L24WindowNormDescent.lean
cd scripts/probes && gp -q -s 4G s16_l24_run64.gp > out64.txt        # n = 64, ~3 minutes
python3 scripts/probes/s16_l24_band_analysis.py scripts/probes/_out_s16_l24_band_census_n64.txt
```
