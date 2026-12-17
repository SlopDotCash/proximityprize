# Evaluating the joint-capped canonical rank cost

The following unconditional Lean identities compute the canonical
count used by [the joint list proof](third-joint-grade-interpolation.md). They
remove the scalar-exponent loop from constant prefixes, remove the first-jet
loop from terminal layers, and permit memory-bounded kernel certificates.
They do not certify a new list or MCA endpoint. Source dimensions, production
arithmetic certificates and geometric charges are handled separately.

The implementation extends the seven-product gain in `ThirdJointContactGain`
and the actual capped bands in `ThirdJointGradeCount`. It uses the recursive
`sumTo` evaluator already used by `TaperedPrefixHalf`. It does not replace or
modify any of those modules.

## Constant prefixes

Write a source exponent as `(s,i,j,l)`, with total degree `t=s+i+j+l`,
derivative weight `i+2j+3l <= W`, and joint cap `j+l <= K`. Put

```
z = W-i-2j-3l,       q = K-j-l,
a = min(3z, z+i+j, floor((6z+3i)/4), z+2q, z+q+floor(i/2)).
```

The seven-product gain is exactly `min(3s,s+2q,a)`. For a scalar prefix of
length `N`, put

```
p = min(N,q+1,floor(a/3)+1),
r = min(N-p,max(0,a+1-2q-p)).
```

For positive `d`, let `P(M,d,N) = c*M-d*c*(c-1)/2`, where
`c=min(N,ceil(M/d))`. Every subtraction in the implementation is natural
truncated subtraction. Then

```
sum_{s<N} (m-s-min(3s,s+2q,a))_+
 = P(m,4,p) + P((m-2p-2q)_+,2,r) + P((m-p-r-a)_+,1,N-p-r).
```

`ThirdJointPrefixArithmetic.slice_eq` proves this uniformly, including all
zero and boundary cases. `ThirdJointPrefixCount.sum_band` reindexes the actual
canonical support, for any natural-valued summand. Consequently

```
rankPrefix m W K n
 = sum_{l=0..min(K,W/3)}
   sum_{j=0..min(K-l,(W-3l)/2)}
   sum_{i=0..W-3l-2j} slice m (n-i-j-l) a (K-j-l)
 = sum_{t<n} ThirdJointGradeCount.count m t W K.
```

The middle expression is executable using `sumTo`. The last equality is
`prefix_eq`. Prefix lengths are **half-open**: degrees through `V` require
`n=V+1`. The public `row m W K n l` fixes the outer exponent.

`constant_profile` connects this expression to the canonical profile.
`segment_eq` handles a constant-cap interval `[a,b)` by the difference of
prefixes at `b` and `a`. `schedule_segment` permits substituting such an
interval inside an arbitrary schedule. `profile_split` separates a constant
prefix from changing terminal layers. These identities need no antitonicity
or positivity assumptions; those remain separate production hypotheses.

## Two-loop terminal layers

Suppose `W <= t` and `2*(m+W-t)_+ <= W`. For each fixed `j,l`, reverse the
first exponent to weight slack `z=W-i-2j-3l`. Set

```
H = (m+W-t-j-2l)_+,  q=K-j-l,  N=W+1-3l-2j.
```

`ThirdJointTerminalCount.deficit_eq` proves that the canonical deficit is

```
max(H-4z, H-2q-2z, 0).
```

The other five constraints contribute either zero or a dominated deficit.
The two surviving lines cross at `z=q`. With `p=min(N,q+1)`, their sum is

```
twoSlope H q N = P(H,4,p) + P((H-2p-2q)_+,2,N-p).
```

The resulting `terminal m t W K` sums only over `j,l`.
`count_eq_terminal` proves equality with the canonical count. The public
`profile_terminal` theorem gives one analytic constant prefix plus an
executable tail of these quadratic-cost terminal evaluations. Both caps can
vary arbitrarily in that tail; the two inequalities must hold at each grade.

Neither guard may be omitted. Literal canonical enumeration gives:

| m | t | W | K | Canonical count | Terminal expression | Violated guard |
|---:|---:|---:|---:|---:|---:|---|
| 1 | 3 | 4 | 0 | 1 | 2 | `W <= t` |
| 3 | 1 | 1 | 1 | 4 | 3 | `2*(m+W-t)_+ <= W` |

`ThirdJointRankSupport.count_eq_zero` separately proves that every grade
`t >= m+W` has zero cost. `prefix_truncate` caps a prefix at `m+W`, and
`profile_zero_tail` removes any changing tail satisfying `m+W(t) <= t`.
This removes all terminal work at the eighth and sixteenth rates below.

## Exact production replay

The probe uses the four schedules in `replay_graded_layers.py` and the joint
caps from the round-15 comparison. Each new prefix-plus-tail sum agrees with
an independent C++ interval summation in `third_joint_tapered_count.cpp`.
These are rank-cost evaluations, not new endpoint claims.

| Rate | m | Initial W | K | Prefix length | Prefix cost | Tail cost | Total cost |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 598 | 353 | 152 | 775 | 131684739521 | 96094679 | 131780834200 |
| 1/4 | 541 | 437 | 194 | 943 | 174736876947 | 69289 | 174736946236 |
| 1/8 | 530 | 525 | 231 | 1220 | 262140585147 | 0 | 262140585147 |
| 1/16 | 526 | 631 | 271 | 1600 | 409401473708 | 0 | 409401473708 |

The exact replay took 21.52 seconds, peak RSS 84932 KiB. Small checks cover
3591 positive-slope progressions, 42588 scalar and two-slope sums, 5184
prefixes (also checking support truncation), 7954 terminal cases, and 130
arbitrary schedules, including nonmonotone caps. The small prefix and
terminal checks directly enumerate all seven original constraints.

## Kernel evaluation and integration

The uniform proofs have 22 printed theorem declarations, all using only
`propext`, `Classical.choice`, and `Quot.sound`. No numerical replay is used
as a proof of those identities.

`ThirdJointPrefixBlocks.cell` fixes `j,l`; `block ... a b` sums the cells for
`a <= j < b`. `row_eq_block` identifies a row with its complete block;
`block_add` and `advance` assemble separately checked numeral values without
re-evaluating their summands. This makes memory depend on the chosen block
size rather than the full row.

A monolithic kernel check of the largest initial row,
`row 526 631 271 1600 0 = 4910306478`, and the nonzero terminal grade
`terminal 598 775 352 152 = 5282932`, passed in 88.78 seconds with peak RSS
16647084 KiB. The probe emits the same row split into 17 blocks of 16 values
of `j`, using `decide +kernel` for each block and `advance` for assembly.
The block sample passed in 69.53 seconds with peak RSS 8848024 KiB, using
only the permitted axioms. Both measurements include the terminal-grade check.

Reproduce the uniform proofs in dependency order:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointPrefixArithmetic.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixArithmetic
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointPrefixCount.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixCount
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointTerminalCount.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointRankSupport.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdJointPrefixBlocks.lean
```

Reproduce the independent arithmetic and the block kernel sample:

```sh
python3 -B scripts/probes/probe_third_joint_prefix.py
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ThirdJointTerminalCount ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks
python3 -B scripts/probes/probe_third_joint_prefix.py --emit-kernel-sample /tmp/joint-prefix-kernel.lean
scripts/pg-iterate.sh /tmp/joint-prefix-kernel.lean
```

For production, use `row_eq_block` and `advance` to certify the constant
prefix rows, then `profile_terminal` for nonzero terminal tails or
`profile_zero_tail` for zero tails. `ThirdJointProfileList.Sound.surplus`
consumes the canonical profile, so these equality theorems rewrite its
rank side directly. The [production source and surplus computations](joint-column-count.md)
and the antitone schedules are checked separately. The full rank and
geometric charges must be proved for the same support and agreement target.
No named-prime or BLS-to-256-bit cutoff follows from rank arithmetic alone.
