# Digest: Yuan and Zhu, "Explicit Reed-Solomon Codes over Fields of Linear Size: List Decoding and Optimal Mutual Correlated Agreement" (arXiv 2612.20746v2, 15 Dec 2026)

Lane 14 (recon-contract), swarm 2026-12-16. Source read: the arXiv PDF (55 pages) fetched on
2026-12-16, converted with `pdftotext`. Read line by line: Sections 1, 2 (definitions), 3.1
(statement and first half of the proof of Theorem 3.2), 3.3-3.5 in full, the statements of Lemma
3.1, Lemma 6.1, Lemma A.1, Proposition A.3, Appendix B (opening) and Appendix C in full. Sections
4-6 (the proof of Lemma 3.1, about 25 pages) were **not** checked. Every statement that depends
on Lemma 3.1 is therefore an **unverified external claim**. The paper states that "ChatGPT (GPT-6
Pro) assisted in developing and completing the proofs".

Evidence labels: [P-ext] proof in the paper, unchecked; [P-chk] proof in the paper, checked by me
line by line; [C] computed here; [H] my heuristic reading.

## 0. Verdict for the prize

**This paper does not apply to the prize codes and moves no window endpoint.** Its evaluation
sets are `n` *consecutive* powers `1, g, ..., g^{n-1}` of a **primitive** element `g` of `F_p` with
`p - 1 > (L+1) n / 2` (so the progression covers less than a `2/(L+1)` fraction of its ambient
cyclic group), or sets with small doubling under a short progression (`|E + S| <= 2n` or
`|E S| <= 2n`), over prime fields of size **linear** in `n`. A smooth domain `mu_n` is a *closed*
progression: its generator has order exactly `n`, the progression is the whole ambient group
`<g>`, and the paper's root-equidistribution bound (2) degenerates to the trivial bound
"`F` has at most `deg F` roots". This is consistent with, and required by, the near-capacity
counterexamples on smooth domains (KKH26, Al Kindi): the conclusion "list size `<= floor((1-R)/eps)`
at radius `1 - R - eps`" is false on `mu_n` for small `eps`.

What it does give the swarm: (i) a clean, checkable **"MCA from a list bound plus bounded span"
argument** with the exact constant `L (e+1)` (Section 3 below; relevant to lane 04); (ii) the
matching **construction** "each jointly-explaining pair at agreement `m-1` contributes `e+1` bad
scalars" (relevant to lanes 04, 06, 11); (iii) a statement of exactly which ingredient is
domain-specific (the root count (2)), which is an inverse-theorem-shaped fact for lane 01.

## 1. Exact statements

Setting: `0 < R < 1`, `0 < eps < 1 - R`, `l >= 1` fixed; `n` sufficiently large (no explicit
`n_0`); `k = floor(R n)`, `L = floor((1-R)/eps)`, `eta = ((L+1) eps - (1-R))/(4(L+1)) > 0`;
`p` prime; `C_j = (1/(j+2)) binom((j+1)(L+1), j+1)` (so `C_1 = (L+1)(2L+1)/3`).
"`(delta, L)` average-radius list decodable": for every `y` and every `L+1` distinct codewords the
mean distance to `y` exceeds `delta`.

**Theorem 1.1** (`E = {1, g, ..., g^{n-1}}`, `g` primitive in `F_p`, `p - 1 >= n`).
1. If `p - 1 > (L+1) n/2` then the code is `(1 - k/n - eps, L)` average-radius list decodable
   (Theorem 3.2: even at radius `1 - k/n - eps + eta`). Decoding in `p^{O_eps(1)}` operations uses
   Jeronimo's Theorem 1.1 as a black box.
2. For `1 <= j <= l`, if `p - 1 > C_j n` then for every `0 <= delta <= 1 - k/n - eps` the code has
   MCA for curves of degree `<= j` with error `<= j L (floor(delta n) + 1)/p`; the same bound for
   CA and for PG with both radii `delta`.
3. If `(1-R)/eps` is not an integer and `p - 1 > n max{C_j, 2 j^2 L^2/R}`, a curve of degree `<= j`
   attains all three bounds at `delta = 1 - k/n - eps` (for lines `p - 1 > C_1 n` suffices):
   exactly `j L (e+1)` bad parameters, `e = floor(delta n)`.

**Theorem 1.3 / Corollary 1.4 / Remark 1.5** (other sets). Same conclusions, with constants `C`
depending on `R, eps, l`, for `E` with (a) `|E + S| <= 2n` for some `|S| >= ceil(log2 n)`, or
(b) `E subset F_p^*`, `|E S| <= 2n` for `S = {1, g, ..., g^{s-1}}`, `s = ceil(log2 n)`, `g`
primitive. Examples: `E = {0, 1, ..., n-1}` (constant `(L+1)/2` for lists); any `n` points of an
arithmetic progression of length `<= 2n - ceil(log2 n) + 1`; unions of `c >= ceil(log2 n)`
consecutive cosets `g^i mu_m`, `0 <= i < c`, of a subgroup of order `m | p-1` (`n = c m`,
`p - 1 > C n`), "If `m` is a power of two, the evaluations on each coset can be computed by ...
a fast Fourier transform".

**Proposition 3.9** [P-chk] (arbitrary distinct points, `n <= p`, `m = n - e >= k+1`). There are
`u, v` with `d(u, C) > delta` and at least `e + 1` parameters `z` with `d(u + z v, C) <= delta`.
Proof: `F = prod_{i<m}(X - x_i)`, `u = F|_E`, `v_i = 0` for `i < m` and `v_i = -u_i/z_i` for
`i >= m` with distinct nonzero `z_i`; then `u + z_i v` vanishes at `m` points and `u` agrees with
no codeword on `m` points. This is the known `(e+1)/q` information-set bound (one better than
ABF26 Lemma 4.16), valid at every radius below `1 - k/n`.

**Appendix C, Proposition C.1 / Corollary C.2** [P-chk, modulo the `o(n)` bookkeeping]. For
`m = L+1 >= 3`, a Sidon set of `m` residues mod `b` and `1 < c < m/2` (plus two side
inequalities), there are primes `p = 1 mod b` and lengths `n ~ p/c` for which **every** choice of
`n` points in `F_p` fails `(1 - k/n - eps, L)` list decodability: with `d = (p-1)/b`,
`Z = (uX+v)^d`, `f_i = P(X)(lambda_i Z + lambda_i^{-1})`, where `lambda_i` are the chosen `b`-th
roots of unity; `f_i = f_j` wherever `Z = (lambda_i lambda_j)^{-1}`. Hence `(L+1)/2` is the best
constant in part 1.

## 2. Why the smooth domain is excluded (what the proof uses)

The list argument (Theorem 3.2) has two parts.

- **Domain-independent part** (Lemma 3.1, inequality (1); the paper says "The proof of (1) applies
  to any distinct evaluation points"). Given `L+1` messages violating the average-radius bound,
  pass to the subset maximizing `A(T)/(|T|-1)`, let `g` be a basis of the differences (`a`
  polynomials of degree `< k`), `A_i` the row space of coefficient differences of messages
  agreeing at position `i`; then `sum_i dim A_i > a (k + eta n)`. A polynomial-matrix reduction
  (degree gap between consecutive columns of a reduced basis) produces an `a x r` matrix `V_0(t)`,
  `1 <= r < a`, whose `F_p(t)`-span contains `g`, with `D + sum_i b_i <= r (k + eta n/2)`, `D` the
  largest degree of an order-`r` minor, `b_i = rank(A_i V_0(x_i))`.
- **Domain-specific part** (inequality (2), Lemma 6.1). For every nonzero `F_p`-combination `F`
  of the order-`r` minors: `sum_{x in E} min{r, ord_x F} <= n D/p + o(n)`. This is an
  equidistribution statement: the fraction of roots of `F` (which satisfies a bounded-order
  differential equation, Lemma 5.1) among the first `n` powers of `g` differs by
  `O(n^{-1/(3b+13)} log n)` from its fraction among all `p - 1` powers; it is proved with the
  ambient polynomial `U(t) = t^{p-1} - 1`, invariant under `t -> g^u t`. The contradiction is
  `(m/2) n D/p <= D` for `m <= L+1`, i.e. `p - 1 > (L+1) n/2`.

For `E = mu_n` the natural ambient group is `mu_n` itself (`U = t^n - 1`), the density `n/N` of the
progression in its ambient group is 1, and (2) reads `sum <= D + o(n)`: no gain. [H] The proof
looks as if it only needs `g` of order `N` with `N > (L+1) n/2` (an arc of a larger subgroup);
I did not check Sections 5-6, so this is a reading, not a claim. Even granting it, puncturing
the prize code `RS[mu_n, k]` to arcs of length `n' < 2n/(L+1)` gives, by pigeonhole over the
`ceil(n/n')` arcs, a list bound only at agreement fraction `>= L rho/2 + 1/(L+1)` [C: at
`rho = 1/16` the best is `L = 5`, 0.323, against Johnson 0.25; at `rho = 1/2` the best is `L = 1`,
0.75 = unique decoding]. So no endpoint moves under this reading either.

**Inverse-theorem reading for lane 01** [H, conditional on the paper's Section 4 and the
induction in Section 3.2]: on an arbitrary evaluation set, a family of `L+1` messages that beats
the average-radius bound `1 - k/n - eps + eta` forces a nonzero polynomial `F` of degree
`D <= r n`, a combination of minors of a bounded-size polynomial matrix built from the message
differences, with `sum_{x in E} min{r, ord_x F} > 2D/(L+1)`: a polynomial a `2/(L+1)` fraction of
whose roots (capped multiplicity) lies in the evaluation set, and which satisfies a differential
equation of bounded order. This is only meaningful for constant `L`; at the sponsor budget
`L = 2^128` it is empty.

## 3. The MCA argument for lines (Section 3.3) [P-chk given its two inputs]

Fix `u, v`, `e = floor(delta n)`, `m = n - e >= k + eps n`. A *message line* is `lambda(z) = g + z h`
(`g, h` of degree `< k`), `S_lambda = {i : g(x_i) = u_i, h(x_i) = v_i}`. Inputs:

- (I1) list bound: at most `L` messages at agreement `>= m - eta n` (Theorem 3.2);
- (I2) bounded span (Lemma A.1, uses Lemma 3.1): for any choice of close messages `f_z`, the
  vectors `(f_z, 1, z)` span a space of dimension `<= K_0(R, eps)`.

Steps, all elementary:
1. (Lemma 3.3) From (I2): if `|Z| >= s eps^{2-K_0}`, some message line has `f_z = lambda(z)` for
   at least `s` parameters. (Dimension reduction: while the span has dimension `> 2` it contains
   some `(f,0,0)`, `f != 0`; each `(f_z,1,z)` satisfies `>= eps n` evaluation equations that do
   not hold on the whole span; pigeonhole keeps an `eps` fraction and lowers the dimension.)
2. (Lemma 3.4) The set `P` of message lines with `|S_lambda| >= m - eta n` has `|P| <= L` (else some
   `z` gives `L+1` distinct close messages), and all but `<= e+1` chosen messages lie on a line of
   `P`. (For `e <= eta n` two parameters already determine such a line; otherwise step 1 with
   `s = 1 + ceil(1/eta)` and the count `s m <= s |S_lambda| + n - |S_lambda|`.)
3. (Theorem 3.5) For a fixed line `lambda`, the parameters at which `lambda(z)` agrees with
   `u + z v` on `>= m` positions including one outside `S_lambda` number at most
   `(n - |S_lambda|)/max{1, m - |S_lambda|} <= e + 1` (each outside position agrees for at most one
   `z`). Summing over `<= L` lines, with a case analysis when `|P| = L`, gives **at most
   `L (e+1)` bad parameters**; more than that forces joint agreement on `m` positions.

This is a same-radius "lists imply MCA" implication for a single code, with **no square-root loss
and no factor beyond `L (e+1)`**, at the price of (I2). In the tree the analogous inputs are the
list bound at slightly larger radius and a bound on the dimension of the span of the close
codewords along a line. On a smooth domain (I2) cannot hold with a constant: in the KKH/Al Kindi
configurations the close messages along the line are the `g_S`, which span a space of dimension
growing like the quotient order. Lane 04 should read (I2) as the exact extra hypothesis that
turns a list bound into MCA with the sharp constant, and ask what replaces `K_0` on `mu_n`
(step 1 costs a factor `eps^{-(K_0 - 2)}` in the number of parameters, so a dimension bound
`K_0 = O(log(B/n)/log(1/eps))` would still be affordable against a budget `B`).

## 4. The matching construction (Proposition 3.10) and the general principle behind it

[P-chk] Construction: `L` message lines `lambda_j(z) = (b_j^{-1} X + z b_j) P_*(X)` with
`|S_{lambda_j}| = m - 1`; each of the `e+1` positions outside `S_{lambda_j}` gives one parameter
`z = x_i/(b_j b_q)` at which `lambda_j(z)` gains one more agreement; the `b_j` are spaced powers of
`g` so that all `L(e+1)` parameters are distinct (this is where consecutive powers and
`p - 1 > 2 L^2 w` are used).

General principle, valid for **any** linear MDS code and any `u, v` [P-chk, elementary]: if
`(g_1,h_1), ..., (g_t,h_t)` are codeword pairs each agreeing jointly with `(u, v)` on exactly
`m - 1` positions (so the 2-interleaved list at `e + 1` errors around `(u,v)` has `t` elements),
and no pair agrees jointly on `m` positions, then every position `i` outside `S_j` with
`h_j(x_i) != v_i` gives a bad scalar `z_{j,i} = (u_i - g_j(x_i))/(h_j(x_i) - v_i)` at `e` errors,
and the number of bad scalars is the number of **distinct** values `z_{j,i}`. So

`#bad(e) >= |{ z_{j,i} : 1 <= j <= t, i notin S_j }|`, at most `t (e+1)`, with equality iff no
collisions.

This is the mechanism behind the campaign's `2(e+1)`, `3(e+1)` exact values below Johnson
(survey Section 6, item 2) and behind S-two Conjecture 2 ("bad count about `l(theta) n`"). For
the attack side at the sponsor budget it says: MCA fails at `e` errors as soon as some pair has
more than `B/(e+1)` jointly-explaining pairs at `e+1` errors with collision-free scalars, i.e.
the relevant list budget for MCA is about `B/n ~ 2^98` rather than `2^128`. The tree's MCA upper
ends are already about `4.2 * 10^6` errors below the list upper ends at rate 1/2, so this
factor is presumably exploited; lane 06 should check that its MCA ceilings use the full
`(e+1)`-per-list-element multiplicity on the 2-interleaved list (not only the CS25 `2B` route).

## 5. Sanity checks made here

- Definitions: the paper's Definition 2.3 (MCA) for lines is the sponsor's Definition 4.3 event
  (set `T` of `>= (1-delta') n` positions, fold in `C|_T`, some coefficient word not in `C|_T`),
  quantified over all `delta' <= delta`; errors are counts divided by `p`.
- The claim does not contradict the known negative results: AGG26 Theorem 1.2 needs full length
  `n = p` (excluded by `p - 1 > (L+1) n/2`, `L >= 1`); KKH26/Al Kindi need a closed subgroup;
  Appendix C shows the field-size constant cannot be lowered.
- Not done: no independent check of Sections 4-6; no small-case computation (the theorem has an
  unspecified `n_0`, so small cases cannot refute it; a brute-force test of `L = 2` at small `n`
  would only be a plausibility signal).

## 6. Which endpoint would move if imported

None. The codes are not smooth-domain codes. If the sponsor's wider wish ("ideally ... for every
Reed-Solomon code") is taken seriously, this paper is the first claimed **exact** MCA value near
capacity for an explicit prime-field RS family: `eps_mca(C, 1 - k/n - eps) = L (e+1)/p` when
`(1-R)/eps` is not an integer, i.e. a first failing count determined by `L (e+1) > B`. That is a
template for the *shape* of an answer (list size times `e+1`), not for the prize codes.
