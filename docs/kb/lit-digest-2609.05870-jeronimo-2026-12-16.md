# Digest: Jeronimo, "Algorithmic List Decoding at Capacity and Optimal Proximity Gaps for Reed-Solomon Codes" (arXiv 2609.05870v1, 5 Sep 2026; ECCC TR26-169)

Lane 14 (recon-contract), swarm 2026-12-16. Source read: the arXiv PDF (37 pages) fetched on
2026-12-16, converted with `pdftotext`; Sections 1, 2.3, 3.6, 4, 5.3 (statements), 6, 8 and
Appendix B were read line by line. Sections 3.1-3.5, the proof of Theorem 5.5 and Section 7 were
read at the level of statements only. Nothing in this note has been re-proved here: every
statement of the paper is an **unverified external claim** in the sense of the swarm brief. The
paper discloses that ChatGPT 5.6 Pro was "crucial in obtaining the main results".

Evidence labels: [P-ext] = written proof in the paper, not checked by me; [C] = computed here.

## 0. Verdict for the prize

**This paper moves no window endpoint in the sponsor regime (`n = 2^30`, `q < 2^256`,
`B = floor(2^-128 q) <= 2^128`), for either challenge, and its author says so** (Section 8.5:
"No competitive numerical exponent or useful certificate for a prescribed small block length is
claimed"; Section 8.3: "These are lower-bound certificates for the safe radius, not a
determination of the largest safe radius"; Section 8.4: "The fixed-slack statements here do not
address that window or the exact integer-error boundary").

Reason, quantitatively: the theorems give list size `<= n^{C_list(gamma)}` and bad-scalar count
`<= n^{C(gamma)}` at radius `1 - k/n - gamma`, for `n >= n_0(gamma)`. To be nonvacuous at budget
`2^128` and `n = 2^30` one needs an exponent `< 128/30 = 4.27`. The exponent is at least the
derivative order `r = r(gamma, 1)` (see Section 3 below), and the paper's own choice of `r`
(Equation (44)) forces `r > 10^86` already at `gamma = 0.24` if the unspecified constant
`a_theta` is at most 1 [C]. The paper gives no numerical value of `a_theta`, `r_0`, `C_0(r,B)`,
`n_0`.

The statement was already recorded in the in-tree survey
(`docs/research/proximity-gap/surveys/2026-11-27-contract-and-literature.md`, Section 5.3). This
note adds the exact hypotheses, the exponent chain, and the definition check.

## 1. Exact statements

Notation: `D = {alpha_1..alpha_n}` distinct points of `F_q`; `RS_{F_q}(D,k)` polynomials of degree
`< k`; `L(D,k,S,A)` = polynomials of degree `< k` with `P(alpha_i) in S_i` for at least `A`
indices `i` (input lists `S_i`, singleton lists = ordinary list decoding).

**Theorem 1.1 (lists).** Fix `gamma in (0,1)` and an integer `L >= 1`. There are effective
constants `C_alg(gamma,L)`, `C_list(gamma,L)`, `n_0(gamma,L)` such that for `n >= n_0`, **`q >= n`
prime**, any `n` distinct points `D`, `1 <= k <= (1-gamma) n`, and lists `|S_i| <= L`:
`|L(D,k,S,k + ceil(gamma n))| <= n^{C_list}`, and the list is found deterministically in
`q^{C_alg}` field operations. For singleton lists this is: every closed ball of relative radius
`1 - k/n - gamma` holds at most `n^{C_list(gamma,1)}` codewords.

**Theorem 1.2 (curve MCA).** Fix `gamma in (0,1)`, integer `l >= 1`. There are effective
`C(gamma,l)`, `n_0(gamma,l)` such that for `n >= n_0`, `q >= n` prime, any `D`, `1 <= k <=
(1-gamma) n`, any `f_0..f_l in F_q^n` and every `0 <= rho <= 1 - k/n - gamma`:
`|Bad^{(l)}_{C,rho}(f_0..f_l)| <= n^{C(gamma,l)}`; for lines `err_MCA(C,rho) <= n^{C(gamma,1)}/q`.

**Definition 2.3 (what "bad" means).** With `A_rho = n - floor(rho n)`: `z` is bad iff there is `P`
of degree `< k` with `|Agr(y(z),P)| >= A_rho` whose full agreement support `Agr(y(z),P)` is not an
inclusion-maximal jointly explained ("`f`-correlated") set. **Lemma 2.4:** when `A_rho >= k`, an
exact support of size `>= A_rho` is jointly explained iff it is inclusion-maximal jointly
explained. So for lines and `A_rho >= k` (i.e. `rho <= 1 - k/n`) this is the sponsor's
Definition 4.3 event (some `S`, `|S| >= (1-rho) n`, fold in `C|_S`, pair not in `C^2|_S`): a bad
`z` in the sponsor's sense has a witness `S` contained in the full agreement support of some `P`,
and that full support is then not jointly explained (a joint explanation would restrict to `S`).
Conversely a full support that is not jointly explained is a sponsor witness. The definitions
agree; no proximity loss.

**Corollary 7.3 (CA).** More than `n^{C(gamma,l)}` parameters within radius `rho` force joint
agreement of `f_0..f_l` with codewords on `>= A_rho` coordinates.

**Corollary 8.2 (interleaving).** `Lambda_h(C, 1 - k/n - gamma) <= n^{h C_list(gamma,1)}` for every
`h >= 1` (product of row lists).

**Corollary 8.3 (the prize corollary).** Fix `R`, `gamma in (0,1-R)`, `h >= 1`, `lambda > 0`,
`k = R n`, any `n` distinct points in a prime field, `n` large. With
`C_* = max{C(gamma,1), h C_list(gamma,1)}`: if `q > 2^lambda n^{C_*}` then at `rho = 1 - R -
gamma`, `err_MCA(C,rho) < 2^-lambda` and `Lambda_h(C,rho) < 2^-lambda q`.

**Section 8.4 (characteristic).** The counting arguments (not the decoder) extend to any finite
field of characteristic `p > max{k-1, B_{gamma,L}}`; `p > k-1` is needed for Hasse-Taylor
lifting, `p > B_{gamma,L}` so that the top partial derivative of the interpolant does not vanish.
Remark 5.8: for `d >= p` the solution locus has dimension growing with `d/p`.

## 2. Hypotheses that matter for the prize

| Hypothesis | Prize instance | Holds? |
|---|---|---|
| `q` prime, `q >= n` (or characteristic `> max{k-1, B_{gamma,L}}`) | prime fields: yes. Extension fields such as KoalaBear^6 (`p = 2^31 - 2^24 + 1`): `p > k-1` holds for `k <= 2^29`... but `p > B_{gamma,1} >= r^3` fails by hundreds of orders of magnitude | prime fields only, in effect |
| evaluation set arbitrary | smooth `mu_n` is a special case | yes |
| `gamma` fixed, `n >= n_0(gamma)` | `n = 2^30` fixed; `n_0` not given; needs at least `n > B_{gamma,1} >= r^3` (proof of Lemma 4.1) | no |
| `q > 2^lambda n^{C_*}` | `q < 2^256`, `lambda = 128`, `n = 2^30`: needs `C_* < 4.27` | no |

The theorem is uniform in the evaluation set, so it cannot see smoothness, and by KKH26 / Al Kindi
no bound uniform in `gamma -> 0` exists on smooth domains. The paper acknowledges both.

## 3. The exponent chain (everything the paper makes explicit)

1. Padding: `theta = gamma/2`, `A = k + ceil(gamma n)`, `K = ceil((1-theta) A)`; then
   `K - k >= gamma n/2` (Lemma 4.1).
2. Interpolation budget (Proposition 3.8): a nonzero interpolant of derivative order `r`,
   multiplicity `m = r^3`, exists when the total incidence `M` satisfies
   `M <= a_theta (K-1) r^theta / log^4(e r)`, for `r >= r_0(theta)`; `a_theta`, `r_0` effective, no
   values given.
3. Order (Equation (44)): `r` is any integer `>= r_0(theta)` with
   `1 <= (a_theta (1-theta) gamma / (3L)) * r^theta / log^4(e r)`.
   Appendix B: at target agreement `eps` and slack `theta`,
   `r = O_theta((1 + L/eps)^{1/theta} log^{5/theta}(e + L/eps))`.
4. Degrees: `deg_X Q < m A`; total `Y`-degree `<= B = ceil(m A/(K-1)) <= ceil(2 r^3/(1-theta))`.
5. Root solver (Theorem 4.2, Kopparty): at most `q^{4r+6}` solutions of the differential equation
   of degree `< K`; time `q^{O(r+1)}`.
6. Geometry (Theorem 5.5, Corollary 6.1): the solutions lie on affine algebraic sets of dimension
   `<= r` and total cumulative degree `<= (D + d + 2)^{C_0(r,B)}`, with `D = max{2, mA}`,
   `d = k-1`; `C_0(r,B)` effective, no value given (it comes from the recursion `e_t <= 2t-1`,
   `deg N_t <= C_B (D+B) t^2` of Lemma 5.7 and an induction of depth `<= B`).
7. Count (Lemma 6.2, Theorem 6.3): cutting by the support hyperplanes,
   `|L(D,k,S,A)| <= (D_0 + k + 1)^{C_0(r,B)} * sum_{a=0}^{r} M^a`.
   With `M <= L n` this is `n^{C_0(r,B) + r + o(1)}`. **So `C_list(gamma,L) >= r(gamma,L)`.**
8. MCA (Section 7): same cover over `F_q(Z)`, descent along the exact support; the exponent
   `C(gamma,l)` is at least that of step 7 (one more variable). Not made explicit.

Illustration [C] (box, 2026-12-16; `python3`, bisection on `theta x - 4 ln(1+x) = ln(3/((1-theta)
gamma))`, `x = ln r`): **if `a_theta <= 1`**, Equation (44) with `L = 1` forces

| `gamma` | 0.24 | 0.2 | 0.1 | 0.05 | 0.0117 | 0.004 |
|---|---|---|---|---|---|---|
| `log10 r >=` | 86.3 | 108.1 | 251.0 | 570.6 | 3041.5 | 10177.7 |

(`gamma = 0.0117` and `0.004` are the gaps between capacity and the current kernel-checked upper
ends of the rate-1/2 list and generic windows.) The assumption `a_theta <= 1` is mine; the paper
only says `a_theta > 0` is effective. Even with `a_theta` enormous the order satisfies
`r >= r_0(theta)` and the exponent includes `C_0(r,B)`.

For comparison, the explicit capacity theorem already in the tree is DKT26 Theorem 6.8
(`d_delta = ceil(exp(1.5/delta))`, list `<= C_delta n^{d_delta}`), also vacuous at `n = 2^30`:
it needs `d <= 3` and has `d >= 519` for every gap below 0.24.

## 4. What is transferable

- **Mechanism, not constants.** The split "all differential-equation roots (`q^{O(r)}`)" versus
  "roots that pass the agreement filter (`n^{O(1)}`)" via a bounded-dimension cover cut by the
  support hyperplanes (Lemma 6.2) is the same Bezout-on-agreement-constraints step as the
  campaign's hidden-derivative agreement cuts
  (`docs/research/proximity-gap/hidden-derivative-agreement-cuts.md`). Lemma 6.2 is a clean
  general statement: a finite set of points on varieties of dimension `<= s` and total degree
  `Delta`, each isolated by a subset of `M` equations of degree `<= E`, has size
  `<= Delta * sum_{a<=s} (M E)^a`. The cost `M^s` with `s = r` is exactly the "(number of
  constraints)^(order)" growth that lane 05 is trying to avoid; this paper does not avoid it.
- **MCA from the same cover (Section 7).** A bad witness either lands on a zero-dimensional or
  vertical component (polynomially many `z`), or on a non-vertical branch where all its support
  equations vanish identically, and then a Vandermonde argument plus transcendence of `z` splits
  the support equations coefficientwise, giving the joint explanation. This is an "exact support"
  argument with no proximity loss; it is the model for lane 04's Step C, but its price is again
  one factor per cut.
- **Characteristic boundary.** The only places the characteristic enters are `p > k-1`
  (Hasse-Taylor lifting, Lemma 5.6: the coefficient `binom(s+t, s)` must be nonzero) and
  `p > B` (top derivative of `Q`). For the prize's prime fields both hold whenever the order is
  small; for small-characteristic extension fields the method is void, consistent with DKTZ26.

## 5. Which endpoint would move if the constants were made explicit

Only the **lower** ends (safe side), and only if someone proves the cover theorem with exponent
`C_* <= 4` at a radius beyond the current hidden-derivative floor (first-order agreement
`a_1(rho)`: 0.6899, 0.4688, 0.3191, 0.2181). At `B <= 2^128`, `n = 2^30` a list bound `n^c` is
useful only for `c <= 4.26`, a bad-scalar bound only for `c <= 4.26`. The first-order theorem
(list `O(n/eta^2)`, bad `O(n^2/eta^4)`) is the `r = 1` case and is already kernel-checked in the
tree. Second and third order (`r = 2, 3`, exponents about `r + 1`, `r + 2`) are the only orders
whose count could fit under `2^128`; that is lane 05 / lane 10 / lane 11 territory, not a
consequence of this paper.
