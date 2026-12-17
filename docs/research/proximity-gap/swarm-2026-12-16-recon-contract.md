# Swarm 2026-12-16, lane 14 (recon-contract): running log

Scope: (1) literature since 2026-11-27 and anything the in-tree survey missed; (2) the sponsor's
exact contract and the final theorem statements; (3) the characteristic-0 answer table (S1 of the
no-go map). Evidence labels: [L] Lean, [P] written proof, [C] computation, [H] heuristic;
[P-ext] = proof in an external paper that I did not check.

## Status board

| Deliverable | State | Where |
|---|---|---|
| Digest of arXiv 2609.05870 (Jeronimo) | pushed | `docs/kb/lit-digest-2609.05870-jeronimo-2026-12-16.md` |
| Digest of arXiv 2612.20746 (Yuan-Zhu) | pushed | `docs/kb/lit-digest-2612.20746-yuan-zhu-2026-12-16.md` |
| Triage check of the 88 arXiv ids, new-literature sweep | in progress | this file, Section 2 |
| Contract note with Lean statements | pushed 2026-12-17 | `sponsor-contract-final-statements.md`, `Frontier/ContractFormulations.lean` |
| Characteristic-0 table | not started | (to come) |

## 1. Headline papers: one-paragraph answers for the other lanes

**Neither headline paper closes, nearly closes, or moves any window endpoint.**

- **2609.05870 (Jeronimo, 5 Sep 2026).** Fixed-slack asymptotic theorem: for fixed `gamma`,
  `n >= n_0(gamma)`, prime `q >= n`, arbitrary evaluation set, `k <= (1-gamma) n`: list
  `<= n^{C_list(gamma)}` and bad-scalar count `<= n^{C(gamma)}` at radius `1 - k/n - gamma`
  [P-ext]. No numerical exponent is given; `C_list >= r(gamma)` where the derivative order `r`
  satisfies `r^{gamma/2}/log^4(e r) >= 3/(a (1 - gamma/2) gamma)` for an unspecified constant
  `a`; with `a <= 1` this is `r > 10^86` at `gamma = 0.24` [C]. At `n = 2^30`, `B <= 2^128` a
  bound `n^c` is useful only for `c <= 4.26`. The author states that the result does not
  determine the largest safe radius and does not address the integer-error boundary. Already
  summarized in the 2026-11-27 survey; the digest adds the exponent chain and the definition
  check (its exact-support MCA definition equals the sponsor's Definition 4.3 for lines).
- **2612.20746 (Yuan-Zhu, v2 15 Dec 2026).** Not about smooth domains. Evaluation points are
  `n` consecutive powers of a **primitive** element with `p - 1 > (L+1) n/2` (or sets with
  `|E + S| <= 2n` / `|E S| <= 2n`), prime field of size linear in `n`. Claims list size
  `L = floor((1-R)/eps)` at radius `1 - R - eps` and exact line-MCA error `L (e+1)/p` [P-ext; the
  25-page proof of the key Lemma 3.1 was not checked]. The domain-specific ingredient is an
  equidistribution-of-roots bound that degenerates to the trivial bound when the progression is
  a closed subgroup, so the method says nothing about `mu_n` (as it must: KKH26 / Al Kindi).
  Transferable pieces, all elementary and checked: the "list bound + bounded span of close
  messages => at most `L (e+1)` bad scalars" argument (lane 04), and the principle "each jointly
  explaining pair at `e+1` errors contributes up to `e+1` bad scalars at `e` errors" (lanes 06, 11).

## 2. Triage check and new literature

(in progress)

## 3. Contract

Done 2026-12-17: [sponsor-contract-final-statements.md](sponsor-contract-final-statements.md).

- The sponsor's two challenge statements on proximityprize.org are unchanged on 2026-12-17; the
  page is still "Preliminary version"; no award or accepted partial result is announced.
- [L] `ContractFormulations.lean`: with first failing count `e`, the supremum of the safe radii
  is `e/n` and is not safe, no largest safe real radius exists, the last safe grid point is
  `(e-1)/n`, and `mcaDeltaStar = e/n`. The PR #27 mismatch is a difference of `1/n` between two
  encodings of one integer.
- `mcaPrize` / `listDecodingPrize` as propositions are equivalent to safety at radius 0
  (`2^128 <= |F|`); only an explicit answer function has content. `SponsorDetermination` is the
  closed proposition a full solution proves: all finite fields with `2^128 <= |F| < 2^256`, all
  smooth domains, `k <= 2^40`, four rates, tolerance `2^-128`, all widths, answers depending
  only on `(|F|, n, k)`; uniqueness of the answers is proved.
- For the other lanes: the sponsor's stated question is the regime `eps* |F| >> n` (is `delta*`
  above Johnson: yes, already kernel-checked; how close to capacity: open). The benchmark primes
  P1, P2 are repository choices; an exact integer there is one instance of the literal contract.

## 4. Characteristic-0 table

(in progress)

## Dead ends and corrections

(none yet)
