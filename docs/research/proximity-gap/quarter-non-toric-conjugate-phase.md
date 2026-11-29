# Unsquared Conjugate-Reciprocal Phase Theorem, Zero Cross-Head Blaschke Obstruction, and Ultrametric Valuation Profile for Non-Toric Partial Pencils

## Summary

This note accompanies [`QuarterNonToricConjugatePhase.lean`](../../../ArkLib/Research/ProximityGap/Frontier/QuarterNonToricConjugatePhase.lean) and [`probe_quarter_non_toric_phase.py`](../../../scripts/probes/probe_quarter_non_toric_phase.py).

[`QuarterToricPencilExclusion.lean`](../../../ArkLib/Research/ProximityGap/Frontier/QuarterToricPencilExclusion.lean) treats toric-supported pencils on $\mu_{64}$, $\mu_{128}$, and the dyadic tower. The partial-head cyclic pullback class it does not cover consists of **non-toric partial pencils**
$$P(z) = z^{a_0} N_P(z) L_A(z), \qquad Q(z) = z^{b_0} N_Q(z) L_B(z)$$
with nonzero polynomials $N_P, N_Q \in \mathbb{C}[X]$ ($N_P(0), N_Q(0) \ne 0$, $\gcd(N_P, N_Q) = 1$) carrying arbitrary finite nonzero missing roots outside $\mu_N \cup \{0\}$.

**Status in one paragraph.** The Lean module imports only Mathlib and never mentions a Reed–Solomon code, an MCA event, or a finite field. Items 1–2 below are genuine, hypothesis-light theorems about polynomials over $\mathbb{C}$ and finite subsets of the unit circle. Item 3 is an integer-arithmetic lemma (`omega`) about eight natural numbers. Item 4 consists of elementary lemmas about an abstract additive-valuation structure `AddVal` defined in the module; no instance (e.g. $v_\pi$ on $\mathbb{Q}(\zeta_{2^k})$) is constructed. Applying any of this to pencils over the designated primes requires a characteristic-$p$-to-$\mathbb{C}$ transfer for non-toric ratios that is **not proved anywhere** (see Honesty Boundary), so the module yields no statement about `epsMCA` / `mcaDeltaStar`.

## Main Results

1. **Unsquared $S^1$ conjugate-reciprocal phase theorem (`eval_conjRecip_on_unit_circle`, `unit_circle_prod_conj_ratio`, `non_toric_phase_poly_roots`) [Lean, unconditional over $\mathbb{C}$]:**
   Defining the degree-$d$ conjugate-reciprocal polynomial $N^*(X) := \sum_{j=0}^d \overline{c_{d-j}} X^j$, on $S^1$ we have $L_A(z) = (-1)^{|A|}(\prod A) z^{|A|} \overline{L_A(z)}$ and $N^*(z) = z^d \overline{N(z)}$, without squaring. Consequently, for finite $A, B \subset S^1$ and a finite $C \subset S^1 \setminus (A \cup B)$ on which $z^{a_0} N_P(z) L_A(z) = \lambda\, z^{b_0} N_Q(z) L_B(z)$ with $\lambda \ne 0$, every $z \in C$ is a root of
   $$\Phi(X) := X^{K_+} N_P(X) N_Q^*(X) - u_0 X^{K_-} N_Q(X) N_P^*(X), \qquad K := 2(a_0 - b_0) + (|A| + d_P) - (|B| + d_Q),$$
   of degree at most $d_P + d_Q + |K|$, with $u_0 \ne 0$; hence $\Phi \ne 0 \Rightarrow |C| \le d_P + d_Q + |K|$.

2. **Self-reciprocity forcing & no cross-head Blaschke pairs (`non_toric_self_reciprocal_forcing`, `linear_self_reciprocal_iff_norm_one`, `quad_self_reciprocal_dichotomy`, `non_toric_no_cross_head_blaschke`) [Lean, unconditional over $\mathbb{C}$]:**
   If additionally $N_P(0), N_Q(0) \ne 0$, $N_P, N_Q$ are coprime and $|C| > d_P + d_Q + |K|$, then $\Phi \equiv 0$, which forces:
   - Exact phase balance $K = 0$;
   - Both $N_P \mid N_P^*$ and $N_Q \mid N_Q^*$ (self-reciprocal under $r \mapsto 1/\bar{r}$).

   Separately, as statements about a single self-reciprocal polynomial:
   - if $N = X - \alpha$ (total missing degree 1) then $N \mid N^* \iff |\alpha| = 1$;
   - if $N = (X - \alpha)(X - \beta)$ (total missing degree 2) and $N \mid N^*$ then either $|\alpha| = |\beta| = 1$ or $\beta = \bar{\alpha}^{-1}$ (a same-head inverse-conjugate Blaschke pair);
   - **No cross-head Blaschke pairs:** if $N_P \mid N_P^*$, $N_P(0) \ne 0$, $\gcd(N_P, N_Q) = 1$ and $N_P(r) = 0$ with $r \ne 0$, then $N_P(\bar{r}^{-1}) = 0$ and $N_Q(\bar{r}^{-1}) \ne 0$.

3. **$\mu_{64}$ profile arithmetic (`mu64_non_toric_partial_classification`) [Lean, integer arithmetic only]:**
   For natural numbers with $m \le 15$, $a_0 = 0 \lor b_0 = 0$, $a_0 + d_P + r_A \le m$, $b_0 + d_Q + r_B \le m$, $r_C \le r_B \le r_A$, $r_B < m$ and $3m + 36 < 2(r_A + r_B + r_C)$, the lemma proves $d_P + d_Q + |K| < r_C$, and that $K = 0$ leaves only:
   - $r_A = r_B + 1$, $a_0 = b_0 = 0$, $d_P = 0$, $d_Q = 1$;
   - $m = 15$, $(r_A, r_B) = (15, 13)$, $a_0 = 0$, $d_P = 0$, and either $(b_0, d_Q) = (1, 0)$ (toric) or $(b_0, d_Q) = (0, 2)$;
   - $m = 15$, $r_A = r_B = 14$, $a_0 = b_0 = 0$, and either $d_P = d_Q = 0$ or $d_P = d_Q = 1$.

   Combining this with item 2 (not stated as a single Lean theorem) gives, **for a complex pencil with these profile numbers**: $K = 0$, both missing-root polynomials self-reciprocal, a single missing root lies on $S^1$, and a missing pair is either on $S^1$ or a same-head Blaschke pair. The enumeration of "7 surviving profiles" (`(14,13,13)`, `(15,14,14)`, `(15,14,13)`, `(15,14,12)`, `(15,13,13)`, `(14,14,14)`, `(14,14,13)`) is done by the probe, not in Lean, and the references to earlier milestones eliminating the toric and two-full-head sub-cases are to other modules.

4. **Abstract ultrametric lemmas (`AddVal.ultrametric_nearest_point_profile`, `AddVal.same_head_blaschke_const_valuation`, `AddVal.off_two_prime_ratio_unit`) [Lean, about the module's own `AddVal` structure; never instantiated]:**
   For any `AddVal` $v$ on a field $K$:
   - if $z_0 \in S$ maximizes $v(z - \alpha)$ over a finite $S$, then $v(z - \alpha) = \min(v(z - z_0), v(z_0 - \alpha))$ for every $z \in S$. (The intended instance, $v_\pi$ at $\pi = 1 - \zeta_{2^k}$ on $\mu_{2^k}$ with $v_\pi(z - \alpha) = \min(2^{v_2(z - z_0)}, M_\alpha)$, is not formalized. The probe only checks, at the three points of $C$ in two $\mu_{16}$ examples, that the combinatorial valuations fit this shape for some $(z_0, M)$: a consistency check, not a verification.)
   - if $\sigma$ preserves $v$, $v(r) \ne 0$ and $v(z) = 0$, then $v\big((z - r)(z - \sigma(r)^{-1})\big) = \min(v(r), v(r^{-1}))$, independent of $z$.
   - `off_two_prime_ratio_unit` **assumes** that $v(z - \alpha)$ is constant on $C$ (hypothesis `hconst`). Its first conclusion, $v\big((z_2 - \alpha)/(z_1 - \alpha)\big) = 0$ for $z_1, z_2 \in C$, is an immediate restatement of that hypothesis; the second conclusion (if also $v(\alpha) \ge 0$ and distinct points of $S$ differ by $v$-units, then $v(z - \alpha) = 0$ on $C$ when $|C| \ge 2$) has content. That constancy holds for an actual pencil at primes $\mathfrak{p} \nmid 2$ is a written argument.

## Honesty Boundary

- **Kernel-checked:** all 15 public theorems compile against Mathlib-only imports with 0 `sorry`, 0 warnings, and `#print axioms` $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$.
- **Scope:** the self-reciprocity theorems are characteristic-zero statements over `ℂ`. Transferring non-toric partial pencils from the designated primes $p_1$, $p_2$ to $\mathbb{C}$ requires extending the unit-lattice / unit-ellipsoid transfer bounds to non-toric missing factors $N_P, N_Q$; those bounds are currently only written for toric-supported ratios (`mu64-unit-lattice-transfer.md` / `mu128-unit-ellipsoid-transfer.md`). Until that extension exists, nothing here constrains pencils over $p_1$ or $p_2$.
- **Not an exclusion even over $\mathbb{C}$:** the results restrict the missing roots (on $S^1$, or same-head Blaschke pairs); they do not rule such pencils out. On small $\mu_{16}$ ($m = 4$), genuine non-toric `(4, 3, 3)` partial pencils with $|\alpha| = |\gamma| = 1$, $\alpha, \gamma \in \mathbb{Q}(\zeta_{16}) \setminus \mu_{16}$ do exist in $\mathbb{C}$, so the $|\alpha| = 1$ condition is sharp. `probe_quarter_non_toric_phase.py` checks two such examples in floating point: both missing roots have absolute value $1$ to within $10^{-9}$ and lie at distance more than $10^{-3}$ from every 16th root of unity (membership in $\mathbb{Q}(\zeta_{16})$ holds by construction, as $\alpha$ and $\gamma$ are rational expressions in 16th roots of unity).
- **Probe scope:** parts 1 and 3 of the probe are floating-point checks; part 2 is an exact enumeration of the 34 integer tuples (7 profiles) allowed by item 3. The probe does not test the Blaschke-pair statements.
