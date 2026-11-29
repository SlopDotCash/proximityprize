# Heath-Brown–Konyagin (2000) Stepanov Method for Multiplicative Subgroups

This note records a self-contained Lean 4 formalization of the **Heath-Brown–Konyagin (2000) Stepanov polynomial method** for multiplicative subgroups $H \le \mathbb{F}_p^\times$ of prime fields $\mathbb{F}_p = \mathrm{ZMod}\, p$. It proves, with explicit constants and for every prime $p$ and every subgroup with $|H|^3 \le p^2$:

- the additive-energy bound $E_+(H) \le 53\,|H|^{5/2}$, and
- the exponential-sum bound $\left|\sum_{h \in H} e_p(ah)\right| \le 2809^{1/8}\, p^{1/4} |H|^{3/8}$ for $a \ne 0$, which is nontrivial exactly when $|H| > 2809^{1/5} p^{2/5} \approx 4.90\, p^{2/5}$.

The second statement is **one of the two bounds** of [HBK00, Theorem 1], namely $G(a) \ll k^{5/8} p^{5/8}$ in Gauss-sum notation ($k = (p-1)/|H|$). The other bound of that theorem, $G(a) \ll k^{3/8} p^{3/4}$, i.e. $|S| \ll p^{1/8} |H|^{5/8}$ (the one that is nontrivial down to $|H| \gg p^{1/3}$), is **not** formalized.

## Formalized Module & Reproduction

- **Lean module:** [`HeathBrownKonyaginStepanov.lean`](../../../ArkLib/Research/ProximityGap/Frontier/HeathBrownKonyaginStepanov.lean) (`Mathlib`-only imports; no `sorry`, no custom axioms; each of the 8 headline theorems has a `#print axioms` report contained in `{propext, Classical.choice, Quot.sound}`).
- **Numerical probe:** [`probe_hbk_stepanov.py`](../../../scripts/probes/probe_hbk_stepanov.py) (`python3 -B scripts/probes/probe_hbk_stepanov.py`). It sweeps the 11 primes $p \in \{101, 199, 307, 401, 509, 641, 769, 1009, 1201, 1601, 2017\}$ and every subgroup order $t \mid p-1$ with $t^3 \le p^2$: 1,183 coset-incidence checks, 146 additive-energy checks, and 60 exponential-sum checks (the last only for $p \le 769$). It also re-checks the integer side conditions of the $t = 2^{30}$ certificate. The probe does **not** exercise the root-multiplicity lemma or the linear-independence lemma, and its "production" check is arithmetic on the certificate parameters, not a count inside a 158-bit field.

## Kernel-Checked Theorems

All statements live in `ProximityGap.HeathBrownKonyaginStepanov` and are unconditional theorems over `ZMod p` with `[Fact p.Prime]`. Write $N_t(\gamma_1,\dots,\gamma_k) = \#\{z \ne 0 : (z+1)^t = 1 \text{ and } z^t \in \{\gamma_1,\dots,\gamma_k\}\}$.

| Theorem | Statement | Role |
|---|---|---|
| `rootMultiplicity_le_support_card_sub_one` | For $f \in \mathbb{F}_p[X] \setminus \{0\}$ with $\deg f < p$ and $a \ne 0$: $\mathrm{mult}_a(f) \le \lvert\mathrm{supp}(f)\rvert - 1$. | Sparse-polynomial root multiplicity bound. |
| `hbk_poly_linearIndependent` | If $1 \le B$, $AB \le t$ and $(A-1)+(B-1)t < p$, the polynomials $X^{a+bt}(X+1)^{ct}$ ($a<A$, $b<B$, $c<C$) are linearly independent over $\mathbb{F}_p$. | Nonvanishing of the Stepanov auxiliary polynomial. No hypothesis $t \mid p-1$ is used. |
| `hbk_stepanov_incidence_master_pairs` | For $t \ge 1$, $A,B,C,D \ge 1$ with $AB \le t$, $(A-1)+(B-1)t < p$, $D \le p$, $kD(2A+D-1) < 2ABC$ and any $\gamma,\delta : \mathrm{Fin}\,k \to \mathbb{F}_p$: $D \cdot \#\{z \ne 0, -1 : \exists i,\ z^t = \gamma_i \wedge (z+1)^t = \delta_i\} \le (A-1)+(B+C-2)t$. | Four-parameter Stepanov inequality for $k$ arbitrary pairs of $t$-th-power targets, using $L(f) = X(X+1)f'$. |
| `hbk_stepanov_incidence_master` | The case $\delta \equiv 1$: $D \cdot N_t(\gamma_1,\dots,\gamma_k) \le (A-1)+(B+C-2)t$. | Bound on $(H-1) \cap \bigcup_i c_i H$. |
| `hbk_coset_incidence_bound` | For $t \ge 1$ with $t^3 \le p^2$, $k \ge 1$ and any $\gamma : \mathrm{Fin}\,k \to \mathbb{F}_p$: $N_t(\gamma_1,\dots,\gamma_k)^3 \le 64\,k^2 t^2$. | $N \le 4(kt)^{2/3}$. For $t \le 64k^2$ this is the trivial bound $N \le t$; the Stepanov argument is used for $64k^2 < t$. |
| `hbk_production_mu2_30_single_coset_le` | For every prime $p \ge 2^{45}$ and every $c \in \mathbb{F}_p$: $\#\{z \ne 0 : (z+1)^{2^{30}} = 1 \wedge z^{2^{30}} = c\} \le 2{,}595{,}717$. | Explicit single-coset certificate ($A = D = 1{,}154{,}109$, $B = 930$, $C = 1{,}862$); the trivial bound is $2^{30}$. Both designated prize primes are $\ge 2^{45}$. |
| `hbk_additive_energy_bound` | For every subgroup $H \le \mathbb{F}_p^\times$ with $\lvert H\rvert^3 \le p^2$: $E_+(H)^2 \le 2809\,\lvert H\rvert^5$. | $E_+(H) \le 53\,\lvert H\rvert^{5/2}$, the HBK energy bound with an explicit constant. |
| `hbk_additive_charSum_bound` | For every subgroup $H \le \mathbb{F}_p^\times$ with $\lvert H\rvert^3 \le p^2$ and every $a \ne 0$: $\left\lVert\sum_{h \in H} e_p(ah)\right\rVert^8 \le 2809\, p^2 \lvert H\rvert^3$. | The $p^{1/4}\lvert H\rvert^{3/8}$ bound of [HBK00, Theorem 1]. Nontrivial iff $\lvert H\rvert > 2809^{1/5} p^{2/5}$; below $\sqrt p$ iff $2809\,\lvert H\rvert^3 < p^2$. |

## Mathematical Architecture

1. **Nonvanishing without Galois theory:** Group $\Phi(X) = \sum_{c < C} f_c(X)(X+1)^{ct}$ with $f_c(X) = \sum_{a<A,b<B} \lambda_{a,b,c} X^{a+bt}$ and take the minimal $c_0$ with $f_{c_0} \ne 0$; then $(X+1)^t \mid f_{c_0}$. Since $\deg f_{c_0} \le (A-1)+(B-1)t < p$ and $|\mathrm{supp}(f_{c_0})| \le AB \le t$, `rootMultiplicity_le_support_card_sub_one` forces $t \le \mathrm{mult}_{-1}(f_{c_0}) \le AB - 1 < t$, a contradiction.
2. **Differential vanishing:** Iterating $L(f) = X(X+1)f'$ preserves the monomial structure:
   $$L^m\!\left(X^{a+bt}(X+1)^{ct}\right) = Q_{t,a,b,c,m}(X)\, X^{bt}(X+1)^{ct}, \qquad \deg Q_{t,a,b,c,m} \le a + m.$$
   At any $z \notin \{0, -1\}$ with $z^t = \gamma_i$ and $(z+1)^t = \delta_i$, imposing $\sum_{a,b,c} \lambda_{a,b,c} [X^j]Q_{t,a,b,c,m} \gamma_i^b \delta_i^c = 0$ for all $i < k$, $m < D$, $j < A + m$ gives $\frac{1}{2}kD(2A+D-1)$ linear equations in $ABC$ unknowns and forces $(X-z)^D \mid \Phi$ whenever $D \le p$.
3. **Universal bound in $\mathbb{N}$:** For $64k^2 < t$ choose $D = \lfloor (t^2/k)^{1/3} \rfloor \ge 16$, $A = D$, $B = \lfloor t/D \rfloor \ge 4$, $C = \lfloor k(3D-1)/(2B) \rfloor + 1$. Then $B^2 < t$ and $Bt < p$ follow from $t^3 \le p^2$, and $N \le 4kD$, hence $N^3 \le 64 k^2 t^2$.
4. **Energy and exponential-sum transfer:** Partition $E_+(H) = t^2 + t \sum_{\gamma \in \Gamma} c(\gamma)^2$ by the values $\gamma$ of $z^t$, sort $c_0 \ge c_1 \ge \cdots$, apply $(j+1)c_j^3 \le 64t^2$, split at $K = \lfloor \sqrt{t} \rfloor$ and telescope $((j+1)^{1/3})^{-2} \le 3((j+1)^{1/3} - j^{1/3})$ to get $E_+(H) \le 53 |H|^{5/2}$. The fourth-moment identity $\sum_{x \in \mathbb{F}_p} |S(x)|^4 = p E_+(H)$ and $H$-invariance $S(au) = S(a)$ ($u \in H$) give $|H|\,|S(a)|^4 \le p E_+(H)$, hence $|S(a)|^8 \le 2809 p^2 |H|^3$.

## Scope & Honesty Boundary

- **Kernel-checked, unconditional:** the eight theorems in the table, exactly as stated there.
- **Not formalized:** the other bound of [HBK00, Theorem 1] ($|S| \ll p^{1/8}|H|^{5/8}$, the one that reaches $|H| \gg p^{1/3}$); the wider coset-incidence range of the literature for small $k$ (the Stepanov coset lemma is usually stated under $k\,t^4 \ll p^3$ and $k \ll t^2$, which for $k = 1$ allows $t$ up to about $p^{3/4}$; the Lean corollary `hbk_coset_incidence_bound` assumes the uniform $t^3 \le p^2$, and only the four-parameter master inequality is available beyond that); any multiplicative-character or Paley-type estimate.
- **No link to the prize definitions in this module:** every statement is about subgroups of $\mathbb{F}_p^\times$. Nothing in this file mentions Reed–Solomon codes, `mcaError`, bad scalars, or list sizes, and no proximity-gap or list-size consequence is derived here.
- **Relation to results already on `main`:** `_HBKPrizePrimeEnergy.lean` already proves the sharper production-scale bound $E_+(\mu_{2^{30}})^2 \le 128 \cdot (2^{30})^5$ at both certified prize primes (via `_HBKSpecialAuxiliaryAssembly.production_energy_sq_le_of_card`, for characteristic $\ge 2^{52}$). The new content here is the *general* statement (all primes $p$, all subgroups with $|H|^3 \le p^2$, arbitrary $k$ cosets and arbitrary coset pairs) and the exponential-sum corollary, with the weaker constant $2809$.
- **Named input on `main` is not discharged by this module as it stands:** `HBKEnergySupplyBound.lean` carries the HBK energy bound as the named literature input `HBKEnergyBound G C` ($E(G)^2 \le C\,|G|^5$ for a `Finset` $G$, with the energy `AdditiveEnergyRepBound.additiveEnergy`). `hbk_additive_energy_bound` proves that inequality with $C = 2809$, but for this file's own definition `subgroupAdditiveEnergy H`. No lemma identifying the two energy definitions is proved here, so `HBKEnergyBound` is not yet instantiated from this file; that bridge is the natural follow-up.
- **Production regime:** for $t = 2^{30}$ and $p \approx 2^{158}$ ($\log_p t \approx 0.19 < 2/5$) the exponential-sum bound is weaker than the trivial bound $|S| \le t$ and gives nothing. Only the incidence and energy statements apply there ($E_+(\mu_{2^{30}}) \le 53 \cdot 2^{75}$, against the trivial $2^{90}$). Nontrivial additive-character cancellation at that scale would need sum-product amplification (Bourgain–Glibichuk–Konyagin 2006), and the multiplicative-character / Paley discrepancy estimate discussed in `paley-character-averages-and-all-genus-mellin.md` remains open.

## Reference

- [HBK00] D. R. Heath-Brown and S. V. Konyagin, *New bounds for Gauss sums derived from $k$th powers, and for Heilbronn's exponential sum*, Quart. J. Math. 51 (2000), 221–235.
