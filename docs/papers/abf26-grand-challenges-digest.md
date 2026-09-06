# ABF26 (ePrint 2026/680, rev. 3 of 2026-07-06) — exact definitions digest

Lane lit-recon (Fable, issue #164), 2026-09-06. Source: `https://eprint.iacr.org/2026/680.pdf`
fetched 2026-09-06 (860,052 bytes, PDF dated "July 6, 2026"; ePrint revision list: received
2026-04-07, last of 3 revisions 2026-07-06 with note "Updated KKH comparison and concrete
estimate of attacks. Added MCA lowerbound." — **no revision 4 exists as of 2026-09-06**).
Everything below is paraphrased into our own notation; section/lemma numbers refer to rev. 3.
Formulas were extracted twice (`pdftotext -layout` and `pypdf`); the few places where the two
disagreed are resolved and marked "confirmed". §11 lists what differs from the April-8 copy
some lanes have locally; §12 maps the better.codes leaderboard quantity onto these definitions.

Conventions in the paper: log is base 2; vectors `f ∈ Σ^n` are functions `[n] → Σ`;
`F_{<d}[X_1..X_m]` = individual degree ≤ d−1; `Δ_T(f,g) := Pr_{i←T}[f(i) ≠ g(i)]` (fractional,
restricted to `T ⊆ [n]`), `Δ = Δ_{[n]}`, `Δ_T(f, C) := min_{g∈C} Δ_T(f,g)`.

## 1. Codes (§2.3–2.4)

* **Code / distance / rate (Def 2.5).** `C ⊆ Σ^n`; `δ_min(C) := min_{f≠g∈C} Δ(f,g)`;
  `ρ(C) := log_{|Σ|}|C| / n`. Singleton (Lemma 2.6): `|C| ≤ |Σ|^{n(1−δ_min+1/n)}`; MDS iff
  `ρ = 1 − δ_min + 1/n`.
* **F-additive (Def 2.7).** `Σ = F^s` and `C` an `F`-linear subspace of `(F^s)^n`; `s = 1`
  is "F-linear".
* **List (Def 2.8).** For a received word `f : [n] → Σ` and `δ ∈ (0,1)`:
  `Λ(C, δ, f) := { g ∈ C : Δ(f,g) ≤ δ }` (a SET of codewords; non-strict `≤`).
  `|Λ(C, δ)| := max_{f ∈ Σ^n} |Λ(C, δ, f)|` (a NUMBER; the paper only ever uses `Λ(C,δ)`
  inside `|·|`, i.e. as the worst-case list size over ALL received words in `Σ^n`).
  Monotone: `δ_1 < δ_2 ⇒ |Λ(C,δ_1)| ≤ |Λ(C,δ_2)| ≤ |C|`.
* **Interleaving (Def 2.9).** `C^{≡m} := { (u_1,…,u_m) : each u_i ∈ C } ⊆ (Σ^m)^n`, viewed as
  an `m × n` matrix over `Σ` with alphabet `Σ^m`, block length `n`. So for `C^{≡m}` a received
  word is `f = (f_1,…,f_m) ∈ (Σ^m)^n`, and a codeword `(u_1..u_m)` is in `Λ(C^{≡m}, δ, f)` iff
  the number of COLUMNS `i` with `(u_1(i),…,u_m(i)) ≠ (f_1(i),…,f_m(i))` is `≤ δn`.
  Trivial: `|Λ(C,δ)| ≤ |Λ(C^{≡m},δ)| ≤ |Λ(C,δ)|^m`.
* **Lemma 2.10 ([GGR11]).** `δ ∈ [0, δ_min)`, `η := δ_min − δ`, `b := ⌈δ/η⌉`,
  `r := ⌈log(δ_min/η)⌉`, any `m ≥ 1`: `|Λ(C^{≡m}, δ)| ≤ C(b+r, r) · |Λ(C, δ)|^r`
  (factor independent of `m`, blows up as `δ → δ_min`; binomial confirmed).
* **Reed–Solomon (Def 2.11).** `RS[F, L, k] := { f : L → F | ∃ f̂ ∈ F_{<k}[X], ∀x∈L: f̂(x) = f(x) }`,
  `n := |L|`, `ρ := k/n`, `δ_min = (n−k+1)/n = 1 − ρ + 1/n` (MDS). Codewords are functions on
  `L` via a fixed bijection `[n] ↔ L`.
* **Smooth domain (Def 2.12).** `L ⊆ F` is *smooth* iff `L` is a multiplicative COSET of a
  subgroup `H ⊆ F^*` whose order is a power of two. (The intro's informal phrasing says
  "multiplicative subgroup of size a power of two"; Def 2.12 admits cosets.)
* **Interleaved RS (Def 2.13).** `IRS[F, L, k, s] := (RS[F, L, k/s])^{≡s}` — NOTE `k` is the
  TOTAL message length; each row has degree `< k/s`, so `ρ(IRS) = k/(s·n)`.
* **Folded RS (Def 2.14–2.15, [GR08]).** `ω` is `(L,s)`-admissible iff `α ω^i ≠ β` for all
  `α,β ∈ L`, `0 ≤ i < s`; `FRS[F,L,k,s,ω]` maps `f̂` to `x ↦ (f̂(x), f̂(xω), …, f̂(xω^{s−1})) ∈ F^s`.
* **Subspace-design (Def 2.16, [GX13]).** `C : F^k → (F^s)^n` is `τ`-subspace-design if for
  every `r` and every subspace `A ≤ C` with `dim A ≤ r`: `(1/n) Σ_i dim A_i ≤ dim A · τ(r)`,
  `A_i := {a ∈ A : a_i = 0^s}`. Lemma 2.17: `min_r τ(r) ≥ ρ − 1/n`. Thm 2.18 ([GK16]): if
  `|F| > n`, FRS (and univariate multiplicity codes with `char F > k`) are `τ`-subspace-design
  with `τ(r) = sρ/(s−r+1)` for `r ∈ [s]`, `τ(r) = 1` otherwise.
* **Extension codes (§2.6).** Presentation `(B, F, e, ψ, φ)`: `B ⊆ F` via `ψ`, `[F:B] = e`,
  `φ : F → B^e` a `B`-linear iso. Extension code `C_F(v) := φ^{−1}(C_B(φ_1(v)), …, C_B(φ_e(v)))`.
  `δ_min(C_B) = δ_min(C_F)`; **Lemma 2.21 ([BCFW25] D.3):** `|Λ(C_F, δ)| = |Λ(C_B^{≡e}, δ)|`.

## 2. The two grand challenges (§1, verbatim structure, own notation)

Fix `C := RS[F, L, k]` with `L ⊆ F` a smooth domain, constant rate
`ρ(C) = k/|L| ∈ {1/2, 1/4, 1/8, 1/16}`, target `ε* = 2^{−128}`, and MCA taken w.r.t. the
family of LINES `{f_1 + γ f_2}_{γ∈F}` only.

* **Grand MCA challenge.** Determine the largest `δ*_C ∈ [0,1]` with `ε_mca(C, δ*_C) ≤ ε*`,
  assuming `|F|` large enough that such a `δ*_C` exists. A resolution = a value `δ*_C` PLUS a
  proof that `ε_mca(C, δ) > ε*` for every `δ > δ*_C`. Stated interest: every `(F, L, k)`,
  but "mostly" smooth `L`, `k ≤ 2^40`, `|F| < 2^256`. Table 1 says: when `|L|/|F| < ε*`,
  `δ*_C ≥ J(δ_min) − o(1)`; the open band is Johnson → capacity, where the paper calls
  `δ_min(C)` the "capacity" and `J(δ_min) := 1 − √(1 − δ_min)` the Johnson radius.
* **Grand list-decoding challenge.** Same `C`, a CONSTANT `m` (interleaving), determine the
  largest `δ*_C ∈ [0,1]` with `|Λ(C^{≡m}, δ*_C)| ≤ ε* · |F|` (`|F|` large enough that it
  exists). Resolution = `δ*_C` plus a proof that `|Λ(C^{≡m}, δ)| > ε*·|F|` for all `δ > δ*_C`
  (the PDF's displayed inequality writes `δ*_C` inside `Λ` where `δ` is meant). Efficient
  decoding NOT required. Motivation: soundness terms of the form `|Λ(C^{≡m}, δ)| / |F|`.
  So the LD object is the worst-case (over received words in `(F^m)^n`) column-Hamming list
  size of the `m`-interleaved code, compared with the budget `2^{−128}|F|`.

**Table 1 (known ladder for `ε_mca(C,δ)`, `C = RS[F,L,k]`, `n = |L|`):**
`δ = 0`: `= 1/|F|` (trivial); `δ < δ_min/2`: `≤ O(n)/|F|` [ACFY25; BCIKS20];
`δ = J(δ_min) − η`: `≤ n·poly(1/η)/|F|` [BCHKS25; Hab25; BCGM25; BCIKS20];
`δ ≈ δ_min − Ω(1/log n)`: `≥ n^{Ω(1)}/|F|` for large enough `F` [BCHKS25; KKH26; CGHLL26; Kam26].

## 3. Proximity gap / CA / MCA — exact quantifier structure (§4.1)

Line `L := {f_1 + γ f_2}_{γ∈F}` for words `f_1, f_2 ∈ (F^s)^n`; `p(L) := Pr_{g←L}[Δ(g,C) ≤ δ]`.

* **Proximity gap `ε_pg(C,δ)`:** for all `f_1,f_2`: `p(L) ≤ ε_pg` or `p(L) = 1`.
* **CA (Def 4.1).** For `δ_fld ≤ δ_int` in `(0,1)`:
  `ε_ca(C, δ_fld, δ_int) := max_{f_1,f_2 ∈ (F^s)^n} Pr_{γ←F}[ Δ(f_1 + γ f_2, C) ≤ δ_fld  ∧  Δ((f_1,f_2), C^{≡2}) > δ_int ]`.
  Proximity loss `ε := δ_int − δ_fld`; `ε_ca(C,δ)` means loss 0. Remark 4.2: distances are
  multiples of `1/n`, so `ε_ca(C, δ, δ+β) = ε_ca(C,δ)` for `β ∈ [0, 1/n)`.
* **MCA (Def 4.3).** For `δ ∈ (0,1)`:
  `ε_mca(C, δ) := max_{f_1,f_2 ∈ (F^s)^n} Pr_{γ←F}[ ∃ S ⊆ [n], |S| ≥ (1−δ)n :  Δ_S(f_1 + γ f_2, C) = 0  ∧  Δ_S((f_1,f_2), C^{≡2}) > 0 ]`.
  Read: `γ` is BAD iff there EXISTS some agreement set `S` (any subset of size `≥ (1−δ)n`, not
  necessarily the exact agreement set) on which `f_1 + γ f_2` coincides with some codeword
  but on which NO pair `(u_1,u_2) ∈ C²` coincides with `(f_1,f_2)` simultaneously. `ε_mca` is a
  NUMBER in `[0,1]` = worst-case (over the pair of words) fraction of bad `γ ∈ F`; the "bad
  parameter set" `B(f_1,f_2,δ) := {γ bad}` is not named in the paper but
  `ε_mca = max |B|/|F|` is the object that Jo/Chojecki call `B_C(E)/q`. No proximity-loss
  version of MCA is defined (Remark 4.4).
* **Fact 4.5.** `ε_pg ≤ ε_ca ≤ ε_mca`. Converse implications unknown.
* **Lemma 4.6 ([ACFY25] 4.10).** `δ < δ_min/2 ⇒ ε_mca(C,δ) = ε_ca(C,δ)`.
* **Thm 4.7 ([Jo26]).** For any F-additive `C`, `t ∈ N`, `δ`: `ε_mca(C^{≡t}, δ) = ε_mca(C, δ)`.
  (So the grand MCA challenge for IRS collapses to the base RS row; §6.4 uses exactly this.
  The April-8 revision had only `≤ t · ε_mca(C, δ)`, see §11.)
* **Line-decoding (Def 4.21, [GG25] 3.1).** `C` is `(δ, α, β)` line-decodable if for all
  `f_1,f_2` and every `U : F → C`, `Pr_γ[Δ(f_1+γf_2, U(γ)) ≤ δ] ≥ α` implies `∃ u_1,u_2 ∈ C`
  with `Pr_γ[U(γ) = u_1 + γ u_2] ≥ β`. **Thm 4.22:** `(δ, α, (n+1)/|F|)` line-decodable ⇒
  `ε_mca(C,δ) ≤ α`.

## 4. Lemma 4.16 (new in rev. 3): MCA error is at least linear in `n`

**Statement.** `C : F^k → F^n` linear, `δ ∈ (0, δ_min(C))`:
`ε_mca(C, δ) ≥ min{ ⌊δn⌋ / |F| , 1 }`.

**Construction (paraphrased).** `m := ⌊δn⌋`, `r := min{m, |F|}`. Fix an information set `I`
(`k` coordinates determining every codeword). Singleton gives `m ≤ n − k`, so pick
`D ⊆ [n] \ I` with `|D| = r` and distinct field elements `(γ_x)_{x∈D}`. Put `f_2 := 1_D`
(1 on `D`, 0 off `D`) and `f_1(x) := −γ_x` on `D`, `0` off `D`. For each `x ∈ D` take
`S_x := ([n] \ D) ∪ {x}` (`|S_x| ≥ n − m ≥ (1−δ)n`): `f_1 + γ_x f_2` vanishes on `S_x` (agrees
with the zero codeword), but any `u_2 ∈ C` agreeing with `f_2` on `S_x` vanishes on
`I ⊆ S_x \ {x}` hence is `0`, contradicting `u_2(x) = 1`. So all `r` values `γ_x` are bad.
Remark: the analogous CA / distance-preservation lower bounds hold only for `δ < δ_min/2`
([BCGM25] App. B); this MCA bound holds up to capacity.
**Consequence for the prize:** at any `δ`, `ε_mca ≤ 2^{−128}` forces `|F| ≥ 2^{128} ⌊δn⌋`,
i.e. the "`|F|` sufficiently large" clause is at least `n · 2^{128}` (up to the `δ` factor);
at `n = 2^30`, `δ ≈ 0.3` this is `|F| ≥ 2^{156.3}`.

## 5. Known list-decoding bounds (§3)

* **Johnson functions (Def 3.1).** `J_{q,ℓ}(δ) = (1 − 1/q)·(1 − √(1 − (q/(q−1))·((ℓ−1)/ℓ)·δ))`
  (the `(ℓ−1)/ℓ` factor confirmed); `J_q(δ) = lim_ℓ = (1−1/q)(1 − √(1 − qδ/(q−1)))`;
  `J(δ) = lim_q = 1 − √(1−δ)`.
* **Thm 3.2 ([Joh62]).** `|Λ(C, J_{q,ℓ}(δ_min(C)))| ≤ ℓ` for any `C ⊆ Σ^n`, `|Σ| = q`.
* **Cor 3.3 (MDS, incl. IRS).** `|Λ(C, 1 − √ρ − η)| ≤ 1/(2η√ρ)` for every `η > 0`.
  (Both extractions drop the radical in the denominator; the `√ρ` is fixed by the §6.4
  instantiation `1/(2η√ρ) = √2/(2η)` at `ρ = 1/2` and by the Johnson-radius computation.)
  GS99 decodes up to this radius; [CHK25] deterministically.
* **Thm 3.4 ([CZ25] B.5).** `τ`-subspace-design: `|Λ(C, 1 − τ(1/η) − η)| ≤ (1 − τ(1/η))/η`.
  **Cor 3.5** (FRS, `1/η < s`): `|Λ(C, 1 − ρs/(s − 1/η + 1) − η)| ≤ (s(1−ρ) + 1 − 1/η)/(η(s + 1 − 1/η))`;
  if `η ≥ √(3/s)` then `|Λ(C, 1−ρ−η)| ≤ 1/η`.
* **Thm 3.6 ([AGL24] 1.1, random domain).** `|F| ≥ n + k·2^{10ℓ/η}`, `L ← (F choose n)`:
  `Pr[ |Λ(C, (ℓ/(ℓ+1))(1−ρ−η))| ≤ ℓ ] ≥ 1 − 2^{−ℓn}`; with `ℓ = 2(1−ρ−η)/η` and
  `|F| ≥ n + k·2^{20(1−ρ−η)/η}`: `|Λ(C, 1−ρ−η)| ≤ 2(1−ρ−η)/η` w.p. `1 − 2^{−2n(1−ρ−η)/η}`.
* **Lemma 3.7 ([Eli57]).** `|Λ(C,δ)| ≥ Vol_q(δ,n)/q^{n−k}`, `Vol_q(δ,n) = Σ_{i≤⌊δn⌋} C(n,i)(q−1)^i`
  (averaging argument: some received word sees at least the expected list).
  **Cor 3.8.** `|Λ(C,δ)| ≥ q^{n(ρ − 1 + H_q(δ))} / √(8 n δ (1−δ))`, `H_q` the `q`-ary entropy
  (Def 2.2). For an extension code apply Lemma 2.21 + Cor 3.8 to the BASE code (superpolynomial
  lists at a smaller radius) [FS25].
* **Thm 3.9 ([ST20] generalized Singleton).** linear `C`, `|Λ(C,δ)| ≤ ℓ ⇒ |C| ≤ |F|^{n − ⌊((ℓ+1)/ℓ) δn⌋}`,
  hence `δ ≤ (ℓ/(ℓ+1))(1−ρ)`. **Thm 3.10 ([BDG24; AGL23]):** attaining
  `Λ(C, (ℓ/(ℓ+1))(1−ρ−η)) ≤ ℓ` at rate `ρ` needs `|Σ| ≥ 2^{α_{ℓ,ρ}/η}`. **Thm 3.11
  ([GLMRSW22]):** random linear codes near `ρ = 1 − h_q(δ)` have list `> ⌊h_q(δ)/(1−h_q(δ)−ρ) − ε⌋`.
* **RS-specific lower bounds.** Thm 3.12 ([BKR06] 2.2, extension fields):
  `RS[F_q, F_q, ⌊q^α⌋]`, `0<α<β<1`: some word has
  `|Λ(C, 1 − q^{β−1}, w)| ≥ q^{(α−β²) log q} = 2^{(α−β²)(log q)²}` (exponent confirmed).
  Thm 3.13 ([GHSZ02] Cor 20, PRIME fields): `RS[F_p, F_p, ⌊p^α⌋]` has a word with
  `|Λ(C, 1 − ((1−β)/α) p^{α−1}, w)| > Ω(p^{p^α β/2})`. Thm 3.14 ([JH01]): `|L| = j+1`,
  `ρ ≈ (j−1)/(j+1)`, `|Λ(C, 1/(j+1), w)| > j`. **Thm 3.15 ([KKH26] asymptotic form of
  Cor C.6):** for constants `ρ, c` there is `RS[F,L,k]` of rate `ρ` with `L ⊆ F^*` a subgroup
  of size `n = ms`, `m = 2^{⌊s/C − log s⌋}`, `C := 2(c+1)/H_2(ρ)`, and a word with
  `|Λ(C, δ_min − O_{ρ,c}(1/log n), w)| ≥ n^c`. Thm 3.16 ([CW07]): efficient list decoding
  beyond `δ = 1 − t/n` (`t` minimal with `C(n,t)/q^{t−k} ≤ 1`) solves discrete log in `F_{q^{t−k}}`.

## 6. Known CA / MCA bounds (§4.2–4.3, §5)

Upper bounds:
* Thm 4.8 ([AHIV17]): any linear `C`, `δ ≤ δ_min/3`: `ε_mca = ε_ca ≤ (nδ + 1)/|F|`.
* Thm 4.9 (RS, `δ_fld ≤ (1−ρ)/2`): (1) [BCIKS20 1.4] `ε_mca(C,δ_fld) ≤ n/|F|`;
  (2) [BCHKS25 1.3] for `δ_min/3 ≤ δ_fld < δ_int`:
  `ε_ca(C, δ_fld, δ_int) ≤ max{ (1−ρ−δ_fld)/(δ_fld(1−ρ−2δ_fld)|F|) , δ_int/((δ_int−δ_fld)|F|) }`.
* Thm 4.11 (any linear `C`, "1.5-Johnson" `δ ≤ 1 − (1 − δ_min + η)^{1/3}`):
  [GKL24] `ε_mca(C,δ) ≤ ((n+6)/η + 2/(η(√[3]{1−δ_min+η} − √(1−δ_min+η)))) / |F| = O(n/(η|F|))`;
  [BGKS20 3.2] `ε_ca(C, δ, δ+η) ≤ 2/(η²|F|)` (confirmed). [BCGM25]: MCA for all linear codes
  under polynomial generators `f_0 + G(γ) f_1`.
* **Thm 4.12 ([BCHKS25] 4.6, RS up to Johnson).** `ρ_+ := ρ + 1/n`, `δ < 1 − √ρ_+ − η`,
  `m := max{⌈√ρ_+/(2η)⌉, 3}`:
  `ε_mca(C,δ) ≤ (1/|F|)·[ (2(m+½)^5 + 3(m+½)δρ_+)/(3ρ_+^{3/2}) · n + (m+½)/ρ_+^{1/2} ] = O_ρ(n/(η^5|F|))`.
* Thm 4.13 ([GG25] 4.9): `τ`-subspace-design: `ε_mca(C, 1 − τ(t+1) − 3/(2t)) ≤ (tn + 4t²)/|F|`.
  Thm 4.14: FRS with `s > 16/η²`: `ε_mca(C, 1−ρ−η) ≤ 2n/(η|F|) + 24/(η³|F|)`.
* Thm 4.15 ([GG25] 5.15, random domain, PRIME `p > c_2 n`, `η > c_1 n^{−1/9}`):
  `Pr_L[ ε_mca(C, 1−ρ−η) ≤ (2n(1−ρ) + O(1/η⁴))/(η|F|) ] ≥ 2/3`.

Lower bounds / limitations:
* Lemma 4.16 (above).
* **Thm 4.17 ([KKH26]).** For every `c > 0`, `ρ ∈ (0,1/2)`: some power-of-two `n`, PRIME
  `|F| = poly(n)`, SMOOTH `L`, `|L| = n`, with `ε_ca(C, 1 − ρ − Θ(1/log n)) ≥ n^c/|F|`.
  (Hence any general asymptotic CA statement must stay `Ω(1/log n)` below capacity — this
  is the pre-existing Table 1 ceiling; it is an EXISTENCE statement over `(n, F)`.)
* **Thm 4.18 ([CS25] 3, base-field domains).** `B ⊆ F`, `L ⊆ B`, `n = |L|`, `δ ∈ (0, 1−ρ)`:
  `ε_ca(C,δ) ≥ 1 − |F| · |B|^{n(1−ρ−δ)} · g(δ(1−δ)n²/|B|) / C(n, δn)`, where `g(x) = e^x` for
  `x ≤ 3/2` and `g(x) = e^{2√x}/√(2π⌊√x⌋)` otherwise (confirmed); bound is `≈ 1` once
  `H_{|B|}(δ) ≳ 1 − ρ + (log_{|B|}|F| + log_{|B|} g(·))/n`, i.e. at the Elias radius of the
  base code.
* Thm 4.19 ([BCHKS25] 1.7): char 2, `δ_min = 15/16`, `n = |F|^{(1+ε)/2}`:
  `ε_ca(C, J(δ_min), J(δ_min) + 1/8 + 1/n) ≥ n^{2(1−ε)}/|F|` — the "error jump at Johnson"
  (`n²/|F|` vs `n/|F|` below it), char 2 only; the paper explicitly leaves prime-field smooth
  domains open here.
* Lemma 4.20 ([DG25] 2.5): `ε_ca(C,δ) ≥ ((q−1)/q)·Pr_{u←F^n}[Δ(u,C) ≤ δ]` for `δ` below the
  covering radius.
* **§5 transfers.** Thm 5.1 ([GCXK25] 3): `|Λ(C,δ)| ≤ L ⇒ ε_mca(C, 1 − √(1−δ+η)) ≤ L²(δn + 1/η)/|F|`
  (√-loss: LD at capacity `1−ρ` gives MCA only at Johnson `1−√ρ`). Thm 5.2 ([BCHKS25] 1.9):
  `ε_ca(C, δ + 2/n, 1−ρ−1/n) < 1/(2n) ⇒ |Λ(C,δ)| < |F|`. Thm 5.3 ([CS25] 2): with
  `C^+ := RS[F,L,k+1]`, `δ ∈ (0, δ_min)`, `η ∈ [0,1)`: if `ε_ca(C,δ) ≤ η·(1/k − n/(k|F|))` then
  `|Λ(C^+, δ)| ≤ ⌈ |F| · ε_ca(C,δ) / (1−η) ⌉` (same radius `δ`, ceiling; confirmed).
  Thm 5.4 ([BGKS20] 3.3): char 2, full domain, `ρ = 1/8`: `ε_ca(C, 1 − ρ^{1/3}) ≥ 1 − 1/|F|`
  though the Johnson list at 0.55 is `≈ 40` — LD ⇏ CA in general (full-domain counterexample).

## 7. Toy protocol and the attack tables (§6, rev. 3 additions)

* **Construction 6.2 `T[C,t]`.** Verifier holds `(v, μ_1, μ_2)`, oracle access to
  `f_1, f_2 ∈ (F^s)^n`; sends `γ ← F`; prover sends message `g ∈ F^k` (honest: `f_1 + γ f_2`
  as messages); verifier spot-checks `t` random positions of `C(g) = f_1 + γ f_2` and the
  linear constraint. Round-by-round knowledge errors (Lemma 6.8, used in §6.4):
  `( ε_mca(C,δ) + |Λ(C^{≡2},δ)|/|F| ,  (1−δ)^t )`, optimised over `δ`. This is the shape of
  the better.codes koalaIRS12 "reduction-error threshold" (§12).
* **Lower bounds on soundness (Lemmas 6.12, 6.13).** If `|Λ(C^{≡2},δ)| < |F|` the soundness
  error of the simplified single-round Construction 6.9 is at least
  `max{ |Λ(C^{≡2},δ)| / (|F| + 2|Λ(C^{≡2},δ)|) ,  ε_ca(C,δ) }`.
* **§6.4 setting.** `B = F_q`, `q = 2^31 − 2^24 + 1` (KoalaBear), `F = B^6` (sextic, `|F| ≈ 2^186`),
  total `k = 2^20`, `s·n = 2^21` so `ρ = 1/2`, `t = 128`; IRS instantiation
  `C = IRS[F,L,k,s]`, `L ⊆ B` smooth, `|L| = n = 2^21/s`. Upper bound via Thm 4.7 + 4.12 +
  Cor 3.3: at `t = 128` provable soundness caps at `(1/√2)^{128} = 2^{−64}` (Table 2, all `s`);
  enforcing 128 bits needs `t ≈ 259` (Table 3, e.g. `s = 1`: `η ≈ 2^{−8.57}`, 171.9 KiB).
* **Table 4 (Elias lower bound, IRS).** Apply Cor 3.8 to the BASE code `RS[B, L, k/s]` (list of
  `C^{≡2}` ≥ list of `C` ≥ list of base code by Lemma 2.21/Def 2.13), plug into
  `x/(|F|+2x)`; smallest `δ*` at which this proved soundness error is `≥ 2^{−128}`:
  `δ* = 0.468` for `s = 2^0..2^9`, `0.469 (2^10)`, `0.470 (2^11)`, `0.472 (2^12)`; the
  corresponding proved error at `t = 128` is `2^{−116.49}`…`2^{−117.86}`. Object bounded:
  `|Λ(RS[F_q, L, k/s], δ)|` over the base field, hence `|Λ(C^{≡2},δ)|` — an UPPER bound on
  the Grand-LD `δ*` for this profile (and on any protocol-level `δ`), NOT on `δ*_{MCA}`.
* **Table 5 (antipodal KKH, Cor C.7).** Same base code, subgroup image `G` of size `s' = 2^7`
  (`n = m·2^7`), `r = 64`: `|Λ(C, δ_min − (rm−k+1)/n)| ≥ C(64,32) ≈ 2^{60.7}`, giving
  `δ* = 0.492` at every `s`, proved error `2^{−125.14}` (below `2^{−128}` target only at
  `t = 131`). Object bounded: base-code list size at radius `≈ 1/2 − 1/2^7`.
* **Table 6 (CA lower bound, Thm 4.18 embedded row-wise: `ε_ca(C,δ) ≥ ε_ca(RS[F,L,k/s],δ)`).**
  `δ* = 0.468 (s ≤ 2^7), 0.469 (2^8, 2^9), 0.471 (2^10), 0.475 (2^11), 0.480 (2^12)`. Object
  bounded: `ε_ca` hence `ε_mca` of the profile — an UPPER bound on the Grand-MCA `δ*` for the
  KoalaBear-sextic profile. The [KKH26] `ε_ca` bound (Lemma C.1) is NOT applicable here
  because no large useful family `F` with big `Λ_F` is known for this field.
* **FRS instantiation (Tables 7–9).** Upper bounds via Thm 3.4/4.13 (`s ≥ 2^5` needed;
  128 bits at `t = 563 (s=2^5)` … `139 (s=2^12)`); Elias lower bound `δ* = 0.468 (s=1), 0.484,
  0.492, 0.496, 0.498, 0.499, 0.499, 0.500 (s ≥ 2^7)`.

## 8. Appendix C — concrete [KKH26] restatements (the antipodal construction)

Setting throughout: `L ⊆ F` smooth, `n = |L| = m·s`, `ψ : x ↦ x^m` maps `L` onto the smooth
subgroup `G`, `|G| = s`.
* **Lemma C.1 (CA lower bound).** `F` a family of `r`-subsets of `G`, `(r−2)m < k ≤ (r−1)m`,
  `Λ_F := { Σ_{α∈S} α : S ∈ F }`: `ε_ca(RS[F,L,k], 1 − r/s) ≥ |Λ_F|/|F|`. Witness:
  `f_0 = x^{rm}`, `f_1 = x^{(r−1)m}`; for `γ = Σ_{α∈S} α`, `u_S := V̂_S(x^m) − f_0 − γ f_1` has
  degree `≤ (r−2)m < k` and agrees with `f_0 + γ f_1` exactly on `ψ^{−1}(S)` (`rm` points).
* **Lemma C.2 ([KKH26] Lemma 1).** `G ≤ F_q^*` prime `q`, `|G| = s` a power of two,
  `q > s^{s/2}`, `1 ≤ r ≤ s/2`, `F` = all `r`-subsets: `|Λ_F| ≥ 2^r · C(s/2, r)`.
* **Def C.3 / Claim C.4.** `F` is `(G, r, q)`-useful if all `S ∈ F` share the first `q`
  elementary symmetric values `λ_1..λ_q`; then `V̂_S(Y) = Σ_{i≤q} (−1)^i λ_i Y^{r−i} + p_S(Y)`,
  `deg p_S ≤ r−q−1`.
* **Lemma C.5 (LD lower bound).** `F` `(G,r,q)`-useful, `(r−q−1)m < k ≤ rm`: some word
  `f := Σ_{i≤q} (−1)^i λ_i x^{(r−i)m}` has `|Λ(RS[F,L,k], 1 − r/s, f)| ≥ |F|` (codewords
  `u_S := V̂_S(x^m) − f`, distinct for distinct `S`).
* **Cor C.6.** `1 ≤ r < s`, `(r−1)m < k ≤ rm`: `|Λ(C, δ_min − (rm − k + 1)/n)| ≥ C(s, r)`.
* **Cor C.7 (antipodal).** `s` even, `(r−2)m < k ≤ rm`: `|Λ(C, δ_min − (rm−k+1)/n)| ≥ C(s/2, r/2)`
  (`r` even) or `C(s/2 − 1, (r−1)/2)` (`r` odd) — from pairs `{α, −α}` sharing sum 0 (or `α_0`).

## 9. Open directions listed (§7)

MCA for non-polynomial codes; characterising degenerate codes; tightness of Lemma 2.10 for
interleaving; subspace-design alphabet `s = O(1/η²)` (inherent over algebraically closed fields
[BCDZ26 1.11]); MCA for univariate power combinations `Σ γ^i f_i`; derandomising the random-
domain RS results (Thm 3.6 / 4.15) toward structured `L`.

## 10. What changed rev. 2 → rev. 3 (for the ledger)

Only: Lemma 4.16 (§4 above), the updated KKH comparison (Thm 3.15 proof, App. C Lemmas C.1–C.5,
Cors C.6–C.7), and the concrete attack tables 4–6 and 9. Challenge statements, rates, `ε*`,
smooth-domain and `|F|` clauses are unchanged from rev. 2.

## 11. Revision differences that matter (April-8 copy vs rev. 3)

The orchestrator's local PDF (`/Users/shawwalters/Desktop/2026-680.pdf`, first page dated
April 8, 2026; text dump in the scratchpad as `lit/abf26-2026-680.txt`) is an EARLIER revision.
Differences found by diffing the two text dumps:

| item | April-8 copy | rev. 3 (2026-07-06) |
|---|---|---|
| interleaving vs MCA | Lemma 4.7: `ε_mca(C^{≡t}, δ) ≤ t · ε_mca(C, δ)` | **Thm 4.7 ([Jo26]): equality** `ε_mca(C^{≡t}, δ) = ε_mca(C, δ)` |
| MCA lower bound linear in `n` | absent | **Lemma 4.16** (§4 above) |
| capacity-side CA ceiling | Thm 4.17 = [CS25] Cor 1 | Thm 4.17 = [KKH26] (prime field, smooth `L`); [CS25] moved to Thm 4.18 |
| KKH restatements | absent | Appendix C (Lemmas C.1–C.5, Cors C.6–C.7) |
| attack tables | Tables 4–5 were the FRS soundness tables | Tables 4–6 (IRS Elias / antipodal-KKH / CA) and Table 9 (FRS Elias) added; FRS soundness tables renumbered 7–8 |
| challenge statements, rates, `ε*`, smooth-domain and `|F|` clauses | identical | identical |

Anyone quoting "Lemma 4.7" with the factor `t` is quoting the superseded revision; the
current statement is an equality, so the IRS profile's MCA term is exactly the base RS
code's MCA error (this is what the better.codes `certifiedGammaError` reduction uses).

## 12. How the public leaderboard quantity maps onto these definitions

`proximity-prize/proximity-prize` (`ProximityPrize/Benchmark/TargetLower.lean`, verifier profile
`irs-reduction-threshold-v10`) certifies, at an exact rational radius `δ = P/Q`,
`ToyProblem.Impl.IRS.certifiedGammaError k s L δ ≤ 2^{−128}`, and ArkLib
(`ArkLib/ProofSystem/ToyProblem/Impl/IRS.lean` @ `e651978`, `coe_certifiedGammaError`) states
this quantity is EXACTLY
`ε_mca(IRS[F,L,k,s], δ) + |Λ((IRS[F,L,k,s])^{≡2}, δ)| / |F|`
with `mcaError (AffineLineGenerator F)` = Def 4.3 over lines and `Code.Lambda` = Def 2.8. The
profile is `F = KoalaBear^6` (`|F| = p^6 ≈ 2^{185.93}`, `p = 2^31 − 2^24 + 1`), `L` = the
`2^18`-element NTT subgroup of `F_p^×` embedded in `F` (smooth per Def 2.12), `k = 2^20`,
`s = 8` (base RS dimension `2^17`, rate `1/2`), `t = 128`. The displayed score is only the
induced spot-check floor `−log_2((1−δ)^{128})`, i.e. `δ = 1 − 2^{−bits/128}`. So a lower-track
entry at `b` bits is a machine-checked statement `δ*_C ≥ 1 − 2^{−b/128}` for the combined
MCA-plus-list error of Lemma 6.8 at this one code — the object of the grand MCA challenge plus
the `m = 2` list term of the grand LD challenge, at budget `2^{−128}`, on one smooth-domain
instance. The upper track certifies `winningSetDensity(δ) > 2^{−128}` for every admissible
`δ ≥ i/2^18` (Definition 6.11 winning-set soundness of Construction 6.9).
