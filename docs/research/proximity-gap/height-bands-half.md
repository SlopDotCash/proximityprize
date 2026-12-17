# Half-rate comparisons by grade and height at weight nine

The linear branch of weight nine and total jet degree at least eleven
admits a proper auxiliary at each of **723,198,750**, **723,206,598**
and **723,210,000** agreements. This is a computer-assisted written
branch result. The other weights, lower degrees, primary equation
and aggregate population check are separate requirements for a list
bound at any of these counts.

Use the [half-rate setup and width count](stopped-half.md#shared-parameters-and-width-count),
including scalar packing for positive interleaving width on any injective
grid over a prime field $p\ge P_{\rm BLS}$. Write $n=2^{30}$, $k=2^{29}$,
$D=k-1$, $\gamma=A-D+4$, $s=A/n$. The product $G$ of remaining
primitive last-slot factors has last degree one and hence is irreducible
over the function field. Write $\Delta$ for its discounted degree and
$\mu$ for its maximum grade $3t+2x$ with $t$ total jet degree and $x$
the length in positive slots. For each regular word fix $A$ hits $I_f$.
The forward orders at received marks satisfy
$\sum_{a\in I_f}g_a\le\Delta+\gamma$ by the separant.

## Full comparisons

Use Linear with order and caps
$$
 (m,W,v,c,C)=(5120000,3748800,6897440,695200,24155200).
$$
The caps constrain derivative weight, total jet degree, last degree
and grade. **Only** the degree-twelve high-grade full test lowers
$C$ to $24055200$. This leaves all population degree caps unchanged.

First take $d=12$ for all total degrees at least twelve. Then take
$d=11$ for exact degree eleven. Put
$B=dD-9+\gamma$ and $e=\Delta+9-dD\ge0$. In each row use three
full comparisons in the following cases.

1. At $e\ge E$ use the indicated extra slope $\sigma_E$, satisfying
   $D\sigma_E\le\gamma+E$, and lower grade $3d$.
2. At $\mu\ge\mu_*$ use lower grade $\mu_*$ and extra slope $1/3$.
3. If every distribution on these words gives hit probabilities $p_a$
   with $\sum_a(p_a-s)^2\ge nV$, use the
   [weighted full comparison](stronger-linear-half.md#two-preimages-per-positive-tuple)
   with lower grade $3d$ and extra slope $1/3$.

| $d$ | $E$ | $\sigma_E$ | $\mu_*$ | $V$ | Stop $J$ |
|---:|---:|---:|---:|---:|---:|
| 12 | 500000000 | $5/4$ | 47 | $1/8500$ | 180000 |
| 11 | 1030000000 | $9/4$ | 49 | $1/3700$ | 160000 |

If the actual total degree exceeds twelve, a term of maximum total
degree gives $e\ge D$ in the first row, which exceeds its $E$.
Thus any remaining case of that row has exact degree twelve.
The degree-eleven threshold exceeds $D$ and is used only on exact
degree eleven. For the remaining low-variance case fix a distribution
with $\sum_a(p_a-s)^2\le nV$.

## Stopping on an excess interval

Apply the [signed quotient inequality](stopped-quotient.md#the-signed-inequality)
with cutoff $mA-j(B+e)$ and local order $(m-jg_a)_+$ at step $j$.
Write $Z$ for the source jet count, $T=mZ$ and $S$ for the signed
source dimension less the initial enlarged ranks, as in the
[original comparison](stopped-half.md#three-stopped-comparisons).
On a rectangle $u\le e\le v_e$, $\mu_-\le\mu\le\mu_+$, use lower
grade $\mu_-$ and extra slope $\sigma$ with $D\sigma\le\gamma+u$
in the width loss $\mathcal L_J$ through step $J$. If no proper
comparison succeeds before step $J$, then
$$
 S\le\mathcal L_J+S_J-R_J
$$
where $S_J$ is the terminal global dimension and $R_J$ the sum of
the terminal enlarged local ranks.

Write $(W_1,v_1,c_1)=(W-9J,v-dJ,c-J)$. On these caps with grade
cap $C-J\mu_-$ put
$$
 F(e)=\sum_{\text{jets}}(mA-J(B+e)+W_1-Dt)_+ .
$$
This bounds $S_J$ above by enlarging the support and using the maximum
derivative weight. On the same three caps with the smaller grade cap
$C-J\mu_+$ let $r(g)$ be the enlarged local rank at $(m-Jg)_+$.
The [triangular equality](triangular-contact.md#formula) applies
because at fixed $t$ the grade cap gives an upper bound on $x$,
and translation of the ordinate preserves the support.
Hence $R_J\ge\sum_a r(g_a)$ by subspace inclusion.

Set
$$
 H_u=(B+u)/A,\qquad
 \lambda=\frac{n(F(u)-F(v_e))}{T(v_e-u)}>0 .
$$
Convexity gives $S_J\le F(u)-T\lambda(e-u)/n$. For centre $h$ and
penalty $K>0$ the verifier checks
$$
 \frac{nr(g)+S-\mathcal L_J-F(u)}{T}
 +\lambda\big[p(g-h)+s(h-H_u)\big]+K((p-s)^2-V)>0
 \qquad(g\in\mathbb N,\ 0\le p\le1).
$$
Indeed the average of the bracket at $(g_a,p_a)$ is
$(\sum_a p_ag_a-B-u)/n\le(e-u)/n$. This uses $\sum_a p_a=A$
and explains the shift of $H_u$ when the lower excess endpoint is
positive. The penalty has nonpositive average, so the test contradicts
the signed inequality. All words obey the same contact constraints,
including those of probability zero. Each rectangle is chosen by
the fixed equation. Only one proper auxiliary is charged.

For each $g$ minimize at $s-\lambda(g-h)/(2K)$ clipped to $[0,1]$.
The verifier checks every integer through $\lceil m/J\rceil$, including
zero. Thereafter the rank vanishes and the expression is nondecreasing
for each fixed $p$. For each terminal support it also checks that
at order $5v_1+1$, above all triangular orders, the rank equals that
order times the jet count less the total degree moment.

## Parameters and direct checks

Use both grade intervals 36–43 and 44–46 for degree twelve on each row.

| Excess in millions | $\sigma$ | $K/10^6$ | $h$ |
|---|---:|---:|---:|
| 0–250 | $1/3$ | 70 | $19/2$ |
| 250–500 | $4/5$ | 60 | $99/10$ |

At degree eleven use $K=70000000$. The last three columns give
$100h$ as integers. The first of these columns applies to three
separate grade intervals 33–36, 37–39 and 40–42.

| Excess in millions | $\sigma$ | 33–42 | 43–45 | 46–48 |
|---|---:|---:|---:|---:|
| 0–100 | $1/3$ | 880 | 890 | 916 |
| 100–200 | $1/2$ | 890 | 898 | 920 |
| 200–350 | $2/3$ | 900 | 905 | 928 |
| 350–550 | $9/10$ | 914 | 918 | 939 |
| 550–800 | $4/3$ | 935 | 943 | 961 |
| 800–1030 | $9/5$ | 974 | 976 | 981 |

The [verifier](../../../scripts/probes/fourth_order_lists/height_bands_half.py)
recomputes the six full comparisons and all 34 rectangles directly
at each agreement count. The following are floors of normalized
margins. The full tests are listed in order of large excess, high
grade and weighted comparison.

| Agreements | Full degree 12 | Full degree 11 | Minimum stopped |
|---:|---:|---:|---:|
| 723198750 | 3099 / 1172 / 881 | 746 / 261 / 2169 | 373 |
| 723206598 | 10797 / 8883 / 8578 | 8443 / 7977 / 9865 | 7392 |
| 723210000 | 14133 / 12225 / 11915 | 11779 / 11321 / 13202 | 10434 |

The stopped minimum in each case is attained at degree eleven,
grades 33–36, excess 0–100 million and contact eight.

~~~sh
python3 -B scripts/probes/fourth_order_lists/height_bands_half.py
~~~

Inside the agreement-dependent patch context of a half-rate replay,
call `height_bands_half.weight_nine()` for the degree-twelve and
degree-eleven weight-nine comparisons. Keep the separate degree-ten
test and the enclosing population calculation.
