# From operational lines to affine spaces without a probability loss

Let $C\le A^I$ be a linear code over a field $F$ of order $q$, with $A$
an $F$-vector space. Choose any family of admissible supports, for example
all $S\subseteq I$ with $|S|\ge T$. Write $K_S$ for the subspace of words
whose restriction to $S$ lies in the restriction of $C$.

A scalar $z$ is bad for $(a,b)$ if, for **one and the same** admissible $S$,

$$
a+zb\in K_S,\qquad \{a,b\}\not\subseteq K_S.
$$

Other large supports may admit a joint explanation. Assume at most $P$
scalars are bad for each pair. Then at most a fraction $P/q$ of $x\in F^s$
have an admissible $S$ with

$$
u_0+\sum_{j=1}^s x_j u_j\in K_S,\qquad
\{u_0,\ldots,u_s\}\not\subseteq K_S.
$$

This holds for every $s\ge 0$. It includes uniform linear combinations
by choosing $u_0=0$. For $s\ge1$, padding an arbitrary pair with zero
directions proves equality of the worst affine-space and line errors.
There is no restriction on a list budget or the product of two budgets.

## Proof by accumulating directions

The bound is immediate if $P\ge q$. Otherwise **every** pair $(a,b)$
admits a scalar $z$ such that for all admissible supports simultaneously,

$$
a+zb\in K_S\quad\Longleftrightarrow\quad a,b\in K_S.
$$

The reverse implication uses linearity. Starting with $v=0$, replace $v$
by $v+z u_j$ for $j=1,\ldots,s$, choosing such a $z$ for each new pair.
At the end, $v=\sum_j c_j u_j$ lies in $K_S$ exactly when every direction
$u_1,\ldots,u_s$ does. In particular there is no union bound over supports.

For fixed $x$ write $a=u_0+\sum_j x_j u_j$. If $x+zc$ is bad on $S$,
then $a+zv\in K_S$ and $v\notin K_S$. Indeed membership of $v$ would
give membership of every direction and then of $u_0$. So each such $z$
is bad for $(a,v)$, yielding at most $P$ choices. For uniform independent
$x,z$, the vector $x+zc$ is uniform even when $c=0$. Averaging gives
the claim, including the case of dependent directions.

## What Lean proves

[OperationalSubspaceEscape](../../../ArkLib/Research/ProximityGap/Frontier/OperationalSubspaceEscape.lean)
folds a basis of the coefficient space to avoid any family of proper
subspaces with the pair property. The family may be infinite.
[OperationalLosslessLift](../../../ArkLib/Research/ProximityGap/Frontier/OperationalLosslessLift.lean)
applies this to the kernels of the projected quotient maps. Its
`affine_bad_density_le` and `mcaError_affineSpace_le` prove the upper
bound for the canonical `IsMCA` size threshold and arbitrary module code.
For finite alphabets, `mcaError_affineSpace_eq_line` proves equality by
padding. The combined `mcaError_affine_interleaved_eq_line` handles all
positive input dimensions and nonempty finite output widths in one step. The earlier
[affine-space estimate](../../../ArkLib/Data/CodingTheory/ProximityGenerator/AffineGenerator.lean)
has denominator $q-1$. Output interleaving is a separate variable, treated
by `ProximityGap.epsMCA_interleaved_eq`. The scalar line
estimate itself is unchanged.

## Comparison with the zero-OOD argument

Hertner's [ZeroOodPairCA](https://github.com/jonashertner/grand-capacity-rs/blob/a0acb2f3e46aa06e79347c25d5b35244cf8072e9/lean4/GrandCapacityRS/ZeroOodPairCA.lean)
assumes there is **no** joint explanation on **any** large support, and
counts all close folds. Its [many-input theorem](https://github.com/jonashertner/grand-capacity-rs/blob/a0acb2f3e46aa06e79347c25d5b35244cf8072e9/lean4/GrandCapacityRS/LosslessMcaLift.lean)
also uses punctured domains and a list bound. The external theorem as
stated does not imply the operational line hypothesis above.

Here is a witness-local substitute for the affine-family count in Case A.
Fix codewords $f_0,f_1$ with joint agreement set $J$ of size $c$ on a
domain of size $n$. For each of $M$ distinct labels $z$ require that
**this** $f_0+zf_1$ agrees on its selected support of size at least $T$,
and that the original pair has no joint explanation on that support. Then

$$
M\max(1,T-c)\le n-c,\qquad M\le n-T+1.
$$

Each site outside $J$ can agree for at most one label, by subtraction.
Every label needs at least $T-c$ such sites and at least one, since
otherwise its selected support would be explained by $(f_0,f_1)$. For
$c<T$ divide by $T-c$ and use $1+(n-T)/(T-c)\le n-T+1$. For $c\ge T$
one gets the stronger $M\le n-c$. The same argument works for vector
symbols.

For Reed–Solomon degree $<k$ with $c\ge k$, put residuals zero on $J$
and $(-z,1)$ on each of the $n-c$ remaining sites using distinct labels
when $q\ge n-c$. Any joint explanation on $J$ is forced by interpolation.
Taking $J$ plus the matching site gives equality for $c=T-1$ and also in
the stronger count for $c\ge T$.

The witness condition is hereditary under passing to a subfamily.
It is also stable under scalar extension on a fixed base-field support of
size at least $k$, since interpolation on $k$ sites descends any putative
explanation. These observations target the uses of the global premise in
Case A and the extension step. A complete port of the external scalar
interpolation proof would still need to propagate the selected supports.

## Reproduction

Run `python3 scripts/probes/probe_operational_lossless_lift.py`. The exact
checker enumerates all 32,768 families of proper subspaces in $\mathbb F_2^3$
and all 32 in $\mathbb F_3^2$, testing every affine subspace, the greedy
direction and the density bound. It also checks sharp examples over fields
of orders 17, 101 and 257. These checks concern the conversion and do not
change a production first-failure radius.
