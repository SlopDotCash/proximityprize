# Eliminating all guessed challenge values from the support test

The [support-rank criterion](support-rank-thresholds.tex) guesses one
distinct field element for every candidate support. At a 128-bit budget,
the number of such elements can be vastly larger than the length of the
code. Can the field-dependent choices be confined to a **single error
vector** of at most $e$ entries at error count $e$? The answer is yes
in the sponsor range. Even the number of supports needed to generate
a test space is at most $e$.

The point of departure is the [syndrome line picture](octagon-mca-threshold.md).
A second influence is [Wachter-Zeh, Zeh and Bossert](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.125/staff/wachter/irsincreased.pdf),
who analyze dependence of syndrome rows in collaborative decoding. Here
the supports can differ at each challenge and the objective is a worst
case count. We can use the dependence of a *pair* of projected support
constraints to test injectivity of the entire family. The new step
relative to the in-tree rank test is to put one witnessed point at
infinity, intersect projected supports and count the remaining labels
by equality of linear forms. The proof gives a small certificate of the
**space** being tested. The number of candidates can still be enormous.

## The test

Let $C$ be a proper linear code in $F^n$ with $|F|=q$. Write
$V=F^n/C$ and let $W_E$ be the span in $V$ of the coordinate images on
$E$, for all $|E|\le e$. Keep small supports too, since a joint
explanation may become possible on adding an error coordinate. Write
$B=\lfloor q\varepsilon\rfloor$. Suppose $1\le B$ and $B^2<q$.
This includes every nonzero 128-bit budget for $q<2^{256}$.

1. Choose $E_0$ and a nonzero $v\in W_{E_0}$ up to scalar. This uses at
   most $e$ field coordinates before projectivization. Keep all $E$ with
   $v\notin W_E$. Put $X_E=W_E+Fv$ for these supports.
2. Form a test space $X$ by intersecting between one and $e$ of the
   retained $X_E$. Ignore $X\subseteq W_{E_0}$.
3. Among all retained $E$ with $X\subseteq X_E$, count equivalence
   classes for the rule
   $$
       E\sim D\quad\Longleftrightarrow\quad
       X\subseteq (W_E\cap W_D)+Fv .
   $$
   At least $B$ classes on any test space means failure. Otherwise the
   code is safe.

All comparisons in steps 2 and 3 are ordinary subspace rank tests.
The absence of any eligible choice in step 1 means safety. For $B=0$,
one bad scalar already occurs at zero errors by folding a zero row
against a noncodeword. The interleaving stability theorem transports
the scalar answer to every positive width.

## Proof

Let the received rows have syndromes $a,b$. A scalar $z$ is bad on the
complement of $E$ exactly if $a+zb\in W_E$ and $b\notin W_E$.
Indeed the first statement gives an explanation off $E$ by the
definition of the quotient, and conditional on it, $b\in W_E$ would
be equivalent to joint explainability there.

Suppose $B+1$ different bad scalars occur. Choose one $z_0$ and its
support $E_0$. Put $v=a+z_0 b$. This is nonzero since otherwise every
other bad scalar would force $b$ into its own supporting space. At each
other bad point $z_i$ the supporting space $W_i$ excludes $v$ and contains
$b+(z_i-z_0)^{-1}v$. In particular $b$ belongs to the intersection
$X=\bigcap_i(W_i+Fv)$ but is not in $W_{E_0}$.

On any $X\subseteq W_E+Fv$ with $v\notin W_E$, the equation
$x+\lambda_E(x)v\in W_E$ defines a unique linear functional on $X$.
Two such functionals are identical precisely when the inclusion in
step 3 holds. In our intersection they are distinct since they take
distinct values at $b$. The intersection contains the independent
vectors $v,b$. The first space has dimension at most $e+1$.
While the current intersection is larger than the desired one, another
support strictly reduces its dimension. This takes at most $e-1$
further supports. Thus the test finds the failure.

Conversely choose representatives of $B$ classes. Inside $X$ avoid
$W_{E_0}$ and the kernels of the pair differences of their functionals.
Each forbidden space is proper. There are at most
$1+\binom B2\le B^2<q$ of them, so there is an $x$ outside their
union. Write $c_i=\lambda_i(x)$ and choose $t\in F$ distinct from
all $c_i$. Use syndromes $v,x+tv$ for the new received rows. At
zero the fold lies in $W_{E_0}$ but the second syndrome does not.
At $(c_i-t)^{-1}$ the fold is proportional to $x+c_i v\in W_i$,
whereas $x+tv\notin W_i$. These are $B+1$ distinct bad scalars on
one affine line. Every syndrome has a representative.

For Reed–Solomon codes put $d=n-k$. For $e\le d-1$ only supports
of size exactly $e$ are needed. Each bad witness has a subset of
$k+1$ agreement sites on which the direction does not interpolate,
by interpolation on $k$ sites followed by one mismatch. Enlarge that
subset inside the witness to $n-e$ sites. The same argument permits
replacing larger $e$ by $d-1$. For a multiplicative coset one can
also move one site of the anchor support to a fixed position by the
cyclic domain action. There are at most
$\binom{n-1}{e-1}(q^e-1)/(q-1)$ resulting choices of anchor and
projective direction when $1\le e<d$. No running time feasible at
$n=2^{30}$ follows from this estimate.

## Verification and the field-size condition

[ProjectedMcaSupports.lean](../../../ArkLib/Research/ProximityGap/Frontier/ProjectedMcaSupports.lean)
uses the preimages of the support spaces in the row space.
Its theorem `epsMCA_iff_sparse` also shows that the guessed vector may
be zero on the entire anchor agreement set. Subtracting one explaining
codeword does not change any of the projections. The test in
that file chooses one vector and a common subspace, allowing arbitrary
subspaces of the intersection. Enlarging to the intersection preserves
all the required noninclusions. The quotient representation and the
bound on the number of generators above are written arguments.

The [exhaustive control](../../../scripts/probes/probe_mca_projected_supports.py)
enumerates two rows modulo interpolation on the first $k$ sites. Its
independent projection routine uses Vandermonde syndrome columns.
The usual nonzero column multipliers in a Reed–Solomon parity check
do not change the spanned subspaces. For each $e=0,\ldots,n-k-1$
the two columns give the true maximum and one plus the largest
projected class count, with a default of one for no eligible anchor.

| $(q,n,k)$ | Bad scalars | Projection |
|---|---|---|
| $(5,4,1)$ | 1, 2, 5 | 1, 2, 6 |
| $(7,5,2)$ | 1, 2, 7 | 1, 2, 10 |
| $(7,6,3)$ | 1, 2, 7 | 1, 2, 15 |
| $(11,4,2)$ | 1, 4 | 1, 4 |

The decisions agree for every positive budget satisfying
$1+\binom B2<q$, the weaker sufficient condition in the written proof.
The example with 15 projected hits shows why the raw count cannot
always be used as the maximum. At two errors on the rate-half octagon,
the projection routine visits 47,696 spaces over $\mathbb F_{17}$ and
134,544 over $\mathbb F_{41}$, giving counts seven and six respectively.
The written criterion applies at budgets six and five, proving the
matching lower bounds. Necessity gives the upper bounds regardless of
field size.

For a stronger restriction in the unique-decoding range, see
[rigidity and recovery from unlabeled supports](mca-apolar-reconstruction.md).
