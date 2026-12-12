# Keeping the last local rank in a quotient comparison

The [quotient chain](telescoping-quotient.md#the-chain-of-spaces)
normally runs until no jet monomial is left. It can pay to stop earlier.
At a site with low contact, the last enlarged local space still has
large rank. At a site with high contact, a word using that site spends
more of its allowance. The two effects can be priced together. This
note states the test independently of a choice of support or rate.

## The signed inequality

Fix a product $G$ of distinct primitive factors involving the last
slot. Use discounted degree $\Delta$ with weights $1,D,D-1,\ldots,D-4$.
At a received mark let $g_a$ be its forward order. For a regular
trajectory choose $A$ hits $I_f$. Write $\gamma=A-D+4$ and take
$B+e=\Delta+\gamma$, $e\ge0$. Typically $B=dD-w+\gamma$ where
$d,w$ are total jet degree and derivative weight. The separant gives
$\sum_{a\in I_f}g_a\le B+e$.

Use successive supports obtained by subtracting the degrees of $G$
in each grading. At step $j$ take the strict global cutoff
$mA-j(B+e)$ and local thresholds $(m-jg_a)_+$. Let $S_j$ be the
global dimension, $R_j$ the sum of the enlarged local image dimensions
and $B_{j+1}$ the dimension of global multiples in step $j$.
If every comparison through step $J-1$ fails, the injection of
the next local images by multiplication with $G$ gives
$$
 S_j+R_{j+1}\le R_j+B_{j+1},\qquad
 S_0-R_0\le\sum_{j=1}^J(B_j-S_j)+S_J-R_J .                 \tag{1}
$$
The global coefficients occupy only a subspace of the enlarged local
images. The quotient dimensions in (1) already allow for this. The
last subtraction requires a **lower** bound on the enlarged rank.
Use [triangular contact](triangular-contact.md#formula) on supports
where its equality proof applies, with all coefficient powers at
the site. A local upper estimate alone cannot be subtracted.

## One quadratic per contact order

Let $S\le S_0-R_0$, $\mathcal L\ge\sum_{j=1}^J(B_j-S_j)$, and take
$F$ and $\alpha\ge0$ such that $S_J+\alpha e\le F$.
Let $r(g)$ bound the single-site terminal rank below. For a probability
distribution on the selected words put $p_a=\Pr(a\in I_f)$, $s=A/n$
and $H=B/A$. Suppose
$$
 \sum_a (p_a-s)^2\le nV .
$$
Then $\sum_a p_a(g_a-H)\le e$. For any $\beta\ge0$, a sufficient
test for a proper auxiliary on at least one factor is
$$
 r(g)+\frac{S-\mathcal L-F}{n}
       +\alpha p(g-H)+\beta((p-s)^2-V)>0
       \quad(g\in\mathbb N,\ 0\le p\le1).                     \tag{2}
$$
Sum (2) over the sites. The left side sums to at most
$R_J+S-\mathcal L-F+\alpha e\le R_J+S-\mathcal L-S_J$,
contradicting (1). A distribution supported on only a few words
suffices. The resulting equation still holds on every regular
solution with the chosen contacts. If no such distribution exists,
the complementary [common weighted orders](graded-hit-orders.md)
are available, subject to their own dimension test.

One can add $\alpha c(p-s)$ to (2) for any real $c$, since the sum
of the added terms vanishes. The Lean formulation below accepts this
by taking $H'=H-c$, $e'=e+cA$, $F'=F+\alpha cA$ and
$C'=C-\alpha cs$. With that convention use $H'$ in the vertex.

For $\beta>0$ take $p$ equal to $s-\alpha(g-H)/(2\beta)$ clipped
to $[0,1]$. For $\beta=0$ test both endpoints. Once
$g\ge\lceil m/J\rceil$ the terminal rank vanishes, and the remaining
expression is nondecreasing in $g$ for each fixed $p$. A finite
list of rational tests therefore suffices.

For $0\le e\le E$ the terminal dimension is a sum of positive
parts of affine functions, hence convex. With upper bounds $F_0,F_E$
at the endpoints one can always take
$$
 F=\max(F_0,F_E+\alpha E).
$$
In particular the slope used in (2) is free if the resulting cost
is included. Excess above $E$ requires its own argument.

[StoppedQuotient.lean](../../../ArkLib/Research/ProximityGap/Frontier/StoppedQuotient.lean)
proves the implication from the site tests and dimension bounds
to a strict comparison, the clipped vertex test and the monotone
tail step. Its envelope lemma bounds a sum of positive parts of
affine widths on an entire interval using the two endpoints.
Its finite tests lemma lifts the bounded list of site checks to
all natural contact orders. Its constant $C$ corresponds to $(S-\mathcal L-F)/n$.
The Lean hypothesis on the width loss uses the sum of the charges
$\mathrm{gap}\cdot Z_j$ at each step. The support ranks and numerical
site tests are inputs.

## A second test using the contact orders themselves

It is possible to dispense with the hit distribution at the cost of
a different finite maximum. For an integer $b\ge0$, use the site
thresholds
$$
 m_{ja}=(\lceil m+bH\rceil-(b+j)g_a)_+,\qquad
 L_j=mA-be-j(B+e).
$$
Indeed on every selected hit set the sum of thresholds is at least
$A(m+bH)-(b+j)(B+e)=L_j$. The quotient maps are unchanged because
$m_{j+1,a}=(m_{ja}-g_a)_+$. This offsets the initial orders without
changing the initial support.

Write $\rho_j(u)$ for the enlarged rank at threshold $u$ with the
step-$j$ caps. Put
$$
 M_b=\max_{g\ge0}\big[
 \rho_0((\lceil m+bH\rceil-bg)_+)-
 \rho_J((\lceil m+bH\rceil-(b+J)g)_+)\big].
$$
For $b>0$ both terms vanish at and beyond
$\lceil\lceil m+bH\rceil/b\rceil$. For $b=0$ stop when the second
term vanishes. Equation (1) now shows that
$$
 S_0-S_J-\mathcal L> n M_b
$$
suffices. Here the global dimensions use the new cutoffs, including
the loss $be$ in the first one. This second test is a written
alternative. Its numerical usefulness depends on the support.
