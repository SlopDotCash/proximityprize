# Linearly many signed contributions after retaining the bias

Use the [unordered-pair normalization](paley-active-pair-types.md). Fix $0<\epsilon<1/2$ and take disjoint $N$-sets $A,B$ in the prime field, with $2N\le\sqrt p$ and $N$ tending to infinity. Write $s=N^{1/2-\epsilon}$. There are subsets $A',B'$ of respective sizes $m,n\in[s/2,2s]$ with the following simultaneous properties for sufficiently large $N$.

1. The signed average of any one prescribed real array of absolute values at most one changes by at most $s^{-1/4}$. Thus one may retain the original Paley bias, including prescribed vertex signs, up to this error.
2. At least $2^{-232}p$ **inequivalent principal-series types** have positive four-cycle contribution
$$
 C_j(A',B')=\lambda_j v_{A'}^*P_jv_{B'}\ge 2^{-100}/\sqrt p .
$$
Here $P_j$ are the ordinary unordered-pair projections and $\lambda_j$ the eigenvalues of the actual Paley four-cycle matrix $K$. Every type counted has $|\lambda_j|\ge p/1000$.
3. The negative contributions also have total magnitude $\gg\sqrt p$ over all types. The total signed sum remains the exact score in (2) of the [active-type bound](paley-active-pair-types.md#positive-spectral-contributions). If $N\ge p^\beta$ for fixed $\beta>0$ and the initial absolute bias is $\delta=p^{-o(1)}$, this score is at least $\delta^4mn/64$ for sufficiently large $p$.

The individual positive threshold in item 2 exceeds $\delta^4mn/(16p)$ for sufficiently large $N$, since $mn/\sqrt p\to0$. This is stronger than testing generic nonvanishing. The many positive terms come with both signs of fluctuations and can occur even for small initial bias. Only the net excess in item 3 and its resistance to deletion of a small number of types use large bias. The result concerns a restriction, with the exponent halved up to arbitrarily small slack. The [earlier theorem](paley-active-pair-types.md) holds on the given sets themselves.

This is a written argument, using an external Jacobi-sum theorem and the incidence bounds already cited in the pair arguments. The [exact probe](../../../scripts/probes/probe_paley_principal_signs.py) checks the eigenvalue calculations by integer arithmetic for all characters at nine primes, including 2,438 eigenvector coordinates and 169 discriminant histograms. It does not test the asymptotic assertion.

## Principal eigenvalues

Use fixed homogeneous lifts and the determinant bracket $[z,a]$. Multiplicative characters are extended by zero at zero. For every even character $\psi$ with $\psi^2\ne1$ set
$$
     F_\psi(z,\{a,b\})=\psi([z,a][z,b]/[a,b]).
$$
Its rows are orthogonal of squared length $d=p(p-1)/2$. Indeed for distinct $z,z'$ the ratio $[z,a]/[z',a]$ runs through all nonzero values away from $z,z'$. Summing the product of two such values after applying $\psi$ over unordered pairs gives zero since $\psi$ and $\psi^2$ are nonprincipal.

The row space is invariant under projectivities. Applying a common matrix to all labels multiplies the row indexed by $z$ by a phase depending only on $z$ and the matrix, since the two pair lift changes cancel. In the row basis the action is therefore monomial and doubly transitive on labels. A dilation $x\mapsto tx$ gives at $0,\infty$ the opposite characters $\psi$ and $\psi^{-1}$ up to exchanging them, by direct substitution. An intertwiner must vanish off the diagonal since these characters differ, and must be constant on the diagonal by transitivity. This proves irreducibility. Between two such spaces the same argument rules out equivalence unless the characters agree up to inversion. Inverse characters give complex conjugate spaces and the same real projection by multiplicity-freeness and symmetry of the commutant. The projection is $P_\psi=F_\psi^* F_\psi/d$.

Choose $\eta^2=\psi$ (possible by evenness). Put $J(\chi,\eta)=\sum_x\chi(x)\eta(1-x)$. Then
$$
                 \lambda_\psi=\operatorname{Re}(J(\chi,\eta)^2).       \tag{1}
$$
Indeed apply $K$ to the row at infinity at the pair $\{0,1\}$. With $f(x)=\chi(x(x-1))$, the resulting eigenvalue is $\tfrac12\sum_{x,y} f(x)f(y)\overline{\psi}(x-y)$, and one may conjugate the expression since the eigenvalue is real. Put $t=xy$, $u=(1-x)(1-y)$ and $\Delta=(1+t-u)^2-4t$. The ordered roots are counted by $1+\chi(\Delta)$. Twice the eigenvalue therefore equals the sum over $\nu=\eta,\eta\chi$ of
$$
                  \sum_{t,u}\chi(tu)\nu(\Delta).
$$
For either character, replacing the weights $\chi(t)\chi(u)$ by $(1+\chi(t))(1+\chi(u))$ leaves this sum unchanged. Indeed $\sum_u\nu(\Delta)$ at $t\ne0$ is a constant times $(\nu\chi)(t)$ by counting square roots and scaling, and it vanishes at zero since $\nu^2\ne1$. The same holds interchanging $t,u$. Thus the added three sums vanish by nonprincipality. Substituting $t=X^2,u=Y^2$ now gives
$$
 \sum_{X,Y}\nu(((X+Y)^2-1)((X-Y)^2-1))
       =\left(\sum_Z\nu(Z^2-1)\right)^2=J(\chi,\nu)^2.
$$
The two squares are conjugate by $J(\chi,\eta)J(\chi,\eta\chi)=\chi(-1)p$ and the Jacobi magnitudes $\sqrt p$, or directly by replacing $x$ by $x/(x-1)$ in the conjugate Jacobi sum. This proves (1).

By [Xi, Theorem 1.1](https://arxiv.org/pdf/1809.04286#page=2), the arguments of $J(\chi,\eta)$ become equidistributed as $\eta$ varies with fixed nontrivial quadratic character, omitting $1,\chi$. Since the proportion where $|\cos(2t)|<1/1000$ on the circle is $2\arcsin(1/1000)/\pi<1/500$, for sufficiently large $p$ at most $p/500$ eligible $\psi$ have $|\lambda_\psi|<p/1000$. Call the remaining types good.

## Uniform signal on every disjoint pair of pairs

Write $k_j(I,J)=\lambda_j(P_j)_{I,J}$. For all disjoint unordered pairs $I,J$,
$$
          |k_j(I,J)|\le8/\sqrt p\quad(j\text{ good}),\qquad
          \sum_{j\text{ good}} k_j(I,J)^2\ge2^{-23}.               \tag{2}
$$
To see this, the entry $d(P_\psi)_{I,J}$ equals $W_\psi=\sum_z\psi(R(z))$ for a degree-two rational function with zeros the two sites of $J$ and poles those of $I$, omitting both poles. Its scalar factor is a unit. Sending a zero to infinity gives three finite simple zeros or poles, so the [multiplicative Weil bound](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35) gives $|W_\psi|\le2\sqrt p$ for nonprincipal characters by replacing denominator powers using their character order.

Let $m(x)$ count the inverse images of $x\ne0$. Then $m(x)=1+\chi(D(x))$, with $D(x)$ the discriminant of the pencil of binary quadratics defining $R(z)=x$. This quadratic has nonzero constant and leading coefficients and two distinct roots. For instance one can put the zeros at $0,\infty$ and the poles at $1,r$, then rescale the value to use $z/((z-1)(z-r))$. The discriminant becomes $(1+(1+r)x)^2-4rx^2$ with $r\ne0,1$. In particular $\sum m=p-3$. Orthogonality gives
$$
   \sum_{\psi\text{ even}}|W_\psi|^2
    =\frac{p-1}{2}\sum_{x\ne0}m(x)(m(x)+m(-x)).
$$
The first inner square sum is $2p+O(1)$ and the cross sum is at least $p-O(\sqrt p)$. For the latter the quadratic signs multiply to the character of $D(x)D(-x)$. This is either an exact square (the two root sets agree) or squarefree since a shared root would give both roots. Apply the same Weil bound. Removing the principal term $(p-3)^2$ and the possible quadratic term leaves at least $p^2/4$ for large $p$. Removing the small-eigenvalue characters costs at most $4p^2/500$ more. Identifying inverse characters divides by two, so the remaining sum is at least $p^2/16$. Division by $d^2$ and multiplication by the squared eigenvalue lower bound proves (2).

## Random restriction and the lower orders

Select each input label independently with probability $\alpha=s/N$, with indicator $X_i$ and $Z_i=X_i-\alpha$. For a good type put
$$
 U_j=\sum_{I\in\binom A2,J\in\binom B2} k_j(I,J)\prod_{i\in I\cup J}X_i,
 \qquad V_j=\sum_{I,J}k_j(I,J)\prod_{i\in I\cup J}Z_i.
$$
The ratio $U_j/\sqrt{\binom m2\binom n2}$ is the actual contribution on the selected sets. We show
$$
                     \sum_{j\text{ good}}\mathbb E|U_j-V_j|^2=o(s^4).   \tag{3}
$$
For fixed $l$-subset $H$ of sites, let $N_o(H)$ count pair pairs in simultaneous projective orbit $o$ containing $H$. Then
$$
 \sum_{j\text{ good}}\left|\sum_{I\cup J\supset H}k_j(I,J)\right|^2
                         \le 8\sum_o N_o(H)^2 .
$$
Indeed project the indicator matrix of these entries onto the commutant by group averaging. Its squared norm is $\sum_o N_o(H)^2/|o|$. Each orbit here has size at least $|G|/4$ and each projection rank is at most $p+1$. Apply Bessel and $|\lambda_j|\le p$ as in the previous spectral estimate.

For $l=0,1,2,3$ respectively, the sums of $N_o(H)^2$ over $o,H$ are
$$
             O(N^6),\quad O(N^5\log(2N)),\quad O(N^5),\quad O(N^4).
$$
The first is the mixed cross-ratio estimate. For the second, fix the common site and send it to infinity. Equal cross-ratios up to inversion then give equal ratios of triples up to a bounded set of permutations. Use the [triple-ratio bound](paley-ratio-dispersion.md#uniform-dispersion-on-triple-ratios) on the remaining at most $2N$ sites and sum over the common site. For the last two bounds fix the first quadruple and its shared sites. Among the remaining $4-l$ sites of the second quadruple all but one determine the last up to bounded ambiguity, by the projective normalization. Now expand $U_j-V_j$ by the subset of centered variables. Their products are orthogonal, so the four bounds receive factors at most $\alpha^{8-l}$ respectively. Dividing by $s^4$ gives $O(\alpha^4N^2+\alpha^3N\log(2N)+\alpha^2N+\alpha)=o(1)$, proving (3).

## Positive tails and simultaneous selection

By (2), at least $2^{-34}p$ good types have $\sum_{I,J} k_j(I,J)^2\ge2^{-28}N^4/p$. Indeed the total is at least $2^{-27}N^4$, and each individual sum is at most $64N^4/p$. For each such type put $Y=\sqrt p V_j/s^2$. Orthogonality of the centered products gives
$$
        \mathbb E Y=0,\qquad 2^{-32}\le\mathbb E Y^2\le64,
        \qquad \mathbb E Y^4\le2^{88}.
$$
For the fourth moment every surviving product of four quadruples has each site repeated, hence at most eight distinct sites. There are at most $16^{16}$ partitions of the positions and at most $(2N)^l$ assignments on $l$ blocks. Each costs at most $\alpha^l$ since $|Z_i|\le1$ and $\mathbb E Z_i^2\le\alpha$. Use the coefficient bound in (2) to obtain the displayed constant.

Interpolation gives $\mathbb E |Y|\ge(\mathbb E Y^2)^{3/2}/(\mathbb E Y^4)^{1/2}\ge2^{-92}$. Thus $\mathbb E Y_+\ge2^{-93}$, and Cauchy gives $\Pr(Y\ge2^{-95})\ge2^{-194}$. By (3), the expected number of types where $\sqrt p|U_j-V_j|/s^2>2^{-96}$ is $o(p)$. Consequently the expected number with $U_j\ge 2^{-96}s^2/\sqrt p$ is at least $2^{-228}p-o(p)$.

The selected sizes are in the indicated range with probability $1-o(1)$ by binomial concentration. Conditional on those sizes the two sets are independent uniform subsets. The average of a bounded real array has its original expectation and variance $O(1/s)$ by sampling first rows and then columns. Thus the desired average and size tests fail with probability $o(1)$ and removing those outcomes costs $o(p)$ in the expected count. Choose one remaining realization with at least $2^{-232}p$ successes and use $\sqrt{\binom m2\binom n2}\le 2s^2$. This proves the first two claims.

Finally the positive mass is at least $2^{-332}\sqrt p$ while the total signed mass has absolute value at most $mn=o(\sqrt p)$ by counting. The negative mass must have comparable magnitude. For retained bias at least $\delta/2$, the [four-cycle lower bound](paley-active-pair-types.md#positive-spectral-contributions) gives the stated net score. There is no upper estimate here forcing that net score to be small.

## The discriminant calculation in Lean

[PaleyPairJacobi](../../../ArkLib/Research/ProximityGap/Frontier/PaleyPairJacobi.lean)
proves the double character sum for $\Delta=(1+t-u)^2-4t$ equals
$J(\chi,\nu)^2$ given the square-fibre formula for $\chi$ and
$\nu\ne1$. The change of variables uses invertibility of two.
The proof separately removes the constant and both linear terms
by character orthogonality. The representation argument and the
asymptotic selection of types are written results.

[PaleyOrderedProducts](../../../ArkLib/Research/ProximityGap/Frontier/PaleyOrderedProducts.lean)
derives the fibre formula for the actual quadratic character over every
odd finite field. It counts ordered pairs with a prescribed product and
complementary product, and proves the sum of the two Jacobi squares
before passage to a real part.
