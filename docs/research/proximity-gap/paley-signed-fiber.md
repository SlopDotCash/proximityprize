# Recovering signed Gram entries from two factors

Let $p$ be an odd prime, $d=(p-1)/2$, $2\le h<d$, $k=d+1-h$, $M=h(d-h)$. Choose any $2h$-set $A$ on the projective line over $\mathbb F_p$, and let $E$ be its complement, of size $2k$. Choose a rational chart in which $A$ is finite. Use lifts $(u,1)$ and $(1,0)$ at infinity, and brackets $[t,u]$ given by their determinant. Write
$$
 \Lambda(T)=\prod_{u\in A}[T,u],\qquad
 G(t,s)=\sum_{u\in A}\chi([t,u][s,u]),\qquad
 \gamma(t,s)=\chi([t,s]\Lambda(s)).
$$
Thus $G$ is the Gram matrix over the integers, with a fixed convention for its signs. We use [the two interpolation determinants](paley-jet-companion.md) $R_A,S_A$, and also $R_E,S_E$, with both determinants for a source using the same order of its rows. In ordered roots $X,Y$ set $\Delta=[X,Y]$ and
$$
                          D_\pm=S_E\pm \Delta^k R_E.
$$

## Result

The original determinant $R_A$ measures squared correlations. It factors into two coprime biforms $P_+,P_-$ over $\mathbb F_p$ up to a nonzero scalar. For **every** $s\in E$ and every $t\ne s$,
$$
 \operatorname{ord}_{X=t}D_\pm(X,s)
       =\frac{G(t,s)^2+\mathbf1_A(t)\mp2\gamma(t,s)G(t,s)}4.          \tag{1}
$$
For $t,s\in E$ distinct, putting $q=G(t,s)/2$, the two factors have orders
$$
          \operatorname{ord}_{X=t}P_\pm(X,s)
                     =\frac{q^2\mp \gamma(t,s)q}{2}.                   \tag{2}
$$
Thus the two triangular numbers $\binom{|q|}2,\binom{|q|+1}2$ are assigned to different factors according to the actual signs. There is no choice of independent signs at the separate contacts.

The proof has two parts. A determinant identity on the full surface gives a product of squares. Sending one label to infinity turns the quotient on that fiber into an elementary product of univariate polynomials and identifies the signs.

## The product identity

Write $\Lambda_E$ for the homogeneous product of brackets over $E$. We show
$$
                  S_A^2-\Delta^{2h}R_A^2
                   \doteq \Lambda_E(X)\Lambda_E(Y)R_E^2,               \tag{3}
$$
where $\doteq$ allows a nonzero scalar. Interchanging $A,E$ gives
$$
                     D_+D_-\doteq \Lambda(X)\Lambda(Y)R_A^2.             \tag{4}
$$
The formulas are intrinsic under rational changes of chart. Indeed a rescaling of a source lift by $\lambda$ multiplies the corresponding rows of the product and quotient determinants by $\lambda^{h-1}$ and $\lambda^{h-1+d}$ respectively, and $\lambda^{2d}=1$. Common changes of polynomial basis have the same determinant multiplier.

### A matrix with two rank-one blocks

For finite roots, use $V=(u^j)_{u\in A,0\le j<h}$, $a_u=(X-u)^d,b_u=(Y-u)^d$, and brackets around a single vector to denote a diagonal matrix. Put
$$
 C=[(1/\Lambda'(u))_{u\in A}],\quad K=V^\top C[ab]V,\quad
 w(T)=(1,T,\ldots,T^{h-1})^\top .
$$
By Lagrange interpolation $V^\top CV=0$ and
$$
                V^\top C[a^2]V=\frac{X^p-X}{\Lambda(X)}w(X)w(X)^\top,
$$
since $(X-u)^{p-1}=1+(X^p-X)/(X-u)$. The same holds for $Y$. Thus the Gram matrices with weight $C$ of $[V\mid[ab]V]$ and $[[b]V\mid[a]V]$ have the same cross block $K$, with one zero diagonal block in the former and two rank-one diagonal blocks in the latter. For a square matrix $K$ of size $h$,
$$
 \det\begin{pmatrix} \lambda v v^\top & K\\ K^\top &\mu w w^\top\end{pmatrix}
   =(-1)^h\left(\det(K)^2-\lambda\mu(w^\top\operatorname{adj}(K)v)^2\right).
$$
For invertible $K$ this follows by swapping the column blocks and eliminating the lower left block, and then holds polynomially. With one zero block the determinant is $(-1)^h\det(K)^2$ whatever the other diagonal block. Subtracting and using $\det(U^\top C U)=\det(C)\det(U)^2$ gives
$$
   \det[V\mid[ab]V]^2-\det[[b]V\mid[a]V]^2
            \doteq \frac{X^p-X}{\Lambda(X)}
                    \frac{Y^p-Y}{\Lambda(Y)}J_A^2,
 \quad J_A=w(X)^\top\operatorname{adj}(K)w(Y).
$$
Use the bases $1,(U-X),\ldots,U^{h-2}(U-X)$ and the corresponding list at $Y$ in the two arguments of $K$. They have determinant one. Taking the cofactor on the two vanishing subspaces shows
$$
         J_A=\det\left(\sum_{u\in A}
        \frac{u^{i+j}(X-u)^{d+1}(Y-u)^{d+1}}{\Lambda'(u)}
                              \right)_{0\le i,j<h-1}.                  \tag{5}
$$

### The complementary minor

We claim $J_A\doteq\Delta^{h(h-1)}R_E$. Let $\mathcal P_i$ be the binary forms of degree $i$, and let $T,S$ be the independent linear forms $[X,\cdot],[Y,\cdot]$. In degree $N=d+k-1=p-1-h$ take the coefficient determinant of the three blocks
$$
         T^d\mathcal P_{k-1},\qquad S^d\mathcal P_{k-1},
                      \qquad \Lambda_E\mathcal P_{h-2}.
$$
Evaluation on $E$ has kernel the last block. Hence up to constant the determinant equals $\Delta^{k^2}R_E$.

An annihilator basis of the first two blocks is given by the functionals indexed by a basis $f$ of $\mathcal P_{h-2}$,
$$
              P\longmapsto\sum_{v\in\mathbb P^1(\mathbb F_p)}
                        P(v)(T(v)S(v))^{d+1} f(v).
$$
On the first block $T^{2d+1}=T^p$ evaluates as a linear form with coefficients raised to the $p$th power. The remaining expression including that linear form has degree $p-1$, whose projective sum is zero. The second block works the same way.

For independence, the summed expression in the unrestricted pairing has degree $2p-2$. Its projective sum is minus the coefficient of $U^{p-1}V^{p-1}$ in homogeneous variables $U,V$, by summing powers and including infinity. Under a change to $T,S$ this functional changes by a unit when $\Delta\ne0$. Indeed it extracts the one-dimensional top degree of the quotient by $(U^p,V^p)$, an ideal preserved by invertible linear substitution. Pair the missing monomials $T^{k+i}S^{d-1-i}$, $0\le i<h-1$, with $f=T^j S^{h-2-j}$. The matrix is antidiagonal and invertible.

Evaluating the functionals on the third block gives (5) up to constant because $\Lambda_E(u)$ is a fixed nonzero multiple of $1/\Lambda'(u)$ on $A$, by differentiating the full locator. All determinant comparisons are invertible in the polynomial ring localized at $\Delta$. In particular the bases of monomials in $T,S$ and their pairings above have determinant a unit there. Such units are constants times powers of $\Delta$. Comparing bidegrees gives the claimed exponent $(h-1)(d+1)-k(h-1)=h(h-1)$. Dividing the raw squared identity by $\Delta^{2h(h-1)}$ proves (3).

## The two square factors

The forms $D_+,D_-$ are coprime because $R_E,S_E$ are coprime and $\Delta$ does not divide $S_E$. The [splitting argument](paley-jet-companion.md#splitting-and-reducedness) excludes coordinate-line components of $R_A$. By unique factorization, after removing the respective coordinate lines each $D_\pm$ is a square up to scalar, and the two square roots multiply to $R_A$ up to scalar.

More explicitly let $\tau_u=\chi(\Lambda'(u))$, $A_\sigma=\{u\in A:\tau_u=\sigma\}$, $\Lambda_\sigma$ its locator, and $\epsilon=(-1)^k$. Then
$$
         D_\sigma\doteq
             \Lambda_{-\epsilon\sigma}(X)\Lambda_{-\sigma}(Y)P_\sigma^2,
 \qquad
     \operatorname{bideg}P_\sigma=
       \left(\frac{hk-|A_{-\epsilon\sigma}|}{2},
             \frac{hk-|A_{-\sigma}|}{2}\right).
$$
Indeed $\Lambda_E(u)=1/\Lambda'(u)$ for these lifts, since the bracket with infinity contributes $-1$. When $Y=u\in A$, multiplication of the rows by $[u,v]^d$, $v\in E$, changes the raw product matrix into the raw quotient matrix. Thus $S_E(X,u)=\tau_u\Delta^kR_E(X,u)$. Fixing $X=u$ instead introduces a block swap of sign $\epsilon$. This assigns every coordinate line. Transposing $X,Y$ sends $P_\sigma$ to $P_{\epsilon\sigma}$ up to constant.

One factor can be constant. At $p=7$ with $A=\{0,1,2,4\}$ the values of $\Lambda'$ in this order are $6,3,3,3$, all nonsquares. Thus $h=k=2$, $A_-=A$, and $P_+$ has bidegree $(0,0)$. In this case $D_+$ is just a nonzero multiple of $\Lambda(X)\Lambda(Y)$.

## Computing the sign on a fiber

First take $s=\infty$. Write $C_0=E\setminus\{\infty\}$ and $\eta=\chi(-1)$. For $u\in C_0$ let $z_u=(X-u)^d$, $w_u=(X-u)^{-1}$. Then $z_u^2=1+(X^p-X)w_u$. Expand the two raw determinants defining $D_\pm(X,\infty)$ along the infinity row, placed last. In the product determinant only the last column of the first block contributes, with cofactor sign $(-1)^k$. In the quotient determinant the last column of the second block contributes $\eta$, and moving the extra first-block column past $k-1$ columns gives $(-1)^{k-1}$. Up to a common multiplier the remaining columns are
$$
           V_{k-1},\quad [z]V_{k-1},\quad
                            ((z_u\mp\eta)u^{k-1})_{u\in C_0}.
$$
Replace $u^{k-1}$ in the last column by $(u-X)^{k-1}$ and divide each row by that same power. The common columns now span the evaluations of $(Z^2-1)$ times all polynomials of degree at most $2k-3$, by replacing $w_u$ with $(z_u^2-1)/(X^p-X)$. The final column is $z_u\mp\eta$. Extract these factors from the rows. What remains is a Vandermonde determinant in the basis $1,(Z\pm\eta),\ldots,(Z\pm\eta)Z^{2k-3}$ up to the same column permutation and scalar for both signs. Hence
$$
    \frac{D_+(X,\infty)}{D_-(X,\infty)}
        =\prod_{u\in C_0}\frac{z_u-\eta}{z_u+\eta}
        =\prod_{u\in A}\frac{(X-u)^d+\eta}{(X-u)^d-\eta}.              \tag{6}
$$
The second equality follows because the two products $\prod_{u\in\mathbb F_p}((X-u)^d\pm1)$ both equal $(X^p-X)^d$, by counting their simple factors. Thus the difference of the two orders at $t$ is $-\eta G(t,\infty)$.

For finite $s$ use the determinant-one change of chart $(U,V)\mapsto(V,sV-U)$. It sends $s$ to infinity. For each other source label $u$ the resulting lift must be divided by $[s,u]$ to become standard. The transformed single-character sum at the image of $t$ is $\chi([s,t])G(t,s)$, by taking the bracket of the normalized lifts. On the complementary source, renormalizing the lifts changes the relative sign of the two determinants by
$$
         \chi\left(\prod_{v\in E\setminus\{s\}}[s,v]\right)
                =\chi(\Lambda(s)).
$$
Here $s$ itself already has the standard lift after transformation, and the product over all other labels is one by differentiating the full locator. Changing the lift of the variable root multiplies both terms by the same unit. A reverse sign swaps $D_+$ and $D_-$. Thus the order difference is $-\gamma(t,s)G(t,s)$ in every chart. By (4) the sum of orders is
$$
          \mathbf1_A(t)+2\operatorname{ord}_{X=t}R_A(X,s)
                           =(G(t,s)^2+\mathbf1_A(t))/2.
$$
The last equality uses the exact axis vertices, including the occupied endpoint. This proves (1), and removing the coordinate lines and taking the square roots gives (2).

## Why the signs cannot vary independently

There is a second way to check the orientation step after determining the absolute values. On the infinity fiber put $w_t=\operatorname{ord}_{X=t}(D_+/D_-)$ for finite $t$. By (6) the quotient is $1+O(X^{-d})$ at infinity and has no other geometric zeros or poles besides the finite rational labels. Its logarithmic derivative is $\sum_t w_t/(X-t)$. Comparing at infinity gives
$$
                 \sum_{t\in\mathbb F_p} w_t t^j=0\quad(0\le j<d)
                         \quad\text{in }\mathbb F_p .
$$
Hence the word $w$ modulo $p$ is represented by a polynomial $W$ of degree at most $d$. Explicitly sum $w_t(1-(X-t)^{2d})$. Every higher coefficient vanishes by these parity checks.

If the integer squares $w_t^2=G(t,\infty)^2$ are known, put $G_0(X)=\sum_{u\in A}(X-u)^d$. Then $W^2-G_0^2$ has $p$ roots and degree at most $p-1$, so $W=\pm G_0$ with one global choice. Since the absolute values agree as integers and are below $p$, this sign lifts to the integers. The product formula chooses it. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleySignedFiber.lean) proves the low-degree interpolation from the checks and the common-sign conclusion over the field.

## What remains

For $t,s$ distinct in a prescribed exterior set, the difference of the two factor orders is $\gamma(t,s)G(t,s)/2$ up to the fixed order of subtraction. This identifies a signed statistic on the full ordered surface. The total bidegrees, the complete fiber identities and the parity checks alone have not supplied a power saving for the sum of its squares restricted to the prescribed pairs. In particular, exact recovery leaves the [one-fiber question](paley-jet-companion.md#a-remaining-question-on-one-fiber) open.

The [finite probe](../../../scripts/probes/probe_paley_signed_fiber.py) expands both determinants, performs exact polynomial division and compares the entire coefficient tables of (4) up to a constant. It then tests the two orders at every distinct ordered pair with second coordinate exterior, including infinity and source endpoints. The bivariate factorization and identification of the orders are written arguments.
