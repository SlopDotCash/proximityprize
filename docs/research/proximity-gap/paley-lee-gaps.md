# Lee weights through the first levels above $2p$

The [periodic staircase theorem](paley-periodic-staircase.md) has an immediate consequence for the [small Lee spectrum](paley-lee.md). At any fixed multiple of $p$, only finitely many patterns of integer coefficients are needed as $p$ varies. We can therefore classify the words by a calculation with independent signs, then use orthogonality for the exact weights near $2p$. In particular a word in this range with large coordinates need not be the two-row word of weight $3(p-1)/2$. There are also three-column corrections giving six possible offsets across the two prime classes.

## The statement

Use the [projective matrix](paley-integral-rs.md#an-orthogonal-integer-basis) $C$, writing $C_u$ for a column. Infinity is its own negative. Take the centered lift $x$ of an extended half-rate Reed–Solomon word, so $|x_t|\le(p-1)/2$. Its Lee weight is $L=\sum|x_t|$. There is an absolute constant $D>0$ such that for every sufficiently large prime the words with
$$
                       L\le 35p/16-D\sqrt p
$$
are exactly these, with distinct column indices in each expression.

1. Sums of at most six signed columns, including the empty sum.
2. Sums of independently signed columns with magnitudes $(2)$, $(2,1)$, $(2,1,1)$ or $(2,2)$. Their weights are $2p$, $2p+1$, either $2p$ or $2p+2$, and $2p+2$, respectively.
3. The [two-row agreement words](paley-lee.md#equality-at-3d) of weight $3(p-1)/2$.
4. For rows $i\ne j$, let $k\notin\{-i,-j\}$ and choose signs $\alpha,\beta,\gamma$. Put $s=\gamma C_k$, $b=(\alpha C_{-i}+\beta C_{-j})/2$ and take
$$
                  x=s+b-\frac p2(s_i e_i+s_j e_j).
$$
The weights are precisely $2p-5,2p-4,2p-1$ if $p\equiv1\bmod4$ and $2p-6,2p-3,2p-2$ if $p\equiv3\bmod4$.

In particular every limit of $L/p$ strictly below $35/16$ belongs to $\{0,1,3/2,15/8,2\}$. All five values occur as limits. Seven signed columns give the next limiting value $35/16$.

## Reduction to a finite list

Take $K=3$ in the periodic theorem. We have $2x=pv+Ca$, where $v$ rounds $2x/p$ to the nearest integer. Both vectors have bounded support and bounded entries independently of $p$. Centering gives $v_t\in\{0,\pm1\}$. Let $q$ be the support size of $v$. Then $q$ is even and $a_{-i}\equiv v_i\bmod2$. Conversely for such a $v$ and integral $a$ with the prescribed parities, $(pv+Ca)/2$ is integral by the one zero in each row, and it is a lift since $2$ is invertible modulo $p$. Centering still has to be checked.

For independent uniform signs $\epsilon_u$, one has uniformly
$$
             L=\frac p2\left(q+\mathbb E\left|\sum a_u\epsilon_u\right|\right)+O(\sqrt p).
                                                                    \tag{1}
$$
The $q$ distinguished rows have magnitude $p/2+O(1)$ each. For the rest expand the absolute value as a multilinear function on the sign cube. Only even products occur, their coefficients and count are bounded, and each nonconstant product sums to $O(\sqrt p)$ by the [complete product estimate](paley-lee.md#why-the-classification-extends-toward-2p). Omitting the distinguished rows and the zero of each column costs $O(1)$. Since the error constant is absolute, take $D$ larger than it. Thus the expression in parentheses must be strictly less than $35/8$.

Averaging over one sign gives $(|z+t|+|z-t|)/2=\max(|z|,|t|)$, so the mean increases weakly with each magnitude. In particular it is at least the largest magnitude.

* If $q\ge4$, an odd coefficient forces the expression to be at least five.
* If $q=0$, write $a=2c$. The mean for $c$ must be below $35/16$. Seven unit coefficients already give $35/16$ by the binomial formula. All coefficients have magnitude at most two. For the patterns $(2,1,1,1)$ and $(2,2,1)$ the means are $9/4$ and $5/2$. This leaves precisely families 1 and 2. The largest mean in family 1 is $15/8$, and all means in family 2 are two.
* If $q=2$, write $i,j$ for the distinguished rows. There are two odd coefficients at $-i,-j$, and the mean for $a$ must be below $19/8$. The odd magnitudes must equal one. The other nonzero magnitudes can only be two, and $(1,1,2,2)$ has mean $5/2$. Thus there is at most one more column. With none, centering chooses the signs of the two distinguished entries uniquely, exactly as in family 3. With one, its contribution $s$ at both rows dominates $b$, so the signs of $v_i,v_j$ must be $-s_i,-s_j$. This gives family 4. The means for $a$ are one and two, respectively.

All four families are centered for large $p$, since at each distinguished row the bounded correction has opposite sign and magnitude at least $1/2$. Their limiting weights divided by $p$ are at most two, so all satisfy the stated upper bound for sufficiently large $p$.

## Exact offsets

For a doubled signed column $2S$ plus up to two unit terms $z$, one has $|2S_t+z_t|=2+S_t z_t$ except at the unique zero of $S$. By orthogonality $L=2p+|z_t|$ with $t$ that zero. Both possibilities for two unit terms occur by choosing their signs. Two doubled columns have twice the Lee weight $p+1$ of two signed columns.

In family 4 let $\ell=-k$ and put
$$
              A=\beta C(i,-j)s_i,\qquad B=\alpha C(j,-i)s_j.
$$
Off $i,j,\ell$ the absolute value is $1+s_t b_t$. At $t=i,j$ it is $p/2-1-s_t b_t$, and at $\ell$ it is $|b_\ell|$. Since $\sum s_t b_t=0$, we get
$$
               L=2p-4-A-B+|b_\ell|.
$$
For finite indices direct multiplication gives
$C(i,-j)C(j,-i)C(i,k)C(j,k)=\chi(-1)C(\ell,-i)C(\ell,-j)$.
If $k=\infty$ the last two factors on the left and both factors on the right are one. If $i=\infty$ the left side reduces to $C(j,k)$, and the right is $\chi(-1)C(-k,-j)=C(j,k)$. The case $j=\infty$ follows by exchanging the rows. Thus $|b_\ell|=\mathbf1_{\{AB=\chi(-1)\}}$. Both signs $A,B$ can be chosen independently, proving the claimed lists.

This classification is a written proof. The [integer probe](../../../scripts/probes/probe_paley_periodic.py) checks the truncation inequality and the exact offsets, including all positions of infinity. Bounds on a fixed multiple of $p$ still permit no conclusion about the general [prescribed-coordinate problem](paley-integral-rs.md#a-formulation-with-no-character-sums).
