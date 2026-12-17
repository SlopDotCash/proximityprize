# The inverse problem for the sixth moment of Paley differences

The [sixth-moment bound](paley-product-upper.md) is $O(p/N^2)$ for two $N$-sets, $N≤√p$. We characterize approaching this scale up to subpower factors. It requires a multiplicative set of size close to $N^2$, with small quotient set, containing a large proportion of the **actual differences counted with multiplicity**. For two low-energy sets this can happen at only a small number of relative translations. We give the latter statement with a power saving and a bound for arbitrary multiplicities.

Let $A,B⊂𝔽_p$ have size $N$, with $p$ prime and odd. Put $L=N^2≤p$, $q=p-1$. On $𝔽_p^×$ take the possibly defective probability measure
$$
 μ_t(x)=L^{-1}\#\{(a,b)∈A×B:b-a-t=x\},
 \qquad S_j(t)=∑_ψ\left|∑_{x≠0}μ_t(x)ψ(x)\right|^j.
$$
Omitting zero does not require $A+t$ disjoint from $B$. For every $0<η≤1$, if $S_6(t)≥ηq/L$, there is $X_t⊂𝔽_p^×$ such that
$$
         |X_t|≥c η^{C} L,\qquad
         |X_t/X_t|≤C η^{-C}L,\qquad μ_t(X_t)≥c η^C .           \tag{1}
$$
All constants $c,C$ here and below are positive and absolute and may vary. Conversely (1) implies $S_{2r}(t)≥c_r η^{C_r} q/L$ for every fixed integer $r≥1$. Thus the same inverse statement holds for every fixed even moment of order at least six, up to changing the powers of $η$.

In particular, (1) describes a sufficient obstruction to improving the unsigned upper bound for the [isolated product count](paley-isolated-products.md) by a fixed power, whenever $A+t,B$ are disjoint, $N≥p^β$, and $r≥4/β$ is fixed. Indeed that count retains a $1-O_r(p^{-β/4})$ fraction of the unrestricted balanced product equalities. If $L≤p^{1-σ}$ for fixed $σ>0$, a moment $(q/L)p^{-o(1)}$ dominates the independent baseline by a power. This obstruction concerns the unsigned method. A large sixth moment need not give a large quadratic coefficient.

## Extracting the multiplicative set

Fix $t$, omit subscripts and let $π$ be the distribution of the quotient of two independent draws from $μ$, keeping only nonzero draws. Then
$$
       π(T)≪\sqrt{|T|/L},\qquad
       S_6/q=∑_{x,y}π(x)π(y)π(xy),                            \tag{2}
$$
by [the ratio argument](paley-product-upper.md). That argument still works on overlapping sets since its line count only overcounts the forbidden zero differences. The decreasing rearrangement satisfies $π_i≪1/√{Li}$ and $π_i≤1/i$, so $∑π^{3/2}≪L^{-1/2}$. In addition, for $0<λ≤1≤H$,
$$
 ∑_{π<λ/L}π^{3/2}≤\sqrt{λ/L},\qquad
 ∑_{π>H/L}π^{3/2}≪1/√{HL}.
$$
For the second estimate there are $O(L/H^2)$ terms and we sum the rearrangement bound. For functions $f,g,h$ on the multiplicative group,
$$
       |∑_{x,y} f(x)g(y)h(xy)|≤\|f\|_{3/2}\|g\|_{3/2}\|h\|_{3/2}
$$
by Hölder on three pair products. Taking $λ=cη^3$, $H=1/λ$, with small absolute $c$, we lose at most $η/(2L)$ from (2) upon restricting all three inputs to
$$
                  T=\{x:λ/L≤π(x)≤H/L\}.
$$
Thus at least $η L^2/(2H^3)$ ordered pairs $x,y∈T$ have $xy∈T$. Writing $s=|T|$ and the fraction of such pairs as $δ$ gives
$$
             cη^C L≤s≤L/λ,\qquad δ≥cη^C .
$$

Here are the details of the graph step. Join two copies of $T$ by these pairs. Call an ordered pair on the left bad if it has fewer than $θs$ common neighbors, $θ=δ^2/128$. For the neighborhood $U$ of a uniform right vertex, $E|U|^2≥δ^2s^2$ and the expected number of bad ordered pairs in $U$ is at most $θs^2$. Thus some $U$ has $|U|^2-64\#\mathrm{bad}(U)≥δ^2s^2/2$. Delete the vertices of $U$ with more than $|U|/4$ bad partners in $U$, obtaining $V$ of size at least $|U|/2$. For each $x,x'∈V$, at least $|U|/2$ vertices $z∈U$ are good partners of both. There are at least $|U|(θs)^2/2$ walks $x,y,z,y',x'$ of length four. Their labels
$$
                 (xy,zy,zy',x'y')∈T^4
$$
recover the walk given $x$, and their alternating product recovers $x/x'$. Choose a single representing pair per ratio in $V/V$. Walk labels for these chosen pairs are all distinct, proving
$$
                       |V/V|≤2s^2/(|U|θ^2)≤Cη^{-C}L .
$$
Since $V⊂T$, $π(V)≥λ|V|/L≥cη^C$. By averaging the denominator in this quotient event, some multiplicative translate $X_t$ of $V$ has $μ_t(X_t)≥π(V)$. This proves (1).

Conversely, writing $X=X_t$, the [Plünnecke–Ruzsa inequality, Theorem 1.2](https://arxiv.org/pdf/1101.3507#page=2) gives $|X^r|≤(|X/X|/|X|)^r|X|$ by using $X^{-1}$ as the first set and $X$ as the second. The $r$-fold product law gives at least $μ_t(X)^r$ mass to $X^r$. Cauchy on this set and character orthogonality give $S_{2r}(t)≥qμ_t(X)^{2r}/|X^r|$ as claimed.

## How many translates can meet the obstruction?

Let $E=∑_x \#\{(a,b):b-a=x\}^2$, including the zero differences. We have the following alternative for any $η$:
$$
 \#\{t:S_6(t)≥ηq/L\}≤Cη^{-C}
 \quad\text{or}\quad
 E≥cη^C\min(N^{8/3},p).                                      \tag{3}
$$
More precisely the second conclusion holds already if two of the sets of witnessing edges
$$
                  W_t=\{(a,b): b-a-t∈ X_t\}
$$
overlap in at least $c'η^{C'} L$ edges for any fixed $c',C'>0$, with constants adjusted accordingly.

For two distinct shifts $t,u$ the number of raw difference values in both witnesses is at most
$$
       |(t+X_t)∩(u+X_u)|≪η^{-C}(L^{2/3}+L^2/p).               \tag{4}
$$
Indeed for each common value $d$ and each $(v,w)∈X_t×X_u$ take the point $((d-t)/v,(d-u)/w)$ in the product of the quotient sets and the line $v x-w y=u-t$. The lines are distinct because $u-t≠0$, and the incidences recover the three inputs. There are at most $Cη^{-C}L^2$ points and lines. Apply [Lewko's point-line estimate, Theorem 1](https://arxiv.org/pdf/2609.27023#page=2) including its density term and divide by $|X_t||X_u|≥cη^C L^2$. Cauchy on the raw difference multiplicities bounds the squared overlap by $E$ times (4). This yields the second conclusion of (3) for a pair with substantial overlap. Finally each $W_t$ has density at least $ρ=cη^C$, so among more than $2/ρ^2$ such sets some two have intersection density at least $ρ^2/2$ by the second moment of their indicator sum. This proves (3).

For example if $E≤p^{-σ}\min(N^{8/3},p)$ for fixed $σ>0$, then for some $c(σ)>0$ the decreasing rearrangement of $S_6(t)$ satisfies
$$
               S_6^{*}(j)≪\frac q{N^2}\left(j^{-c}+p^{-c}\right).
$$
Indeed (3) gives a polynomial tail down to $η=p^{-c}$ for sufficiently small $c$, and the uniform bound covers the first indices. In particular for $N=p^{α+o(1)}$ with $0<α<1/2$ and $E=N^{2+o(1)}$, every prescribed polynomial-sized family of distinct translations has a power gain on average relative to $q/N^2$. The zero shift may itself be exceptional. A saving on this scale alone does not show that the isolated excess above one tends to zero.
