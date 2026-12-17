# A single character can dominate the whole product excess

Fix $0<β≤1/2$. For each sufficiently large prime $p$, $p^β≤N≤√p$, and any prescribed nonprincipal multiplicative character $χ$, there exist disjoint $N$-sets $A,B⊂𝔽_p$ with
$$
 F(χ)\gg(N\log p)^{-1/2},\qquad
 \max_{ψ\notin\{1,χ,\bar χ\}}F(ψ)\ll\sqrt{\log p}/N,             \tag{1}
$$
where $F(ψ)=|E_{a∈A,c∈B}ψ(c-a)|$. In particular this holds when $χ$ is quadratic. All characters are extended by zero at zero. The result uses two polynomial-sized sets, with **power-sized** bias. It does not construct a subpower-biased rectangle.

Consequently, for $χ$ quadratic and any fixed integer $r>1/β$,
$$
           ∑_{ψ≠1} F(ψ)^{2r}=(1+o(1))F(χ)^{2r}.                \tag{2}
$$
In fact the relative contribution of all other nonprincipal characters is $O_r(p(\log p)^{2r}/N^r)$. At $p≡3\pmod4$ this holds also when summing only odd characters. Hence the [unsigned product identity](paley-product-upper.md) does not in general force companion pairs even when both sets have polynomial size and the designated coefficient exceeds each companion by a power of $p$.

## Choosing the first set

Write $W_ψ(c)=∑_{a∈A} ψ(c-a)$. A uniform $N$-set $A$ satisfies for some absolute constant $C$
$$
             |W_ψ(c)|≤L=C\sqrt{N\log p}
                  \quad\text{for all }c,\ ψ≠1                 \tag{3}
$$
with probability tending to one. Indeed sample without replacement, using the martingale of conditional expectations of the sum. Changing one exposed site changes the conditional expectation by at most two by transposition coupling. Apply Azuma to both real and imaginary parts, then a union bound over fewer than $p^2$ tests. Fix such an $A$.

We have
$$
 E_c |W_ψ(c)|^2=N-N^2/p,
 \qquad
 |E_c W_ψ(c)\overline{W_φ(c)}|\ll NL/√p
        \quad (ψ,φ≠1,\ ψ≠φ),                               \tag{4}
$$
with uniform $c$ on the field. For the first equality the off-diagonal complete sums are $-1$ by a fractional linear substitution, and the diagonal gives $p-1$. For the second, diagonal terms vanish. For $a≠b$ put $c=a+(b-a)t$. Each complete sum is
$$
       (ψ\bar φ)(b-a)∑_t ψ(t)\bar φ(t-1).
$$
The last sum has magnitude at most $√p$ by [the multiplicative Weil bound, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35), using one primitive character and two distinct roots. The sum of the phases over $a,b$ is bounded by $NL$ using (3) for $ψ\bar φ$. This proves (4).

## Choosing the second set

Let $U(c)=\Re W_χ(c)$. Then $E_c U^2\gg N$ by (4), using $φ=\bar χ$ in the nonreal case. Select points outside $A$ by independent Bernoulli variables with probabilities
$$
              λ(c)=\frac Np\left(1+\frac{U(c)}{2L}\right)
              \qquad(c∉A),
$$
and use probability zero on $A$. These probabilities lie in $[0,1]$. Call the resulting set $B_0$. Its expected size is $N+O(N^2/p)$ since $E U=0$. For $Z_ψ=N^{-2}∑_{c∈B_0} W_ψ(c)$ one has
$$
 E Z_ψ=\frac{E_c W_ψ(c)U(c)}{2NL}
                   + O(L/p)\qquad(ψ≠1).
$$
The error discards the $N$ forbidden sites by (3). Thus $\Re E Z_χ\gg1/L$, since $L^2/p=o(1)$, while $|E Z_ψ|\ll1/√p+L/p$ for all other nonprincipal characters apart from $\bar χ$.

For a fixed $ψ$ the unnormalized sum has total variance at most $(3N/2) E_c |W_ψ|^2≤2N^2$ and each centered term has magnitude at most $L$. By Bernstein's inequality for the real and imaginary parts, with a sufficiently large constant the probability of error above $C' N√{\log p}$ is $O(p^{-3})$ since $L√{\log p}=o(N)$. A union bound makes $|Z_ψ-E Z_ψ|\ll√{\log p}/N$ simultaneous. With probability at least $3/4$ one also has $||B_0|-N|=O(√N)$ by Chebyshev. Choose one outcome satisfying both. Add or remove $O(√N)$ sites outside $A$ to make the size exactly $N$. By (3) every normalized sum changes by at most $O(√N L/N^2)=O(√{\log p}/N)$. This is $o(1/L)$ and proves (1).
