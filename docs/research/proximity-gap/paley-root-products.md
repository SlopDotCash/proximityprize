# Removing products of shifted roots

In the [scalar list formulation](paley-folded-list.md), a marker $y$ at challenge $x$ tests whether $x+y$ is a square. Multiply two tests at the same challenge. A large row imbalance forces a large quadratic bias among these products. In a prime field that bias must survive arbitrary deletion of a set of almost $n^{3/2}$ product labels, on almost all challenges of a set with no small row.

## Finite statement

Let $W\subseteq\mathbb F_p$ have size $n$, with $p$ odd and $n^3\le p^2$. Set
$$
 b_x=\sum_{y\in W}\chi(x+y),\qquad
 K_E(x)=\sum_{\substack{y,z\in W,\ y\ne z\\(x+y)(x+z)\notin E}}
               \chi((x+y)(x+z)).
$$
Let $D_E(x)$ count ordered distinct pairs removed by the condition on $E$. Both $E\subseteq\mathbb F_p$ and a nonempty set $J\subseteq W$ can be chosen after inspecting all the entries. For $m=|J|$ we have
$$
 \boxed{\quad
  \frac1{mn^2}\sum_{x\in J} b_x^2
     \le \frac1{mn^2}\sum_{x\in J}K_E(x)
         +\frac1n+C\sqrt{\frac{|E|}{n\sqrt m}} .\quad}              \tag{1}
$$
The constant $C$ is absolute. More precisely,
$$
 \#\{x\in W:D_E(x)\ge t n^2\}\ll\frac{|E|^2}{n^2t^4}\qquad(t>0).      \tag{2}
$$
Thus for any $0<\gamma<1/2$ and $|E|\le n^{3/2-\gamma}$, all but $O(n^{1-3\gamma/2})$ challenges satisfy
$$
                    K_E(x)\ge b_x^2-n-n^{2-\gamma/8}.
$$
For example, if every $b_x\ge n^{1-o(1)}$, the same mask still leaves a positive sum of size $n^{2-o(1)}$ at every nonexceptional challenge. The exceptional challenges may depend on the mask.

## Proof by point-plane incidences

Multiplicativity and the diagonal bound give
$$
                   b_x^2\le K_E(x)+n+D_E(x).
$$
For a set $A$ of size $m$ and $B$ of size $n$, let
$$
 R(v)=\#\{(x,y,z)\in A\times B^2:(x-y)(x-z)=v\}.
$$
We show, whenever $mn^2\le p^2$, that
$$
                           \sum_v R(v)^2\ll m^{3/2}n^3 .                \tag{3}
$$
A collision $(x-y)(x-z)=(a-b)(a-c)$ is the incidence of the point and plane
$$
         (X,Y,Z)=(x,b+c,x^2-bc),\qquad
         Z=(y+z)X-aY+a^2-yz .
$$
Each point and plane has multiplicity at most two because sum and product determine an unordered pair. The numbers of distinct points and planes are both $m\binom{n+1}2$.

Every line contains at most $2n$ points of this set. At fixed $X$ the points lie on $n$ lines $Z=X^2-b(Y-b)$ of distinct slopes with at most $n$ contributing points for each fixed $b$. A test line either coincides with one such line or meets each at most once. On any line with varying $X$, substitute $Y=dX+e$, $Z=fX+g$. For each $b$ the condition $X^2-b(dX+e-b)=fX+g$ is monic quadratic in $X$, so there are at most two choices. [Rudnev's theorem, in de Zeeuw's Theorem 1.1](https://arxiv.org/pdf/1612.02719#page=1), now gives
$$
                 \sum_v R(v)^2\ll(mn^2)^{3/2}+n(mn^2)\ll m^{3/2}n^3 .
$$

Apply (3) with $A=J,B=-W$. Cauchy–Schwarz gives
$$
                 \sum_{x\in J} D_E(x)
                 \le\sum_{v\in E}R(v)\ll |E|^{1/2}m^{3/4}n^{3/2}.
$$
This proves (1). Take $J$ to be precisely the exceptional set in (2) if it is nonempty and rearrange. The claimed exponent uses $t=n^{-\gamma/8}$.

## What this changes in the list problem

Use the parameters of the [folded-list criterion](paley-folded-list.md), so that $b_x=2L_W(x)-n$. The following is another equivalent target. Fix any $0<\gamma<1/2$. For arbitrarily small fixed $\beta>0$ there should exist $\xi>0$ such that, for all sufficiently large $p$ and every eligible $W$, one can choose **both** a mask $E$ with $|E|\le n^{3/2-\gamma}$ and a subset $J\subseteq W$ with $|J|\ge n^{1-\gamma}$ satisfying
$$
                   \sum_{x\in J} K_E(x)\le |J| n^{2-\xi}.              \tag{4}
$$
Indeed $|E|/(n\sqrt{|J|})\le n^{-\gamma/2}$. Thus (1) gives some $x\in J$ with $|b_x|/n\ll(n^{-\xi}+n^{-1}+n^{-\gamma/4})^{1/2}$, enough for the one-sided list test. Conversely unrestricted discrepancy bounds $\sum_{x\in W}|b_x|$ by $O(n^2p^{-\delta})$ for some $\delta>0$. Partition the rows by sign, apply discrepancy at exponent $\beta/2$ to each part of size at least $p^{\beta/2}$, and use the trivial bound on the rest. Since $b_x^2\le n|b_x|$, use $J=W$ and $E=\varnothing$ in (4).

For instance, one can remove every product occurring at least $n^{3/2+\gamma}$ times among all the triples of $W$ and stay inside the size allowance. This discards concentrated product values. It still leaves a problem of cancellation on the other values.

To see where primality enters, take $A=B=\mathbb F_s$ inside $\mathbb F_{s^2}$ instead. All products remain in the subfield. The total mass $s^3$ on at most $s$ labels gives squared norm at least $s^5$, exceeding the $O(s^{9/2})$ proposed by (3) with $m=n=s$. The point-plane theorem uses the characteristic in its size hypothesis. In this example $s^3$ exceeds the square of the characteristic for large $s$ even though it is below the square of the ambient field size.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyProductRemoval.lean) proves the bound for a single list and every deletion mask, and the collision equivalence. The application of Rudnev's theorem, the count of exceptions and the asymptotic equivalence are written. The uniform bound (4) remains missing.
