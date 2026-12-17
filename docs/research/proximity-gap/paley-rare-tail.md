# A converse for the Paley exceptional-set count

Use the notation of [the seed catalogue](paley-seed-catalogue.md). For $M,N\ge p^\epsilon$ with $M+N\le p$, take a uniformly random ordered pair of **disjoint sets** of those sizes. The cut $C$ permits real vertex weights bounded by one, including zero. It is maximized by signs because the absolute objective is convex separately in each scalar weight. At a threshold $d>0$ define
$$
 I_{M,N}(d)=\min\{s+t:1\le s\le M,\ 1\le t\le N,
 \ \exists\ U,V\text{ disjoint of sizes }s,t,\ stC(U,V)\ge dMN\}.
$$
The empty minimum is infinite. The threshold uses the original normalization $MN$, including in the smaller rectangles. For $12\tau\le d\le1$, $\tau=p^{-\epsilon/100}$, and sufficiently large $p$,
$$
 \boxed{\quad p^{-I_{M,N}(d)}\le \Pr[C(A,B)\ge d]
                  \le p^{-2I_{M,N}(d-6\tau)/5}.\quad}             \tag{1}
$$
There is also a spectral version throughout, replacing $C$ by $D$, $st$ by $\sqrt{st}$ and $MN$ by $\sqrt{MN}$ in the defining constraint.

For the lower bound fix a minimizing pair and ask that the two sets contain it. This event has probability
$$
 (M)_s(N)_t/(p)_{s+t}\ge p^{-s-t}
$$
with falling factorials. Pad both weight vectors by zeros. For the upper bound, the two successive restrictions in the seed catalogue retained a bilinear sum at least $(d-6\tau)MN$. Hence $s+t\ge I_{M,N}(d-6\tau)$, and the same union bound costs at most $p^{-0.4(s+t)}$ at the smallest possible surviving sum of sizes, with all choices included. The spectral case uses the corresponding lower bound $(d-6\tau)\sqrt{MN}$, since restricting unit vectors only decreases their norms.

The [Lean lemma `padded_cut`](../../../ArkLib/Research/ProximityGap/Frontier/PaleyRareCut.lean)
proves the finite lower bound for real weighted cuts by counting simultaneous
permutations of the two sides. Start with a disjoint pair of extensions of
the witness. Every pair of disjoint sets of the same sizes has the same
number of preimages under relabelling. The upper estimate, the spectral
case and the asymptotic equivalence remain written arguments.

## One threshold per size exponent

The following two uniform statements are equivalent.

1. For each $\alpha>0$ there is a $\kappa>0$ such that all disjoint rectangles with both sides at least $p^\alpha$ have unweighted absolute mean $O_\alpha(p^{-\kappa})$.
2. For each fixed $0<\epsilon\le1/4$, put $L=\lceil p^\epsilon\rceil$ and $d=p^{-\epsilon/200}$. There is $\eta>0$ such that for all sufficiently large primes the uniformly random disjoint $L$-sets obey
$$
                  \Pr[C(A,B)\ge d]\le p^{-p^\eta L\sqrt d}.        \tag{2}
$$

The [sharper prime bound](paley-sharp-tail.md) gives an exponent of $(1-\epsilon/200-o(1))L\sqrt d$. The earlier exponent in the seed catalogue is $L\sqrt d/2$. Here $L$ denotes the size of each set, separately from the seed length in that proof. Its range assumption $12\tau\le d$ holds eventually because $d=\sqrt\tau$. The independent red-blue restriction in the seed catalogue transfers statement 1 to arbitrary overlapping sets if desired. Thus a power improvement of the exponent at one prescribed threshold per size would suffice. The formulation does not assume the probability is positive.

Suppose first that statement 1 holds. Every pair in the definition of $I_{L,L}(d-6\tau)$ has $s,t\ge (d-6\tau)L\ge p^{\epsilon/2}$ for large $p$. On such pairs $C(U,V)\ll p^{-\gamma}$ for some $\gamma>0$. Indeed the maximum is attained by signs. Split them into four ordinary rectangles, apply statement 1 with $\alpha=\epsilon/3$ on those with sufficiently large sides and bound every smaller piece trivially by $p^{-\epsilon/6}$ after normalization. Thus
$$
                st\gg p^\gamma d L^2,\qquad
                s+t\gg p^{\gamma/2}L\sqrt d .
$$
Apply (1) and decrease the exponent to obtain (2).

Conversely suppose statement 1 fails. There is a sequence of primes tending to infinity and disjoint rectangles with both sizes at least $p^\alpha$ for some fixed $\alpha>0$ and absolute mean $\rho=p^{-o(1)}$. Take $\epsilon=\min(\alpha/2,1/4)$ and the prescribed $d,L$. Eventually $d<\rho$. Put $s=\lceil L\sqrt{d/\rho}\rceil$. Independently sampling uniform $s$-subsets of the two original sides preserves the signed mean in expectation, so some two such subsets have absolute mean at least $\rho$. Consequently $I_{L,L}(d)\le2s=p^{o(1)}L\sqrt d$. The lower bound in (1) contradicts (2). This direction uses arbitrary padding by zero weights and is why the tail in (2) is stated for $C$.

Equivalently, on any sequence where $\Pr[C(A,B)\ge d]\ge p^{-p^{o(1)}L\sqrt d}$, the upper estimate in (1) gives a pair of total size at most $p^{o(1)}L\sqrt d$ and weighted sum at least $(d-6\tau)L^2$. Both sides have size $p^{\epsilon-\epsilon/400+o(1)}$ by the product and sum bounds. Their relative weighted bias is $p^{-o(1)}$. Splitting signs and discarding small pieces then gives unweighted disjoint witnesses on polynomial sides. This locates the obstruction for the adaptive question. It does not give the additional factor $p^\eta$.

## Finite replay

Run `python3 -B scripts/probes/probe_paley_rare_tail.py`. It exhausts the cut signs and all disjoint ordered sets in several small fields, checks the exact inclusion probability and pad-by-zero lower bound at every integer cut threshold, and tests 84,540 signed subset averages. The asymptotic upper bound uses the separate seed-catalogue proof.
