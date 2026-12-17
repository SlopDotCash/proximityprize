# Counting all colliding pairs at the two poles

In the prime range $2^{254}\le p<2^{256}$ with $2^{30}\mid p-1$, the half-rate two-pole derivative construction fails by **520,093,667 errors** outside fewer than $2^{104}$ exceptional primes. At **520,092,586 errors** the exceptional count is below $2^{125}$, improving the earlier $2^{126}$ estimate. Each count has its own exceptional set. No field-value separation assumption is needed. This is a written refinement, with the same coset, positive-width, length $2^{30}$ and tolerance $2^{-128}$ hypotheses as [the original two-pole estimate](mca-dual-prime.md). It gives no uniform improvement for the exceptional primes.

Use the existing census and norm argument from that note and [the orientation count](mca-pole-derivative.md). The census gives $N=23125839625857636375866681264198123520$ feasible orientation vectors at each pole before fixing the phase, and lets us retain
$$
M=90141800925247843355251607523557376
$$
distinct tagged formal vectors in one phase. Only collisions within a pole matter. Each unordered same-pole pair costs at most two prime-root incidents across the whole range by the cited norm bound.

## Neither pole can contain most of the vectors

With singleton root and equal sibling occupancies at target seven, the number of occupancy patterns ignoring size and exclusions is $A=F_6(6)=2163685631571$. Here $F_0(h)=[h=0]$ and $F_{d+1}(h)=\sum_{i=0}^2 F_d(h-i)^2$, since the two children must take the same occupancy. Partition feasible orientations by their singleton support. Each support admits every choice of signs except that the excluded generator index, when a singleton, has a prescribed sign. Its feasibility is independent of the remaining signs. There are at most $A$ supports.

For $s$ free singletons the number with a specified phase $(J\bmod512,K\bmod4)$ is at most $2^s/512+2^{64}$. Indeed fixing a starting orientation and dividing the increments by two gives the flip weights $(-j,-1)$ modulo $(256,2)$. At a nontrivial character $(k,t)$ bound the absolute Fourier product by the product of $\max(1,|1+(-1)^t\exp(2\pi\mathrm i kj/256)|)$ over all $1\le j\le127$. When $k=0$ this is one. Otherwise its square is at most the product over all 256 residues by reflection. The character values pair into opposites and each pair contributes at most two because $|1+z||1-z|=|1-z^2|\le2$ on the unit circle. Fourier inversion gives the stated error. The negative pole only reindexes the phase by an involution.

Consequently either pole retains at most
$$
U=\lfloor N/512\rfloor+A2^{64}=45207568474354748899179692027805696
$$
vectors. By convexity of the pair count, the total number of prime-root incidents is at most $2(\binom U2+\binom{M-U}2)$.

## Failure would require large collision classes

For gain $g$ let $r=\lfloor2^{22}/g\rfloor$, $L=\lfloor 2^{128}/r\rfloor$ and $M=aL+b$, $0\le b<L$. If any generator has more than $L$ distinct evaluated vectors counting pole tags, use $r$ disjoint translates at each pole as in the cited construction. The replay checks $(2r-1)M^2<2^{254}$. This gives more than the budget at $520093697-g$ errors.

Otherwise at every one of the 128 primitive quotient roots the $M$ vectors fall into at most $L$ tagged classes. The number of colliding pairs is minimized by classes of sizes $a,a+1$, since moving one element from a class at least two larger to a smaller class decreases the pair count. Hence the number of exceptional primes is at most
$$
\left\lfloor\frac{2(\binom U2+\binom{M-U}2)}
 {128(L\binom a2+ba)}\right\rfloor.
$$

At gain 21 a uniform proof by this route must still exclude simultaneous compression to at most 1703728905916739082469030919208965 tagged values at every generator. This would mean average multiplicity at least 52.90 and at least 2339635215759621398830758984555029782 colliding pairs per generator. The incident bound allows this at some primes.

Run `python3 -B scripts/probes/probe_mca_balanced_derivative.py` from the repository root for the exact arithmetic at gains 21, 30, 512, 1000, 1100 and 1111. The replay imports the existing census numbers and the two-incident theorem as inputs.
