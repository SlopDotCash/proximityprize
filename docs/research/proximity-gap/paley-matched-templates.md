# Prescribed row sets admit low-multiplicity pair and triple templates

For every even $m\le\sqrt p$ and **every** $m$-set $A\subseteq\mathbb F_p$, one can partition $A$ into pairs such that the affine maps carrying $(0,1)$ to the pairs have
$$
 D=\max_{h\ne1}\#\{(i,j):g_jg_i^{-1}=h\}=O(1).
$$
The implied constant is absolute. In fact either order of each output pair can be chosen after the partition. For $3\mid m$ and arbitrary $m$-sets in the projective line, use triples and projectivities with template $(0,1,\infty)$. For all sufficiently large $m\le\sqrt p$ one can then take $D\le3$.

The result concerns a common prescribed row set, with **no change of partner or vertex weights**. In particular the small-template issue in the [map collision estimate](paley-map-collisions.md) persists for the original operator even under a bounded maximum relative multiplicity.

## Bad configurations in a random partition

Let $d=2,3$ respectively, and partition $A$ uniformly at random into unordered $d$-sets. For each nonidentity transformation $h$ in the appropriate group, draw directed edges $U\to hU$ whenever both blocks occur and they are different. Every vertex has indegree and outdegree at most one. Choosing an edge and erasing all edges touching its endpoints erases at most three directed edges. Thus more than $3(q-1)$ edges force $q$ vertex-disjoint edges. Every equality $g_jg_i^{-1}=h$ for $h\ne1$ yields such an edge, since the maps are uniquely determined by their ordered images.

For a fixed $h$ put $r_h=|A\cap h^{-1}A|$. A bad event requires $q$ specified source blocks and their images under $h$, all $2q$ blocks pairwise disjoint. Its probability for $m\ge4dq$ is
$$
 \prod_{i=0}^{2q-1}\binom{m-di-1}{d-1}^{-1}
 \le ((d-1)!(2/m)^{d-1})^{2q}.
$$
To see this, expose the block of a chosen element of each prescribed block in turn. There are at most $r_h^{dq}/q!$ events for this $h$. At most $2r_h^{dq-1}/(q-1)!$ involve any one specified site, by placing it in a source or a target and choosing the other elements of that source, then the remaining unordered sources. Events need only be counted for $r_h\ge dq$.

For triples, the [rich-projectivity estimate](paley-rich-projectivities.md) gives $\sum_{r_h\ge6}r_h^6\ll m^7$. Indeed above a sufficiently large absolute threshold the tail is $O(m^6/u^5)$ at occupancy $u$, allowing two losses at infinity. Below the threshold count maps on three distinct inputs and outputs, giving $O(m^6)$ maps. Dyadic summation proves the bound. Use $q=2$. The total probability of any bad event is $O(m^7/m^8)=O(1/m)$. This proves the triple assertion.

## Uniformly bounded multiplicity for pairs

For affine maps the [point-line estimate](paley-affine-amplification.md#tools-and-conventions) gives
$$
      \sum_{r_h\ge2}r_h^4\ll m^5
$$
by the $O(m^4/u^3)$ tail at large occupancy and the two-input count at bounded occupancy. Thus for fixed $q\ge3$, $\sum_{r_h\ge2}r_h^{2q-1}\ll m^{2q}$, with constant independent of $q$ since $r_h^{2q-1}\le m^{2q-5}r_h^4$. The sum of the probabilities of bad events containing any fixed site is at most
$$
                    C\frac{4^q}{(q-1)!}
$$
for an absolute $C$. Take a fixed $q$ large enough that this is at most $1/(16q)$, and assume $m\ge8q$. Every event involves $4q$ sites, so the sum of probabilities over events sharing a site with it, including itself, is at most $1/4$.

Here is a direct avoidance argument. Call two events neighbors if they share a site. For any event $E$ and collection of non-neighbors $\mathcal N$, conditioning on their avoidance cannot increase the probability of $E$, whenever defined. In fact, start with the unconditional random matching, remove the sites specified by $E$, retain every pair contained in the complement and rematch the leftover sites there uniformly. By symmetry this produces a uniform matching of the complement, exactly its law conditioned on $E$. Every event in $\mathcal N$ that occurred before the removal still occurs. Thus the probability of avoiding all of $\mathcal N$ given $E$ is no greater than the unconditional probability, proving the claim by Bayes.

Induct on the number of other events avoided. All such avoidance probabilities are positive and the conditional probability of a further event $E$ is at most $2\Pr(E)$. For the induction step positivity follows by removing one condition and using the previous bound, since each $\Pr(E)\le1/4$. Condition first on avoiding the non-neighbors of $E$. If any neighbors remain, their total conditional probability is at most $2\cdot1/4$ by induction. Imposing their avoidance therefore costs a factor at most two on the conditional probability of $E$. If there are none the preceding coupling already suffices. This proves simultaneous avoidance, so $D\le3(q-1)$. When $m<8q$ simply bound $D\le m/2$.

## Consequence for a possible inverse theorem

For $m=n\ge p^{3/8+\epsilon}$ and $m\le\sqrt p$ the pair partition with $t=m/2$ makes all numerical terms on the right of the affine map collision estimate power-small. For $m=n\ge p^{5/12+\epsilon}$ the analogous statement holds for the triple partition with $t=m/3$. Losing at most two sites to attain divisibility costs $O(m^{-1/2})$ in relative operator norm. Hence any power-saving extension under just those incidence conditions to templates of size two or three, respectively, would already prove the corresponding arbitrary-set theorem in these ranges. The argument also works for every subrectangle after a new choice of partition.

There is no inference of actual large Paley bias here. At these fixed template sizes the complete moment used in the estimate cannot be $O_r(p)$ for fixed $r$. Away from the template, partition the columns by their at most $2^d$ sign vectors. Cauchy gives $\gg p^2$ ordered pairs with equal vectors, on which the normalized Gram is one. In particular, retaining an arbitrary common partner and bounding the number of repeated relative maps cannot justify that specific complete-moment step.
