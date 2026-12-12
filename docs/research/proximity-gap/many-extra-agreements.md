# Reusing six errors at every agreement level above five extra hits

Let $n\mid p-1$, $p$ prime, and $k/n\in\{1/2,1/4,1/8,1/16\}$.
On every multiplicative coset of size $n$, uniformly for
$k+6\le t\le n$ and every positive interleaving width,
$$
 L(t)\le 1+O\left(
  \frac{\binom nk}{\binom tk}
            \left(\frac{\log n}{n}+\frac{n^2}{p^2}\right)
                    \right).                                  \tag{1}
$$
Thus the elementary packing count improves by a factor of order
$n/\log n$ in the large-field regime, including at linearly growing
extra agreement. The bound retains the exponential term at the
sponsor rates and therefore does not determine the list threshold
there. This written consequence of the [six-error descent](six-error-descent.md)
uses the column bound and the row classification only. It does
not require the graph estimate or $4\mid n$.

Set aside at most one message with fewer than $(n-k)/2$ errors
by minimum distance. For any remaining message $f$ with actual hit
set $H$ of size at least $t$, vary $A$ over all its $(k+3)$-subsets.
Use just the actual errors $E=G\setminus H$ when testing the five
systems of Section 7 of the linked proof, with
$\lambda(u)=(y(u)-f(u))/L_A(u)$. The robust case gives
$\gg n^6$ ordered six-tuples in good columns, since $|E|\ge n/4$.
The nonrobust case forces
$$
          R_A=f+\frac{c_A U_A L_A}{X^a W_A},\qquad
          1\le a\le3,\quad \deg W_A\le3-a,\quad \deg U_A\le a-1
$$
with the coprimality conditions there. This agrees with the received
word on all but $\epsilon n+2$ of the actual errors. It also agrees
on all but at most two sites of $A$.

Fix any $(k+6)$-subset $I$ of $H$. All nonrobust choices
$A\subset I$ give one rational function $R$ for this $I$.
Indeed any two agree on at least
$$
       |E|-2\epsilon n-4+|A\cap A'|-4
$$
sites, and their cross-product degree is at most $k+8$.
Since $|A\cap A'|\ge k$ and $|E|\ge n/4$, equality follows for
small fixed $\epsilon$ and sufficiently large $n$.

At most $\deg W_A\le2$ sites of $A$ can disagree with $R$.
Every site of $I\setminus A$ where $R$ agrees with $y=f$
must be a root of $U_A$, since it is not a root of $L_A$ and
$U_A$ is coprime to the denominator. Thus there are at most two
such sites as well. If there are any nonrobust choices in $I$,
the set of sites in $I$ disagreeing with $R$ has size at most
five, and the three omitted sites must meet this set. Hence a
uniform $A\subset I$ is nonrobust with probability at most
$15/(k+6)$. Choosing $I$ uniformly first gives the same conclusion
for a uniform $A\subset H$ of size $k+3$.

This proves a row lower bound of $\gg n^6\binom t{k+3}$.
All incidences are distinct since the column and the tuple
recover $A$, then $f$. The
[three-dimensional estimate](six-error-descent.md#6-the-initial-three-dimensional-count)
gives the upper bound
$$
        O\left(\binom n{k+9}(n^2\log n+n^5/p^2)\right)
$$
on incidences. Now $\binom n{k+9}\ll\binom nk$ and
$\binom t{k+3}\gg\binom tk n^{-3}$ for $t\ge k+6$. Division
gives (1). More precisely retaining the three factors gives
$$
 L(t)\le1+O\left(\frac{\binom nk}{\binom tk}
  \frac{(k+1)(k+2)(k+3)}{(t-k)(t-k-1)(t-k-2)}
  \left(\frac{\log n}{n^4}+\frac{1}{n p^2}\right)\right).
$$
At $t-k\gg n$ this particular count saves $n^4/\log n$ over the
interpolation packing estimate when $p\ge n^{3/2}$. This comparison
does not imply superiority over all elementary bounds. For example,
with $k+5$ marked hits and five errors in a $(k+10)$-column there
can be at most one candidate in the column by intersection. That
already saves order $n^5$ at linearly growing excess. The useful
comparison here is near capacity, including **every fixed** excess
$d=t-k\ge6$ where (1) gives $O_d(P n^{-d}\log n)$ for
$P=\binom n{k+1}/n$ and $p\ge n^{3/2}$.
