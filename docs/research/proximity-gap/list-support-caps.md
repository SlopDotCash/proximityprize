# How many pairs can have all their common roots in a fixed set?

**Update.** [Counting cross pairs of misses](list-pair-projection.md)
improves ten to **one** at the same support size, with fewer hits
required. The other support sizes and the triple calculations below
remain separate.

At $n=2^{30}$, $K=k-1=n/2-1$, at least $a=722283000$ hits suffice.
This uses only the root bound on the injective grid. It also works at
722292558 and 722350000. Write $Z(f,g)$ for the zeros of $f-g$ on the grid.

**Each set of $3n/8$ sites contains the whole zero set of at most ten
unordered pairs of distinct listed messages.** This counts pairs even
when both endpoints are singletons in a residue partition. By the [unique difference theorem](../../../ArkLib/Research/ProximityGap/Frontier/ListSidon.lean), these differences are distinct up to sign.
For a family of $d$ such sets, at most $10d$ pairs are covered in total.
If all differences among $X$ selected representatives have covered zero
sets, $X(X-1)\le20d$. If the covered pairs are the within-class pairs
of $u$ doubletons and $v$ triples, then $u+3v\le 10d$. For classes
modulo $m$, a quotient set of $3N/8$ sites lifts to such a support
because a difference $X^rQ(X^m)$ has exactly the lifted zeros.

First, edges with zeros contained in a single set $Z$ of $y$ sites
form a matching whenever $y<3a-n-K=556236265$. A common endpoint
$f$ hits outside $Z$ on at least $a-y$ sites. Both neighbours miss
there, forcing at least $3a-y-n>K$ common hits. Thus in any triple
the union of any two pair root sets has at least $556236265$ sites.

Now consider $t$ disjoint groups of $L$ words, all within-group
pair zeros contained in $Z$. Mark $a$ hits of every word. Write
$X=Lt$ and let $d_x$ count marked hits among all $X$ words.
Outside $Z$ at most $t$ hit, so $\sum_{x\in Z}d_x\ge h=Xa-t(n-y)$.
For an integer $q\ge t$, on $Z$ use
$d_x^2\ge (2q+1)d_x-q(q+1)$, and outside use
$d_x^2\ge 2t d_x-t^2$. Adding and using the total marked mass
gives
$$
 (2q+1)h-q(q+1)y+t^2(n-y)
 \le \sum_x d_x^2
 \le X\big(a+(L-1)\min(K,y)+(X-L)K\big).
$$
The last inequality counts ordered pairs. The following choices make
the left side strictly larger than the right side, excluding $t$.

| $L$ | $y/n$ | $t$ | $q$ | Strict gap at 722283000 |
|---:|---:|---:|---:|---:|
| 2 | 3/8 | 11 | 21 | 58948824 |
| 2 | 49/128 | 48 | 91 | 7373120 |
| 3 | 11/16 | 12 | 29 | 190731180 |
| 3 | 5/8 | 3 | 7 | 276473944 |

Thus at most 11 disjoint triples have all their within-triple pair zeros
in a single set of $11n/16$ sites, and at most two do in $5n/8$.
Triples here must be disjoint. The matching argument applies only to
the two pair rows. Replay with `python3 -B scripts/probes/probe_list_support_caps.py`.
A small cover of the actual root sets is not automatic. A single
difference may already have more than $3n/8$ roots.
