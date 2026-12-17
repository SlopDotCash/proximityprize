# Capping both sides of order-three interpolation

At length $n=2^{30}$, for every prime $p\ge P_{\rm BLS}$, every injective
evaluation domain in $\mathbb F_p$ and every interleaving width,
`LastJetOutput.certified_production` bounds the list size by
$\lfloor p/2^{128}\rfloor$ for all received words at closed error radius
$(n-A)/n$. The safe error count is $n-A$. A first failure requires at
least one more error.

| Rate | Agreements $A$ | Safe errors | First failure at least | Gain over [V3](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeBracketV3.lean) |
|---|---:|---:|---:|---:|
| 1/2 | 729,249,254 | 344,492,570 | 344,492,571 | 167,934 |
| 1/4 | 483,076,411 | 590,665,413 | 590,665,414 | 138,556 |
| 1/8 | 320,300,333 | 753,441,491 | 753,441,492 | 92,374 |
| 1/16 | 213,733,464 | 860,008,360 | 860,008,361 | 52,991 |

For $p\ge 2^{255}$ a list of up to $2^{127}$ is affordable.
The following profiles take advantage of that extra room.

| Rate | Agreements | Safe errors | First failure at least | $(m,W,v,c)$ |
|---|---:|---:|---:|---|
| 1/2 | 729,197,972 | 344,543,852 | 344,543,853 | (113,63,152,14) |
| 1/4 | 482,987,627 | 590,754,197 | 590,754,198 | (107,84,191,19) |
| 1/8 | 320,235,696 | 753,506,128 | 753,506,129 | (104,99,247,22) |
| 1/16 | 213,679,315 | 860,062,509 | 860,062,510 | (101,113,320,24) |

The [rank argument](../../../ArkLib/Research/ProximityGap/Frontier/LastJetOutput.lean) is common to the
[BLS](../../../ArkLib/Research/ProximityGap/Frontier/LastJetBls.lean) and
[upper-range](../../../ArkLib/Research/ProximityGap/Frontier/LastJetUpper.lean) profiles.

## Where the gain comes from

The existing support limits the exponent of the third derivative to $c$.
At the origin the normalized value is
$TY_1-T^2Y_2+T^3Y_3+T^4E$. Substitute $Y_3-TE$ for $Y_3$.
The error term in this value cancels, so only powers of the third
derivative can introduce $E$. Every output row now has $E$ exponent
at most $c$. Substituting $Y_3+TE$ back preserves divisibility by $T^m$,
so vanishing after truncation in the new coordinates implies vanishing
in the original ones. Rank-nullity therefore lets us use the new row
count as an upper bound on the original rank.

Let $C(t,l)$ count nonnegative triples with sum at most $t$,
weighted sum $b_1+2b_2+3b_3<l$ and $b_3\le c$. Write $z=x+W-
(b_1+2b_2+3b_3)$ for a source monomial with $X$ exponent $x$.
In total jet degree $t$, the block at $z$ has rank at most
$$
\min\big(C(t,W+m-z-t)-C(t,W-z-t),\
          C(t,W+1)-C(t,W-z)\big).
$$
The first difference now uses the same cap as the second. The
proof sums these bounds over $0\le t\le v$ and $0\le z<W+m$.
The four BLS profiles $(m,W,v,c)$ are $(111,62,149,14)$,
$(104,82,186,19)$, $(102,98,241,22)$ and $(99,111,312,24)$.
The file checks the rank budgets, source counts and tiered list charges
with kernel arithmetic. The existing scalar-to-interleaved argument
then applies without a restriction on the center.

This improves the formal V3 lower bounds. The stronger
[written estimates](grand-list-experiments.md), including
[saturated contacts](saturated-contact.md), still need a complete Lean proof. The exact first failures remain open.

See [adapted Taylor coordinates](adapted-taylor-lists.md) and the
[triangular basis for order four](triangular-contact.md) for related written arguments.
