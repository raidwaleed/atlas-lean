# Ore's defect version of Hall's theorem for finite families

Let $I$ be a finite set, which may be empty, and let $(A_i)_{i \in I}$ be a family of finite sets. The sets $A_i$ may be empty, and sets with different indices may be equal. For a subset $J \subseteq I$, a system of distinct representatives of $(A_i)_{i \in J}$ is an injective map $f$ on $J$ with $f(i) \in A_i$ for all $i \in J$.

Then the largest number of elements of a subset $J \subseteq I$ for which $(A_i)_{i \in J}$ has a system of distinct representatives is equal to

$$\min_{K \subseteq I} \Bigl( |I| - |K| + \Bigl| \bigcup_{i \in K} A_i \Bigr| \Bigr).$$

The empty subset $K$, whose union is empty, is allowed in the minimum.

## Expansion

Let $m$ be the minimum. If $(A_i)_{i \in J}$ has a system of distinct representatives and $K \subseteq I$, then the representatives of the indices in $J \cap K$ are different elements of $\bigcup_{i \in K} A_i$, and at most $|I| - |K|$ indices of $J$ are not in $K$. So $|J| \le m$. For the converse, let $D$ be a set of $|I| - m$ new elements, which are in none of the sets $A_i$, and add them to each $A_i$. The enlarged family satisfies Hall's condition, so it has a system of distinct representatives. At most $|I| - m$ of the representatives are in $D$. The other indices form a set $J$ with at least $m$ elements, and $(A_i)_{i \in J}$ has a system of distinct representatives. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Ore's article for the theorem on the deficiency of a bipartite graph, compare the statement with it and give the place.

## Depends on

- [Distinct representatives of a family of finite sets](../hall-s-marriage-theorem/distinct-representatives-of-a-family-of-finite-s.md), for systems of distinct representatives

## Proof depends on

- [Distinct representatives of a family of finite sets](../hall-s-marriage-theorem/distinct-representatives-of-a-family-of-finite-s.md)

## Related topics

- [Kőnig's theorem for finite bipartite graphs](../k-nig-s-theorem/konig-matching-cover.md)
- [Surplus Minimal Subset](subset-of-surplus-pos-of-is-max.md)

## Sources

- Oystein Ore, *Graphs and matching theorems*, Duke Mathematical Journal 22 (1955), 625–639 (not read; unverified).
