# Equality edges of goods outside a tight set

In the setting of [Invariant of a price vector in a linear Fisher market](invariant-of-a-price-vector-in-a-linear-fisher-market.md), let $p$ be a price vector with every $p_j > 0$ that satisfies the Invariant. For $R \subseteq A$ let $m(R) = \sum_{j \in R} p_j$ and let $\Gamma(R)$ be the set of buyers adjacent in the [equality subgraph](equality-subgraph-and-flow-network-of-a-price-vector.md) $G(p)$ to a good of $R$. For $T \subseteq B$ let $m(T) = \sum_{i \in T} e_i$. Let $S \subseteq A$ be maximal under inclusion among the sets with $m(S) = m(\Gamma(S))$.

**Theorem.** Every good $j \in A \setminus S$ is adjacent in $G(p)$ to some buyer in $B \setminus \Gamma(S)$.

**Proof.** By [the Invariant is a Hall condition](the-invariant-is-a-hall-condition.md), $m(S') \le m(\Gamma(S'))$ for every $S' \subseteq A$. Let $j \in A \setminus S$, and suppose every buyer adjacent to $j$ lies in $\Gamma(S)$. Then $\Gamma(S \cup \{j\}) = \Gamma(S)$, and since $p_j > 0$,

$$m(S \cup \{j\}) = m(S) + p_j > m(S) = m(\Gamma(S)) = m(\Gamma(S \cup \{j\})),$$

which contradicts the Hall condition for $S \cup \{j\}$. ∎

## Depends on

- [Invariant of a price vector in a linear Fisher market](invariant-of-a-price-vector-in-a-linear-fisher-market.md)
- [Equality subgraph of a price vector in a linear Fisher market](equality-subgraph-and-flow-network-of-a-price-vector.md)

## Proof depends on

- [The Invariant is a Hall condition](the-invariant-is-a-hall-condition.md)

## Sources

- N. R. Devanur, C. H. Papadimitriou, A. Saberi and V. V. Vazirani, "Market equilibrium via a primal–dual algorithm for a convex program", *Journal of the ACM* 55(5), Article 22, 2008, <https://doi.org/10.1145/1411509.1411512>: Section 5, the money $m$ and the neighborhood $\Gamma$ (within pages 22:6–22:8), and the tight set and Lemma 5.2 with its proof (page 22:9). Locators are to the published article, read from the copy on the fourth author's university page.
