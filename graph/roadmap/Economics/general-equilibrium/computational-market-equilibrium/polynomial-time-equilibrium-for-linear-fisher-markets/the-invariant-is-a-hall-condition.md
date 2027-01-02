# The Invariant is a Hall condition

In the setting of [Invariant of a price vector in a linear Fisher market](invariant-of-a-price-vector-in-a-linear-fisher-market.md), let $p$ be a price vector with every $p_j > 0$. For $S \subseteq A$ let $m(S) = \sum_{j \in S} p_j$ and let $\Gamma(S)$ be the set of buyers adjacent in the [equality subgraph](equality-subgraph-and-flow-network-of-a-price-vector.md) $G(p)$ to a good of $S$. For $T \subseteq B$ let $m(T) = \sum_{i \in T} e_i$.

**Theorem.** $p$ satisfies the Invariant if and only if $m(S) \le m(\Gamma(S))$ for every $S \subseteq A$.

**Proof.** The cut separating $\{s\}$ has capacity $m(A)$, so the Invariant says that every $s$–$t$ cut has capacity at least $m(A)$. A cut is determined by the goods $A_1 \subseteq A$ and buyers $B_1 \subseteq B$ on the source side; write $A_2 = A \setminus A_1$ and $B_2 = B \setminus B_1$. Its capacity is infinite if some edge of $G(p)$ joins $A_1$ to $B_2$, and otherwise equals $m(A_2) + m(B_1)$.

Suppose $m(S) \le m(\Gamma(S))$ for all $S$. A cut of finite capacity has $\Gamma(A_1) \subseteq B_1$, so its capacity is

$$m(A_2) + m(B_1) \ge m(A_2) + m(\Gamma(A_1)) \ge m(A_2) + m(A_1) = m(A).$$

Conversely, suppose the Invariant holds and let $S \subseteq A$. The cut with $A_1 = S$ and $B_1 = \Gamma(S)$ has finite capacity $m(A \setminus S) + m(\Gamma(S))$, which is at least $m(A)$, so $m(\Gamma(S)) \ge m(S)$. ∎

## Depends on

- [Invariant of a price vector in a linear Fisher market](invariant-of-a-price-vector-in-a-linear-fisher-market.md)
- [Equality subgraph of a price vector in a linear Fisher market](equality-subgraph-and-flow-network-of-a-price-vector.md)

## Proof depends on

- [Flow network of a price vector in a linear Fisher market](flow-network-of-a-price-vector-in-a-linear-fisher-market.md)

## Sources

- N. R. Devanur, C. H. Papadimitriou, A. Saberi and V. V. Vazirani, "Market equilibrium via a primal–dual algorithm for a convex program", *Journal of the ACM* 55(5), Article 22, 2008, <https://doi.org/10.1145/1411509.1411512>: Section 5, the money $m$ and the neighborhood $\Gamma$ (within pages 22:6–22:8), and Lemma 5.1 with its proof by cuts (page 22:9). Locators are to the published article, read from the copy on the fourth author's university page.
