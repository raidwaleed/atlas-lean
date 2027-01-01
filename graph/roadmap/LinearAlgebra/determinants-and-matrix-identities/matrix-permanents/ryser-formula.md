# Ryser's formula for the permanent

Let $R$ be a commutative ring with identity, let $n \ge 1$, and let $A = (a_{ij})$ be an $n \times n$ matrix over $R$. The [permanent](the-unsigned-permutation-sum.md) of $A$ is $\operatorname{per}(A) = \sum_{\sigma} \prod_{i=1}^{n} a_{i \sigma(i)}$, where $\sigma$ runs over the permutations of $\{1, \dots, n\}$. Then

$$
\operatorname{per}(A) = \sum_{S \subseteq \{1, \dots, n\}} (-1)^{n - |S|} \prod_{i=1}^{n} \sum_{j \in S} a_{ij},
$$

where the sum over the empty set of columns is $0$.

## Expansion

Expand the product for a fixed $S$: it is the sum of the products $\prod_i a_{i f(i)}$ over all maps $f$ from $\{1, \dots, n\}$ to $S$. So in the whole sum the product that belongs to a map $f$ from $\{1, \dots, n\}$ to itself has as coefficient the sum of $(-1)^{n - |S|}$ over all $S$ that contain the image of $f$. If the image has $k$ elements, this coefficient is $(1 - 1)^{n - k}$. It is $1$ if $k = n$, that is, if $f$ is a permutation, and $0$ if $k < n$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Ryser's book for the formula for the permanent by inclusion and exclusion, compare the statement with it and give the place.

## Depends on

- [The unsigned permutation sum](the-unsigned-permutation-sum.md), where the product runs over the columns, which gives the same sum

## Proof depends on

None.

## Sources

- H. J. Ryser, *Combinatorial Mathematics*, Carus Mathematical Monographs 14, Mathematical Association of America, 1963 (not read; unverified).
