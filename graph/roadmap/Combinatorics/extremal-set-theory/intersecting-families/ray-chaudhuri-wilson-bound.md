# The Ray-Chaudhuri–Wilson bound for uniform families with few intersection sizes

Let $n$ and $k$ be integers with $0 \le k \le n$, and let $L$ be a set of $s \ge 0$ integers $l$ with $0 \le l < k$. Let $X$ be a set with $n$ elements, and let $\mathcal{F}$ be a set of subsets of $X$ with exactly $k$ elements each, such that $|A \cap B| \in L$ for all $A, B \in \mathcal{F}$ with $A \ne B$. The set $\mathcal{F}$ may be empty. Then

$$|\mathcal{F}| \le \binom{n}{s}.$$

## Expansion

Consider real functions on $\{0, 1\}^X$, the set of all families $(x_i)_{i \in X}$ with $x_i \in \{0, 1\}$. For $A \in \mathcal{F}$ let $f_A(x)$ be the product of the factors $\sum_{i \in A} x_i - l$ over all $l \in L$. For each subset $I \subseteq X$ with fewer than $s$ elements let $g_I(x) = \bigl( \sum_{i \in X} x_i - k \bigr) \prod_{i \in I} x_i$. At the characteristic vector of $B \in \mathcal{F}$ all functions $g_I$ vanish, $f_A$ vanishes for $A \ne B$, and $f_B$ does not vanish. So in a linear relation between all these functions the coefficients of the functions $f_A$ are zero. If some $g_I$ had a coefficient different from zero, then for such a set $I$ with the least number of elements the value of the relation at the characteristic vector of $I$ would be this coefficient times $|I| - k$, which is not zero. So the functions $f_A$ and $g_I$ are linearly independent. Since $x_i^2 = x_i$, all of them are linear combinations of the products $\prod_{i \in J} x_i$ with $|J| \le s$. The number of these products exceeds the number of the functions $g_I$ by $\binom{n}{s}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Ray-Chaudhuri and Wilson for the bound for uniform families with $s$ intersection sizes, and in the article of Alon, Babai and Suzuki for the proof by polynomials, compare the statement with them and give the places.

## Depends on

- [Uniform hypergraphs](../uniform-hypergraphs/is-uniform.md)

## Proof depends on

- [Unique finite coefficient expressions](../../../LinearAlgebra/bases-and-dimension/linear-independence/unique-finite-coefficient-expressions.md), for linear independence
- [A linearly independent family is no larger than a finite spanning set](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)

## Related topics

- [Families of sets of odd size with even pairwise intersections](odd-sizes-and-even-intersections.md)

## Sources

- D. K. Ray-Chaudhuri and R. M. Wilson, *On t-designs*, Osaka Journal of Mathematics 12 (1975), 737–744 (not read; unverified).
- N. Alon, L. Babai and H. Suzuki, *Multilinear polynomials and Frankl–Ray-Chaudhuri–Wilson type intersection theorems*, Journal of Combinatorial Theory, Series A 58 (1991), 165–180 (not read; unverified).
