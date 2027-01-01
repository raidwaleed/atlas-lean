# Number of linearly separable dichotomies of a two-module grid code

Let two grid modules have periods $a$ and $b$, natural numbers, and let $C_{(a,b)}$ be the set of their [grid-like patterns](grid-like-patterns-of-a-modular-grid-code.md): the vectors $c\in\mathbb R^a\times\mathbb R^b$ whose entries lie in $\{0,1\}$ and sum to one over the cells of each of the two modules. Let $N_{a,b}$ be the number of [realizable dichotomies](linearly-separable-dichotomies-of-a-modular-grid-code.md) of $C_{(a,b)}$: the sets $\{c\in C_{(a,b)}:\ w^{\mathsf T}c>\theta\}$ with $w\in\mathbb R^a\times\mathbb R^b$ and $\theta\in\mathbb R$, the empty set and the whole of $C_{(a,b)}$ included. Here $w^{\mathsf T}c$ is the sum of the products of corresponding entries of $w$ and $c$. Then

$$N_{a,b}=\sum_{k=0}^{\min(a,b)}(k!)^2\,S(a+1,k+1)\,S(b+1,k+1),$$

where $S(n,k)$ is the Stirling number of the second kind, the number of partitions of an $n$-element set into $k$ nonempty blocks.

See [Generating function of negative-index poly-Bernoulli numbers](../../../../NumberTheory/special-numbers/euler-genocchi-poly-bernoulli/poly-bernoulli-numbers/poly-bernoulli-negative-symmetric-expone.md) for this sum, which is the poly-Bernoulli number $B_a^{(-b)}$ of negative index, and [Growth of the number of linearly separable dichotomies for two equal periods](growth-of-the-number-of-dichotomies-for-two-equal-periods.md) for the case $a=b$.

## Proof sketch

A pattern is a pair $(i,j)$ of a cell $i$ of the first module and a cell $j$ of the second one, and a perceptron is active on it when $u_i+v_j>\theta$, where $u$ and $v$ are the weights of the two modules. A set of pairs is given by its rows, the sets $R_i$ of all $j$ such that $(i,j)$ belongs to it.

The rows of a realizable set are nested: if $u_i\le u_{i'}$, then $R_i\subseteq R_{i'}$. Conversely, let the rows of a set be nested. Let $r_i$ be the number of rows with at least as many elements as $R_i$, and let $s_j$ be the number of rows that contain $j$. Then $(i,j)$ belongs to the set exactly when $s_j\ge r_i$, so the weights $u_i=-r_i$, $v_j=s_j$ and the threshold $-\tfrac12$ realize it. With the cells of each module put in order, such a set is a Young diagram.

It remains to count the sets with nested rows that have exactly $k$ distinct nonempty rows. Such a set is determined by two ordered lists. The first one groups the cells $i$ with a nonempty row into $k$ nonempty classes of equal rows, ordered by the size of the row; the cells with an empty row are left over. The second one groups the cells $j$ that lie in some row into $k$ nonempty classes, according to the smallest row that contains $j$; the other cells are left over. Every pair of such lists occurs. Adding one extra element to the cells left over turns the first list into a partition of $a+1$ elements into $k+1$ blocks with an order on the $k$ blocks without the extra element, which gives $k!\,S(a+1,k+1)$ choices. The second list has $k!\,S(b+1,k+1)$ choices in the same way.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix 2, Proposition 8, Equation (47), <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
