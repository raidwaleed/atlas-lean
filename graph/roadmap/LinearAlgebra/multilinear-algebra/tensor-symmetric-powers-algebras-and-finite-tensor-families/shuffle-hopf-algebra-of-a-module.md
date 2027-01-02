# The shuffle product and deconcatenation make the direct sum of the tensor powers of a module a commutative Hopf algebra

Let $R$ be a commutative ring with identity, let $V$ be an $R$-module, and let

$$T(V) = \bigoplus_{n \ge 0} V^{\otimes n}, \qquad V^{\otimes 0} = R,$$

with tensor products over $R$. Write $[v_1 | \cdots | v_n]$ for $v_1 \otimes \cdots \otimes v_n$, which is $1 \in V^{\otimes 0}$ for $n = 0$. Define $R$-linear maps as follows.

- The shuffle product $T(V) \otimes_R T(V) \to T(V)$ takes $[v_1 | \cdots | v_p] \otimes [v_{p+1} | \cdots | v_{p+q}]$ to $\sum_\sigma [v_{\sigma(1)} | \cdots | v_{\sigma(p+q)}]$, where $\sigma$ runs over the permutations of $\{1, \dots, p+q\}$ such that $1, \dots, p$ occur in increasing order in the list $\sigma(1), \dots, \sigma(p+q)$, and so do $p+1, \dots, p+q$.
- The deconcatenation $\Delta \colon T(V) \to T(V) \otimes_R T(V)$ takes $[v_1 | \cdots | v_n]$ to $\sum_{i=0}^{n} [v_1 | \cdots | v_i] \otimes [v_{i+1} | \cdots | v_n]$.
- The counit $\varepsilon \colon T(V) \to R$ is the projection onto $V^{\otimes 0}$.
- The antipode $S \colon T(V) \to T(V)$ takes $[v_1 | \cdots | v_n]$ to $(-1)^n [v_n | \cdots | v_1]$.

Then $T(V)$ is a commutative Hopf algebra over $R$: the shuffle product is associative and commutative with unit $1$; the map $\Delta$ is coassociative with counit $\varepsilon$; the maps $\Delta$ and $\varepsilon$ are homomorphisms of $R$-algebras; and, if $\Delta(x) = \sum_j y_j \otimes z_j$, the sums $\sum_j S(y_j) z_j$ and $\sum_j y_j S(z_j)$ of shuffle products are both equal to $\varepsilon(x) 1$.

## Remarks

The product here differs in general from the product of the tensor algebra, which concatenates tensors: see [The tensor algebra as a direct sum of tensor powers](tensor-algebras/symmetric-algebras-of-modules/tensor-power-sum.md). The coproduct is that of the [Tensor coalgebra of a graded module](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/tensor-coalgebra.md), for $V$ in degree $0$.

## Expansion

Associativity and commutativity hold because both ways to multiply three tensors sum over all the ways to interleave their factors. A cut of an interleaving of two words is an interleaving of two initial parts followed by an interleaving of the two final parts, so $\Delta$ is multiplicative. For the antipode, let $n \ge 1$ and consider the first factors of the terms in the shuffle product of $[v_i | \cdots | v_1]$ and $[v_{i+1} | \cdots | v_n]$, for $0 \le i \le n$. Each is $v_i$ (for $i \ge 1$) or $v_{i+1}$ (for $i < n$), and the terms in which $v_{i+1}$ comes first occur again for $i + 1$, with the opposite sign in the sum. The other identity follows in the same way from the last factors. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Sweedler's book for the Hopf algebra structure given by the shuffle product and deconcatenation, compare the statement with it and give the place.

## Depends on

- [The tensor algebra as a direct sum of tensor powers](tensor-algebras/symmetric-algebras-of-modules/tensor-power-sum.md), for the tensor powers of a module and their direct sum

## Proof depends on

None.

## Sources

- M. E. Sweedler, *Hopf Algebras*, W. A. Benjamin, 1969 (not read; unverified).
- R. Ree, "Lie elements and an algebra associated with shuffles", *Annals of Mathematics* (2) 68 (1958), 210–220 (not read; unverified).
