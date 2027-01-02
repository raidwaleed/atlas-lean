# Differentiation assigned to the incoming edges

Let the labels be $0,1,\ldots,d$, with complex formal series $h_0,\ldots,h_d$ in $x_1,\ldots,x_d$. Take a directed graph $D$ on the labels, with edge set $E(D)\subseteq\{0,\ldots,d\}^2$ and no edge out of $0$. Assign the following series to it:

$$W(D;h)=\prod_{j=0}^d\left[\left(\prod_{i:\,(i,j)\in E(D)}\frac{\partial}{\partial x_i}\right)h_j(x)\right].$$

An edge $i\to j$ differentiates the factor **at its target** $j$, with respect to the variable indexed by its source $i$. No incoming edges means that the factor is $h_j$ itself. The brackets here group a differentiated factor; they do not extract a coefficient.

## Depends on

- [Labeled directed graph](../../../../GraphTheory/directed-graphs/labeled-directed-graphs/labeled-digraph.md)
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md)
- [Formal partial derivatives commute](../../partial-derivatives-of-multivariate-power-series/pderiv-pderiv.md)
- [Iterated partial derivatives along concatenated lists compose](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv-append.md)

## Proof depends on

None; this is a definition.

## Related results

- [Formal differentiation in one chosen variable](../../partial-derivatives-of-multivariate-power-series/formal-partial-derivative/first-partial-as-a-derivation.md), for first-order formal differentiation.

## Sources

- E. A. Bender and L. B. Richmond, [*A Multivariate Lagrange Inversion Formula for Asymptotic Calculations*](https://mathweb.ucsd.edu/~ebender/reprints/99.pdf), *Electronic Journal of Combinatorics* 5 (1998), R33, §1, p. 2, directed-graph differential before Theorem 2, restricted to the labels used in its tree sum.
