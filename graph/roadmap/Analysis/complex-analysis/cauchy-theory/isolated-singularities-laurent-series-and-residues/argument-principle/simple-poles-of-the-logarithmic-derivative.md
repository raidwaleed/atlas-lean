# Simple poles of the logarithmic derivative

Let $K$ be a complete nontrivially normed field of characteristic zero, $a\in K$ and $f:K\to K$. Suppose the [meromorphic order](../isolated-singularities/meromorphic-order-at.md) of $f$ at $a$ is a nonzero integer. Then the logarithmic derivative has a simple pole at $a$:

$$
\operatorname{ord}_a\left(\frac{f'}{f}\right)=-1.
$$

Here the derivative is taken to be zero where it does not exist, and division by zero gives zero. The order concerns a punctured neighbourhood of $a$, not the value assigned at $a$.

## Related topics

- [Logarithmic derivative of a complex function](complex-logarithmic-derivative.md)
- [Residue of a holomorphically weighted logarithmic derivative](weights-and-signed-winding/residue-of-a-weighted-logarithmic-derivative.md): for $K=\mathbb C$ and weight $1$, the residue is the signed order of $f$, positive at a zero and negative at a pole.

## Sources

- Mathlib, [`meromorphicOrderAt_logDeriv_eq_neg_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L1046-L1062 "meromorphicOrderAt_logDeriv_eq_neg_one"), for the order of the pole.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=137), version 1.10 (5 November 2026), §5.4, proof of Theorem 5.4.1, p. 137, for the complex case and the residue with weight $1$.
