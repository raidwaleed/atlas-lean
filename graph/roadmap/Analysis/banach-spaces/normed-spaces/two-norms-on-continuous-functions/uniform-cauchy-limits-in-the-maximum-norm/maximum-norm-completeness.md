# Completeness of continuous functions in the maximum norm

For real $a\le b$, let $I=[a,b]$ and consider $C(I)$, the complex-valued continuous functions with norm $\|f\|_\infty=\max_{x\in I}|f(x)|$. This is a Banach space: a sequence that is Cauchy in this norm converges in the same norm to a member of $C(I)$.

## Proof sketch

By the [extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), the continuous modulus attains its supremum on the nonempty compact interval.

A sequence that is Cauchy in this norm is [uniformly Cauchy](uniform-cauchy-criterion.md), by the [pointwise bounds for the uniform distance](pointwise-distance-bound.md). At each point its values are [Cauchy](pointwise-cauchy.md) and converge, because [$\mathbb C$ is complete](complex-completeness.md). The [convergence to this pointwise limit is uniform](pointwise-to-uniform.md), so the limit is [continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md). On a compact interval, [uniform convergence is convergence in $C(I)$](uniform-and-function-space-convergence.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=29), 2nd ed., AMS Graduate Studies in Mathematics 157, §0.2, p. 14, (0.19), and pp. 16–17, (0.29)–(0.31) and Theorem 0.18.
