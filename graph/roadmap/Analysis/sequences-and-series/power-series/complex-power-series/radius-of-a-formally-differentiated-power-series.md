# Radius of convergence of a formally differentiated power series

Let $(c_n)_{n \ge 0}$ be a sequence of real numbers or a sequence of complex numbers. The radius of convergence of the power series $\sum_{n \ge 0} c_n z^n$ is the supremum in $[0, \infty]$ of the real numbers $r \ge 0$ for which the sequence $(|c_n| r^n)_{n \ge 0}$ is bounded.

**Theorem.** The formally differentiated series

$$
\sum_{n \ge 0} (n + 1)\, c_{n+1} z^n
$$

has the same radius of convergence as $\sum_{n \ge 0} c_n z^n$, also when this radius is $0$ or $\infty$.

See [Radius of convergence of a complex power series](radius-of-convergence.md) for the radius in terms of convergence and divergence, and [Termwise differentiation of a complex power series on a disc](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/termwise-differentiation-on-a-disc.md) for the derivative of the sum.

## Sources

- Dan Romik, *Complex Analysis Lecture Notes*, May 14, 2020, proof of Theorem 4 (p. 12) for equality of the two radii, in the translated variable $z-z_0$ (not read; unverified).
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Theorem 8.1.2 (§8.1, p. 121) (not read; unverified).

## Related topics

- [Unchanged radius after any number of real differentiations](../../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/radius-iterated-real-deriv-series.md)
