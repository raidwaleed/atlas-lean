# Strict-sign Bendixson criterion for planar systems

Let $R$ be a [simply connected](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md) open region in the real plane and let $f,g:R\to\mathbb R$ have continuous first partial derivatives, that is, be [continuously differentiable on $R$](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md). Consider the autonomous system

$$
x'=f(x,y),\qquad y'=g(x,y).
$$

If the [divergence](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md) $\partial f/\partial x+\partial g/\partial y$ is strictly positive at every point of $R$, or strictly negative at every point of $R$, then no [nonconstant periodic solution](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md) has its trajectory in $R$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §8.4, system (8.2), p. 374; the everywhere-expanding or everywhere-contracting case stated in the paragraph immediately following Theorem 8.4.2, p. 376, with the multiplier fixed at one as in the theorem's second footnote. The theorem asks only that $R$ be a simply connected region; the page takes $R$ open.
