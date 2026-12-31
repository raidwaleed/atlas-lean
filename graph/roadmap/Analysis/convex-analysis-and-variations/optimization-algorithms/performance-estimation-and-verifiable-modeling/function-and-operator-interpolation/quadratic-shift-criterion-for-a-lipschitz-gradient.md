# Quadratic shift criterion for a Lipschitz gradient

Let $H$ be a real Hilbert space, let $0 < L < \infty$ and let $f \colon H \to \mathbb{R}$ be a function. The following two conditions are equivalent:

1. $f$ is Fréchet differentiable on $H$ and its gradient is $L$-Lipschitz continuous, that is, $\|\nabla f(x) - \nabla f(y)\| \le L\|x - y\|$ for all $x, y \in H$;
2. the function $x \mapsto f(x) + \frac{L}{2}\|x\|^2$ belongs to the class $\mathcal{F}_{0, 2L}(H)$ of [smooth convex functions](smooth-strongly-convex-function-class.md).

See [Quadratic shift between classes of smooth strongly convex functions](quadratic-shift-between-smooth-strongly-convex-classes.md) for the shift from $\mathcal{F}_{\mu, L}(H)$ to $\mathcal{F}_{0, L - \mu}(H)$ with $0 < \mu < L$, and [Smooth nonconvex interpolation conditions](smooth-nonconvex-interpolation-conditions.md) for a use of the equivalence.

## Remarks

The functions of condition 1 form the class written $\mathcal{F}_{-L, L}(H)$ and called the smooth nonconvex class; its functions need not be convex. This is not part of the formal statement.

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," *SIAM Journal on Optimization* 27(3):1283–1313, 2017, [doi:10.1137/16M108104X](https://doi.org/10.1137/16M108104X); arXiv:1512.07516v4, Section 3.4, Definition 3.8 and Lemma 3.9, p. 17.
