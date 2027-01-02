# The class of smooth strongly convex functions

Let $H$ be a real Hilbert space, let $\mu$ be a real number and let $L$ be a real number or $+\infty$. When $0 \le \mu < L$, the class $\mathcal{F}_{\mu, L}(H)$ of smooth strongly convex functions consists of the functions $f \colon H \to \mathbb{R} \cup \{+\infty\}$ such that:

- $f$ is proper, that is, $f(x) < +\infty$ for some $x \in H$ (its effective domain $\operatorname{dom} f := \{x \in H : f(x) < +\infty\}$ is nonempty), and lower semicontinuous, that is, the set $\{(x, t) \in H \times \mathbb{R} : f(x) \le t\}$ is closed;
- $f - \frac{\mu}{2}\|\cdot\|^2$ is convex on $H$, that is, the set $\{(x, t) \in H \times \mathbb{R} : f(x) \le t + \frac{\mu}{2}\|x\|^2\}$ is convex;
- if $L < \infty$, then $\operatorname{dom} f = H$, that is, $f(x) < +\infty$ for every $x \in H$, $f$ is Fréchet differentiable on $H$, and its gradient $\nabla f \colon H \to H$ is $L$-Lipschitz continuous, meaning $\|\nabla f(x) - \nabla f(y)\| \le L\|x - y\|$ for all $x, y \in H$.

If $L = \infty$, no differentiability or smoothness condition is imposed. When $0 \le \mu < L$ fails, the class of smooth strongly convex functions with these parameters is empty by convention.

See [Quadratic shift between classes of smooth strongly convex functions](quadratic-shift-between-smooth-strongly-convex-classes.md) for the change of the parameters under the subtraction of a quadratic, and [Quadratic shift criterion for a Lipschitz gradient](quadratic-shift-criterion-for-a-lipschitz-gradient.md) for functions with a Lipschitz gradient that need not be convex.

## Remarks

For $\mu = 0$ the second condition is ordinary convexity of $f$, and for $\mu > 0$ it is $\mu$-strong convexity. This is not part of the definition.

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 2 and Definition 1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Exact worst-case performance of first-order methods for composite convex optimization," *SIAM Journal on Optimization* 27(3):1283–1313, 2017, Section 3.3, [doi:10.1137/16M108104X](https://doi.org/10.1137/16M108104X).

## Related topics

- [First-order condition for strong convexity](../../gradient-descent/add-inner-add-le-of-strong-convex-on.md)
- [Descent lemma](../../gradient-descent/gradient-descent-descent-lemma.md)
