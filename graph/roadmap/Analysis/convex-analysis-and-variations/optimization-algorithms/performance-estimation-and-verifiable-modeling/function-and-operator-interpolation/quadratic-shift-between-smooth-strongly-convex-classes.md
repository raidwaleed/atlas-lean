# Quadratic shift between classes of smooth strongly convex functions

Let $H$ be a real Hilbert space and let $0 < \mu < L < \infty$. For $f \colon H \to \mathbb{R} \cup \{+\infty\}$ let

$$
\phi(x) = f(x) - \frac{\mu}{2}\|x\|^2 \qquad (x \in H),
$$

with value $+\infty$ where $f(x) = +\infty$. The map $f \mapsto \phi$ is a bijection from the class $\mathcal{F}_{\mu, L}(H)$ of [smooth strongly convex functions](smooth-strongly-convex-function-class.md) onto the class $\mathcal{F}_{0, L - \mu}(H)$. For every $f \in \mathcal{F}_{\mu, L}(H)$ and every $x \in H$,

$$
\nabla \phi(x) = \nabla f(x) - \mu x .
$$

See [Quadratic shift criterion for a Lipschitz gradient](quadratic-shift-criterion-for-a-lipschitz-gradient.md) for the shift of a function that need not be convex.

## Sources

- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Theorem 3 and Lemma 1, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
