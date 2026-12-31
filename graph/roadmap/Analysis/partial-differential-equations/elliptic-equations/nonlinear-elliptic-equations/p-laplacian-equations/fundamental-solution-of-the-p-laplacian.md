# Fundamental solution of the $p$-Laplacian

Let $n \ge 1$ and $1 < p < \infty$, and let $s_{n-1}$ be the area of the [unit sphere](../../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md) of $\mathbb R^n$, that is, $n$ times the volume of the unit ball (so $s_0 = 2$). For $x \in \mathbb R^n$, $x \ne 0$, put

$$
\Phi_p(x) = \begin{cases}
\dfrac{p-1}{n-p} \, s_{n-1}^{-1/(p-1)} \, |x|^{(p-n)/(p-1)} & \text{if } p \ne n, \\[6pt]
- s_{n-1}^{-1/(n-1)} \log |x| & \text{if } p = n .
\end{cases}
$$

Then $\Phi_p$ is smooth on $\mathbb R^n \setminus \{0\}$, and with its classical gradient $\nabla \Phi_p$ there the vector field $|\nabla \Phi_p|^{p-2} \nabla \Phi_p$ is locally integrable on $\mathbb R^n$ and

$$
\int_{\mathbb R^n} |\nabla \Phi_p|^{p-2} \nabla \Phi_p \cdot \nabla \varphi \, dx = \varphi(0)
$$

for every real [test function](../../weak-solutions-of-elliptic-equations/is-test-function-on.md) $\varphi \in C_c^\infty(\mathbb R^n)$. In other words, $-\operatorname{div}(|\nabla \Phi_p|^{p-2} \nabla \Phi_p) = \delta_0$ in the sense of distributions on $\mathbb R^n$.

## Remarks

For $p = 2$ the function $\Phi_2$ is the [free-space fundamental solution of the negative Laplacian](../../../../potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md).

## Expansion

Write $r = |x|$ and $s = s_{n-1}$. In both cases $\Phi_p(x) = F(r)$ with $F'(r) = -(s r^{n-1})^{-1/(p-1)}$, because $(p-n)/(p-1) - 1 = -(n-1)/(p-1)$. So $\nabla \Phi_p(x) = F'(r) \, x / r$ is not $0$, and

$$
|\nabla \Phi_p|^{p-2} \nabla \Phi_p = -|F'(r)|^{p-1} \, \frac{x}{r} = -\frac{1}{s r^{n-1}} \, \frac{x}{r} .
$$

This field has length $1/(s r^{n-1})$, so its length has the integral $R$ over the ball of radius $R$ about $0$, and the field is locally integrable. Let $\sigma$ be the surface measure of the unit sphere $S$, of total mass $s$. At $x = r \omega$ with $\omega \in S$, the scalar product of the field with $\nabla \varphi$ is $-(s r^{n-1})^{-1} \frac{d}{dr} \varphi(r \omega)$. Polar coordinates, with Fubini's theorem, give

$$
\int_{\mathbb R^n} |\nabla \Phi_p|^{p-2} \nabla \Phi_p \cdot \nabla \varphi \, dx = -\frac{1}{s} \int_S \int_0^\infty \frac{d}{dr} \varphi(r \omega) \, dr \, d\sigma(\omega) = \frac{1}{s} \int_S \varphi(0) \, d\sigma(\omega) = \varphi(0) .
$$

For $n = 1$ the sphere is $S = \{-1, 1\}$, each point with mass $1$. This is the proof, and it is not part of the statement.

- Source-check: look in Lindqvist's book for the fundamental solution, compare the statement and its constants with it and give the place.

## Depends on

- [Unit sphere](../../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Test function on an open set](../../weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [First coordinate derivative of a radial function](../../../../potential-theory/fundamental-solutions-of-the-laplacian/first-coordinate-derivative-of-a-radial-function.md)
- [Polar coordinates for additive Haar measure](../../../../harmonic-analysis/real-variable-methods/polar-coordinates-for-additive-haar-measure.md)

## Sources

- P. Lindqvist, *Notes on the Stationary $p$-Laplace Equation*, SpringerBriefs in Mathematics, Springer, 2019, [doi:10.1007/978-3-030-14501-9](https://doi.org/10.1007/978-3-030-14501-9) (not read; unverified).
