# Shifted-field form of a one-sided Lipschitz bound

Let $m \ge 0$ and $x_0 \in \mathbb{R}$, and let $f : \mathbb{R} \times \mathbb{R}^m \to \mathbb{R}^m$ and $\nu : \mathbb{R} \to \mathbb{R}$ be any maps. Then

$$
\bigl\langle \bigl(f(x, u) - \nu(x) u\bigr) - \bigl(f(x, v) - \nu(x) v\bigr),\ u - v \bigr\rangle \le 0 \qquad \text{for all } x \ge x_0 \text{ and } u, v \in \mathbb{R}^m
$$

if and only if

$$
\langle f(x, u) - f(x, v),\ u - v \rangle \le \nu(x)\, \|u - v\|^2 \qquad \text{for all } x \ge x_0 \text{ and } u, v \in \mathbb{R}^m ,
$$

with the Euclidean inner product and norm. In other words, the shifted field $(x, u) \mapsto f(x, u) - \nu(x) u$ is [dissipative](dissipative-system.md) on $[x_0, \infty)$ if and only if $\nu$ is a coefficient in the [one-sided Lipschitz condition](one-sided-lipschitz-condition.md) for $f$ on $[x_0, \infty)$.
