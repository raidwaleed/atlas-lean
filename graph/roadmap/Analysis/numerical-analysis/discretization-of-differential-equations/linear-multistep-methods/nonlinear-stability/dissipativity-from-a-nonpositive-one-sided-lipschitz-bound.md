# Dissipativity from a nonpositive one-sided Lipschitz bound

Let $m \ge 0$ and $x_0 \in \mathbb{R}$, and let $f : \mathbb{R} \times \mathbb{R}^m \to \mathbb{R}^m$ and $\nu : \mathbb{R} \to \mathbb{R}$ satisfy $\nu(x) \le 0$ for all $x \ge x_0$ and

$$
\langle f(x, u) - f(x, v),\ u - v \rangle \le \nu(x)\, \|u - v\|^2 \qquad \text{for all } x \ge x_0 \text{ and } u, v \in \mathbb{R}^m ,
$$

with the Euclidean inner product and norm. Then the system $y' = f(x, y)$ is [dissipative](dissipative-system.md) on $[x_0, \infty)$:

$$
\langle f(x, u) - f(x, v),\ u - v \rangle \le 0 \qquad \text{for all } x \ge x_0 \text{ and } u, v \in \mathbb{R}^m .
$$

See [One-sided Lipschitz condition](one-sided-lipschitz-condition.md) for the hypothesis with a coefficient $\nu$ of any sign.

## Sources

- E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, Mathematical Institute, University of Oxford, version of 2 March 2022, Section 5, the remark after Definition 16. <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
