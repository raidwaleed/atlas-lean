# One-sided Lipschitz condition

Let $m \ge 0$ and $x_0 \in \mathbb{R}$, and let $f : \mathbb{R} \times \mathbb{R}^m \to \mathbb{R}^m$ be a map, of which only the values $f(x, u)$ with $x \ge x_0$ matter. The map $f$ is said to satisfy a *one-sided Lipschitz condition* on $[x_0, \infty)$ when there is a function $\nu : \mathbb{R} \to \mathbb{R}$ with

$$
\langle f(x, u) - f(x, v),\ u - v \rangle \le \nu(x)\, \|u - v\|^2 \qquad \text{for all } x \ge x_0 \text{ and } u, v \in \mathbb{R}^m ,
$$

where $\langle \cdot, \cdot \rangle$ is the Euclidean inner product and $\|\cdot\|$ the Euclidean norm.

See [Shifted-field form of a one-sided Lipschitz bound](shifted-field-form-of-a-one-sided-lipschitz-bound.md) for an equivalent form of the inequality, [Dissipativity from a nonpositive one-sided Lipschitz bound](dissipativity-from-a-nonpositive-one-sided-lipschitz-bound.md) for the case $\nu \le 0$, and [One-sided Lipschitz bound from a Lipschitz bound in the state](one-sided-lipschitz-bound-from-a-lipschitz-bound.md) for a sufficient condition.

## Remarks

No regularity of $f$ or of $\nu$ is assumed, and $\nu$ may take negative values. This is not part of the definition.

## Sources

- E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, Mathematical Institute, University of Oxford, version of 2 March 2022, Section 5, Definition 16, inequality (94), and the remark after it. <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
