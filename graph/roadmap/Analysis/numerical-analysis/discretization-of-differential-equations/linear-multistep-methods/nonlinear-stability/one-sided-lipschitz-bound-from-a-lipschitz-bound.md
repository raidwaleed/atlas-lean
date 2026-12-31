# One-sided Lipschitz bound from a Lipschitz bound in the state

Let $m \ge 0$ and $x_0 \in \mathbb{R}$, and let $f : \mathbb{R} \times \mathbb{R}^m \to \mathbb{R}^m$ and $L : \mathbb{R} \to [0, \infty)$ satisfy

$$
\|f(x, u) - f(x, v)\| \le L(x)\, \|u - v\| \qquad \text{for all } x \ge x_0 \text{ and } u, v \in \mathbb{R}^m ,
$$

with the Euclidean norm. Then, with the Euclidean inner product,

$$
\langle f(x, u) - f(x, v),\ u - v \rangle \le L(x)\, \|u - v\|^2 \qquad \text{for all } x \ge x_0 \text{ and } u, v \in \mathbb{R}^m .
$$

See [One-sided Lipschitz condition](one-sided-lipschitz-condition.md) for the condition with a general coefficient in place of $L$.

## Remarks

The one-sided inequality can also hold with a coefficient far smaller than $L$, and negative. For a constant $L > 0$ the field $f(x, u) = -L u$ satisfies the Lipschitz bound with constant $L$, and for $m \ge 1$ with no smaller constant, while $\langle f(x, u) - f(x, v), u - v \rangle = -L \|u - v\|^2$. This is not part of the formal statement.

## Sources

- E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, Mathematical Institute, University of Oxford, version of 2 March 2022, Section 5, Definition 16, inequality (94), for the one-sided condition. <https://people.maths.ox.ac.uk/suli/nsodes.pdf>
