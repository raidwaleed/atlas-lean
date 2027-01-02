# Jeans's theorem for a differentiable phase-space density in a potential on an open set

Let $U \subseteq \mathbb R^3$ be open, let $\Phi : U \to \mathbb R$ be twice continuously differentiable, and let $f : U \times \mathbb R^3 \to \mathbb R$, $(x, v) \mapsto f(x, v)$, be differentiable at every point. A *trajectory* is a pair of differentiable functions $x : J \to U$ and $v : J \to \mathbb R^3$ on an interval $J \subseteq \mathbb R$ with more than one point such that, for every $t \in J$,

$$
\dot x(t) = v(t), \qquad \dot v(t) = -\nabla\Phi(x(t)),
$$

with one-sided derivatives at the end points that belong to $J$. Then the following are equivalent:

1. $v \cdot \nabla_x f(x, v) - \nabla\Phi(x) \cdot \nabla_v f(x, v) = 0$ for every $(x, v) \in U \times \mathbb R^3$;
2. for every trajectory $(x, v)$ on an interval $J$, the function $t \mapsto f(x(t), v(t))$ is constant on $J$.

## Remarks

The equation in item 1 has the form of the [collisionless Boltzmann equation](collisionless-boltzmann-equation.md) for a density that does not depend on time. This is not part of the statement.

The trajectories need not extend to all times. For $U = \mathbb R^3 \setminus \{0\}$ and $\Phi(x) = -GM/|x|$ with $GM > 0$, no trajectory with $v(0) = 0$ is defined on all of $[0, \infty)$. This is not part of the statement.

See [Jeans theorem for collisionless equilibria](jeans-theorem-collisionless-equilibria.md) for nonnegative $C^1$ functions on $\mathbb R^6$ and a potential on $\mathbb R^3$ with a complete flow, for functions of integrals of motion, and for weak steady solutions in action-angle variables.

## Expansion

Write $D(x, v)$ for the left side of the equation in item 1. As $f$ is differentiable at every point, the chain rule gives, along each trajectory,

$$
\frac{d}{dt} f(x(t), v(t)) = D(x(t), v(t)) \qquad (t \in J).
$$

If $D = 0$ everywhere, the function $t \mapsto f(x(t), v(t))$ has derivative $0$ on the interval $J$, so it is constant by the mean value theorem. Conversely, let $(x_0, v_0) \in U \times \mathbb R^3$. As $\nabla\Phi$ is continuously differentiable, the Picard–Lindelöf theorem gives a trajectory on an open interval around $0$ with $x(0) = x_0$ and $v(0) = v_0$. If $f$ is constant along it, then $D(x_0, v_0) = 0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Binney and Tremaine's book for the Jeans theorem, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)

## Sources

- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9 (not read; unverified).
