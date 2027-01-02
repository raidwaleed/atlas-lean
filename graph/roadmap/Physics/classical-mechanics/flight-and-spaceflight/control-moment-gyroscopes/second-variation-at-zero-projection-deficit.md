# Second variation of CMG momentum at zero projection deficit

Let $H$ be the momentum of $m\ge 4$ single-gimbal control moment gyroscopes with common rotor momentum magnitude $h_0>0$. At fixed angles $\delta$ in real coordinates modulo $2\pi$, let $C=DH(\delta)$ have rank $r$ and let the columns of $N\in\mathbb R^{m\times(m-r)}$ be any basis of $\ker C$.

Let $u\in\mathbb R^3$ be a unit vector with projection deficit $D(u)=0$ at $\delta$. Let $Q$ be the Hessian of $\alpha\mapsto u^\top H(\delta+N\alpha)$ at zero.

For any $\alpha\in\mathbb R^{m-r}$ put $v=N\alpha$. Every $C^2$ curve of gimbal angles $\gamma$ defined on an open interval about zero, with $\gamma(0)=\delta$ and $\gamma'(0)=v$ in local real coordinates, satisfies

$$
\left.\frac{d^2}{ds^2}\right|_{s=0}u^\top H(\gamma(s))=\alpha^\top Q\alpha.
$$

The value is independent of $\gamma''(0)$. Only the initial velocity is required to lie in $\ker C$.

## Depends on

- [Projected CMG momentum in null-space coordinates](projected-momentum-in-null-space-coordinates.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Projection deficit of a CMG cluster](cmg-projection-deficit.md)

## Proof depends on

- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Hessian of projected CMG momentum in null-space coordinates](projected-momentum-hessian.md)
- [Zero projection deficit and singular directions of a CMG cluster](zero-deficit-and-singular-directions.md)
- [Fréchet derivative of a composition](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Derivative of a product of functions with values in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)

## Expansion

Compute the second derivative along a general $C^2$ angle curve. Check that zero deficit cancels the entire acceleration term and that the remaining quadratic form uses the given basis of $\ker C$.

## Sources

The second variation is derived here using the single-gimbal momentum and angle conventions.
