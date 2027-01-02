# Airy stress tensor of a potential

Use Cartesian coordinates $(x,y)$ on $\mathbb R^2$. For a function $\Phi:\mathbb R^2\to\mathbb R$, called the potential, write $D\Phi(q)$ for its derivative at a point $q$, a linear form on $\mathbb R^2$, taken to be zero where $\Phi$ is not differentiable, and $D^2\Phi(p)$ for the derivative at $p$ of the map $q\mapsto D\Phi(q)$, taken to be zero where this map is not differentiable. For vectors $a,b\in\mathbb R^2$ let $D^2\Phi(p)(a,b)$ be the value on $b$ of the derivative of $q\mapsto D\Phi(q)$ at $p$ in the direction $a$. With $e_x=(1,0)$ and $e_y=(0,1)$ put

$$
\Phi_{xx}(p)=D^2\Phi(p)(e_x,e_x),\qquad \Phi_{yy}(p)=D^2\Phi(p)(e_y,e_y),\qquad \Phi_{xy}(p)=D^2\Phi(p)(e_x,e_y).
$$

The Airy stress tensor of $\Phi$ at the point $p$ is the $2\times2$ matrix

$$
\boldsymbol\sigma(\Phi)(p)=\begin{pmatrix}\sigma_{xx}&\sigma_{xy}\\\sigma_{yx}&\sigma_{yy}\end{pmatrix}
=\begin{pmatrix}\Phi_{yy}(p)&-\Phi_{xy}(p)\\-\Phi_{xy}(p)&\Phi_{xx}(p)\end{pmatrix}.
$$

See [Airy stress tensor of a $C^2$ potential as the adjugate of the Hessian matrix](airy-stress-tensor-as-adjugate-of-the-hessian.md) and [Vanishing divergence of the Airy stress tensor of a $C^3$ potential](vanishing-divergence-of-the-airy-stress-tensor.md) for its properties, and [Monge–Ampère bracket](monge-ampere-bracket-and-airy-stress-function.md) for an expression in the second derivatives of two functions.

## Remarks

The matrix $\boldsymbol\sigma(\Phi)(p)$ is symmetric. When $\Phi$ is twice continuously differentiable near $p$, the numbers $\Phi_{xx}(p)$, $\Phi_{yy}(p)$ and $\Phi_{xy}(p)$ are the usual second partial derivatives. The matrix depends only on the values of $\Phi$ near $p$, so the formula also defines $\boldsymbol\sigma(\Phi)$ on an open set $\omega\subseteq\mathbb R^2$ for $\Phi\in C^2(\omega;\mathbb R)$. This is not part of the definition.

## Sources

- L. D. Landau and E. M. Lifshitz, *Theory of Elasticity*, 3rd ed., Course of Theoretical Physics Vol. 7 (Butterworth-Heinemann, 1986), Section 7 and Section 14, [doi:10.1016/C2009-0-25521-8](https://doi.org/10.1016/C2009-0-25521-8).
