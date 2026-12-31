# Monge–Ampère bracket

Use Cartesian coordinates $(x,y)$ on $\mathbb R^2$. For a function $u:\mathbb R^2\to\mathbb R$, write $Du(q)$ for its derivative at a point $q$, a linear form on $\mathbb R^2$, taken to be zero where $u$ is not differentiable, and $D^2u(p)$ for the derivative at $p$ of the map $q\mapsto Du(q)$, taken to be zero where this map is not differentiable. For vectors $a,b\in\mathbb R^2$ let $D^2u(p)(a,b)$ be the value on $b$ of the derivative of $q\mapsto Du(q)$ at $p$ in the direction $a$. With $e_x=(1,0)$ and $e_y=(0,1)$ put

$$
u_{xx}(p)=D^2u(p)(e_x,e_x),\qquad u_{yy}(p)=D^2u(p)(e_y,e_y),\qquad u_{xy}(p)=D^2u(p)(e_x,e_y).
$$

The Monge–Ampère bracket of two functions $u,v:\mathbb R^2\to\mathbb R$ is the function $[u,v]:\mathbb R^2\to\mathbb R$ given at every point by

$$
[u,v]=u_{xx}v_{yy}+u_{yy}v_{xx}-2u_{xy}v_{xy}.
$$

See [Symmetry of the Monge–Ampère bracket](symmetry-of-the-monge-ampere-bracket.md), [Linearity of the Monge–Ampère bracket in its first argument for $C^2$ functions](linearity-of-the-bracket-in-its-first-argument.md), [Linearity of the Monge–Ampère bracket in its second argument for $C^2$ functions](linearity-of-the-bracket-in-its-second-argument.md) and [Hessian determinant of a $C^2$ function as half a Monge–Ampère bracket](hessian-determinant-as-half-a-bracket.md) for its properties, and [Airy stress tensor of a potential](airy-stress-tensor-of-a-potential.md) for the stresses that a potential defines.

## Remarks

When $u$ is twice continuously differentiable near $p$, the numbers $u_{xx}(p)$, $u_{yy}(p)$ and $u_{xy}(p)$ are the usual second partial derivatives. The value $[u,v]\,(p)$ depends only on the values of $u$ and $v$ near $p$. So for an open set $\omega\subseteq\mathbb R^2$ and $u,v\in C^2(\omega;\mathbb R)$, the formula defines $[u,v]:\omega\to\mathbb R$, whatever values $u$ and $v$ are given outside $\omega$. This is not part of the definition.

## Sources

- L. D. Landau and E. M. Lifshitz, *Theory of Elasticity*, 3rd ed., Course of Theoretical Physics Vol. 7 (Butterworth-Heinemann, 1986), Section 7 and Section 14, [doi:10.1016/C2009-0-25521-8](https://doi.org/10.1016/C2009-0-25521-8).
- P. G. Ciarlet, *Mathematical Elasticity, Volume II: Theory of Plates* (North-Holland, 1997), Section 5.2, [ISBN 978-0-444-82570-4](https://www.sciencedirect.com/bookseries/studies-in-mathematics-and-its-applications/vol/27/suppl/C).
