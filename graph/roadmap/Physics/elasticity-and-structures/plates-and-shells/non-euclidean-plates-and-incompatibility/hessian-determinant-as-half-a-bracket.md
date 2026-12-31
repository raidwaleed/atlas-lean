# Hessian determinant of a $C^2$ function as half a Monge–Ampère bracket

Let $p\in\mathbb R^2$ and let $w:\mathbb R^2\to\mathbb R$ be twice continuously differentiable in a neighbourhood of $p$. Half the [Monge–Ampère bracket](monge-ampere-bracket-and-airy-stress-function.md) of $w$ with itself is, at the point $p$, the determinant of the Hessian matrix of $w$:

$$
\tfrac12[w,w]\,(p)=\det D^2w(p),\qquad D^2w(p)=\begin{pmatrix}w_{xx}(p)&w_{xy}(p)\\w_{yx}(p)&w_{yy}(p)\end{pmatrix},
$$

where $w_{yx}(p)=D^2w(p)(e_y,e_x)$ is the value on $e_x=(1,0)$ of the derivative of $q\mapsto Dw(q)$ at $p$ in the direction $e_y=(0,1)$, and the other entries are as in the bracket.

## Remarks

Both sides are equal to $w_{xx}(p)\,w_{yy}(p)-w_{xy}(p)^2$: for the left side this is the formula of the bracket with two equal arguments, and for the right side it uses $w_{yx}(p)=w_{xy}(p)$. This is not part of the formal statement.
