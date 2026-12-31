# Airy stress tensor of a $C^2$ potential as the adjugate of the Hessian matrix

Let $p\in\mathbb R^2$ and let $\Phi:\mathbb R^2\to\mathbb R$ be twice continuously differentiable in a neighbourhood of $p$. The [Airy stress tensor](airy-stress-tensor-of-a-potential.md) of $\Phi$ at $p$ is the adjugate of the Hessian matrix of $\Phi$:

$$
\boldsymbol\sigma(\Phi)(p)=\operatorname{adj}D^2\Phi(p),\qquad D^2\Phi(p)=\begin{pmatrix}\Phi_{xx}(p)&\Phi_{xy}(p)\\\Phi_{yx}(p)&\Phi_{yy}(p)\end{pmatrix}.
$$

Here $\Phi_{yx}(p)=D^2\Phi(p)(e_y,e_x)$ is the value on $e_x=(1,0)$ of the derivative of $q\mapsto D\Phi(q)$ at $p$ in the direction $e_y=(0,1)$, the other entries are as in the definition of the stress tensor, and the adjugate of a $2\times2$ matrix is

$$
\operatorname{adj}\begin{pmatrix}a&b\\c&d\end{pmatrix}=\begin{pmatrix}d&-b\\-c&a\end{pmatrix}.
$$

## Remarks

The cofactor matrix is the transpose of the adjugate. The Hessian matrix is symmetric here, so its adjugate is symmetric too, and $\boldsymbol\sigma(\Phi)(p)=\operatorname{cof}D^2\Phi(p)$ as well. This is not part of the formal statement.
