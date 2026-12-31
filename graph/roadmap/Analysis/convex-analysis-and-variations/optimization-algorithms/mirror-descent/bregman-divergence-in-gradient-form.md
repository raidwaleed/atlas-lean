# Bregman divergence in gradient form

Let $F : \mathbb R^d \to \mathbb R$ be a function. For $x, y \in \mathbb R^d$ let $D_F(x, y)$ be the
[Bregman divergence](bregman.md) of $F$ at $x$ from the base point $y$, taken with the derivative of $F$ as the selection:
$D_F(x, y) = F(x) - F(y) - DF(y)(x - y)$. Then, for all $x, y \in \mathbb R^d$,

$$
D_F(x, y) = F(x) - F(y) - \sum_{i=1}^{d} (x_i - y_i)\, \partial_i F(y) .
$$

Here $DF(y)$ is the Fréchet derivative of $F$ at $y$, and $\partial_i F(y)$ is its value on the $i$-th coordinate vector. When
$F$ is not differentiable at $y$, $DF(y)$ is taken to be $0$, and so are all the $\partial_i F(y)$; both sides are then
$F(x) - F(y)$.

See [Legendre function](legendre-function.md) for the functions $F$ with which online mirror descent uses this divergence.

## Remarks

If $F$ is differentiable at $y$, the numbers $\partial_i F(y)$ are the partial derivatives of $F$ at $y$, and the formula reads
$D_F(x, y) = F(x) - F(y) - (x - y)^{\top} \nabla F(y)$. For a Legendre function $F$ on $\bar D$ this holds at every $y \in D$.
This is not part of the formal statement.

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; page numbers of arXiv:1204.5721v2, Section 5.2, p. 70, where $D_F(x, y)$ is defined for $F$ Legendre on $\bar D$, $x \in \bar D$ and $y \in D$.
