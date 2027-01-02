# Dual space of a Legendre function

Let $D \subseteq \mathbb R^d$ be a set and let $F : \mathbb R^d \to \mathbb R$ be a function. The dual space of $F$ on $D$ is the
image of $D$ under the [gradient](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md) of $F$,

$$
D^* = \nabla F(D) = \{\nabla F(x) : x \in D\} \subseteq \mathbb R^d .
$$

The components of $\nabla F(x)$ are the values of the Fréchet derivative of $F$ at $x$ on the coordinate vectors. When $F$ is
not differentiable at $x$, this derivative is taken to be $0$, and so is $\nabla F(x)$.

See [Legendre function](legendre-function.md) for the functions with which the notion is used, and
[Gradient of the conjugate of a Legendre function](inverse-gradient-and-bregman-duality.md) for the inverse of the gradient on
$D^*$.

## Remarks

The name is used when $D$ is a nonempty open convex set and $F$ is a Legendre function on the closure of $D$. Then $F$ is
differentiable at every point of $D$, and $D^*$ is not empty. The name does not refer to the space of all linear
functionals on $\mathbb R^d$. This is not part of the definition.

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; page numbers of arXiv:1204.5721v2, Section 5.2, p. 70, where $D^*$ is defined for $F$ Legendre on $\bar D$.
