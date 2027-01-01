# Exponential convergence to isolation in the two-patch mating-preference model

Let $b > 0$, $\beta > 1$, $0 \le d < b$, $c > 0$ and $p > 0$, let $F$ be the field of the [two-patch mating-preference model](two-patch-mating-preference-model.md), with the coordinates of a state in the order $(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$, and put $\zeta = (\beta b - d)/c$. Suppose that $p < p_0$, and let $\mathcal{K}_p$ be the set of states defined in [Convergence to isolation in the two-patch mating-preference model](convergence-to-isolation-in-the-two-patch-model.md), with the same number $p_0$.

There is a constant $k_2 > 0$ such that for every $z : \mathbb{R} \to \mathbb{R}^4$ with $z'(t) = F(z(t))$ for every $t \ge 0$ and $z(0) \in \mathcal{K}_p$ there is a constant $k_1 > 0$, which may depend on $z$, such that

$$
\|z(t) - (\zeta, 0, 0, \zeta)\| \le k_1 e^{-k_2 t} \qquad \text{for every } t \ge 0,
$$

where $\|\cdot\|$ is the Euclidean norm on $\mathbb{R}^4$.

## Depends on

- [Two-patch mating-preference model](two-patch-mating-preference-model.md)
- [Convergence to isolation in the two-patch mating-preference model](convergence-to-isolation-in-the-two-patch-model.md)

## Proof depends on

- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)

## Sources

- Camille Coron, Manon Costa, Hélène Leman and Charline Smadi, *A stochastic model for speciation by mating preferences*, J. Math. Biol. 76(6) (2018), 1421–1463. <https://doi.org/10.1007/s00285-017-1175-9> Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1. Locators use the numbering of the preprint arXiv:1603.01027.
