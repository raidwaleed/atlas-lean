# Solutions of the two-patch model without mating preference from mirrored initial states

Let $b > 0$, $\beta = 1$, $0 \le d < b$, $c > 0$ and $p > 0$, let $F$ be the field of the [two-patch mating-preference model](two-patch-mating-preference-model.md), with the coordinates of a state in the order $(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$, and put $\zeta = (b - d)/c$. Let $w > 0$ and $0 \le x \le w$, and let $z : \mathbb{R} \to \mathbb{R}^4$ satisfy $z'(t) = F(z(t))$ for every $t \ge 0$ and

$$
z(0) = (w - x,\ x,\ x,\ w - x).
$$

Then, as $t \to \infty$,

$$
z(t) \to \left(\zeta - \frac{\zeta x}{w},\ \frac{\zeta x}{w},\ \frac{\zeta x}{w},\ \zeta - \frac{\zeta x}{w}\right).
$$

See [Forward solution of an autonomous ODE](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md) for this notion of solution, and [Lines of equilibria of the two-patch model without mating preference](lines-of-equilibria-without-mating-preference.md) for the limit points.

## Remarks

The source's claims beyond the statement above. For $0 < x < w$ all four coordinates of the limit are positive, so isolation does not occur. The limit depends on the initial state.

## Sources

- Camille Coron, Manon Costa, Hélène Leman and Charline Smadi, *A stochastic model for speciation by mating preferences*, J. Math. Biol. 76(6) (2018), 1421–1463. <https://doi.org/10.1007/s00285-017-1175-9> Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1. Locators use the numbering of the preprint arXiv:1603.01027.
