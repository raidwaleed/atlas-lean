# Stable equilibria of the two-patch model with mating preference

Let $b > 0$, $\beta > 1$, $0 \le d < b$, $c > 0$ and $p > 0$, let $F$ be the field of the [two-patch mating-preference model](two-patch-mating-preference-model.md), with the coordinates of a state in the order $(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$, and put $\zeta = (\beta b - d)/c$. Among the nonzero states with nonnegative coordinates at which $F$ vanishes, exactly four are Lyapunov stable for $z' = F(z)$:

$$
(\zeta,0,0,\zeta), \qquad (0,\zeta,\zeta,0), \qquad (\zeta,0,\zeta,0), \qquad (0,\zeta,0,\zeta).
$$

At these four equilibria there is no gene flow between the patches.

## Depends on

- [Two-patch mating-preference model](two-patch-mating-preference-model.md)
- [Lyapunov stability of a point](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-lyapunov-stable.md)

## Proof depends on

- [Nonzero nonnegative equilibria of the two-patch model with mating preference](nonnegative-equilibria-with-mating-preference.md)
- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)
- [Lyapunov's indirect method, instability](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Remarks

The source's claims beyond the statement above. The only stable equilibria are these four, also when the state $0$, at which $F$ vanishes too, is counted. The state $0$ is not stable. This is derived here: for $u > 0$ there is a solution from $(u,0,0,0)$ whose last three coordinates stay $0$; its first coordinate solves $x' = x(\beta b - d - cx)$, so it tends to $(\zeta,0,0,0)$.

## Sources

- Camille Coron, Manon Costa, Hélène Leman and Charline Smadi, *A stochastic model for speciation by mating preferences*, J. Math. Biol. 76(6) (2018), 1421–1463. <https://doi.org/10.1007/s00285-017-1175-9> Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1. Locators use the numbering of the preprint arXiv:1603.01027.
