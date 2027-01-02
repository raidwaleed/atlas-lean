# Local behaviours are the mixtures of deterministic behaviours

Let $X$ and $Y$ be the finite nonempty sets of settings of two parties, and $A$ and $B$ the finite nonempty sets of their outcomes. For maps $f\colon X \to A$ and $g\colon Y \to B$, let $D_{f,g}$ be the *deterministic behaviour* in which the settings $x$ and $y$ always give the outcomes $f(x)$ and $g(y)$. So $D_{f,g}(a, b \mid x, y)$ is $1$ if $a = f(x)$ and $b = g(y)$, and $0$ otherwise.

A behaviour $P$ is [local](local-behaviours-of-a-two-party-experiment.md) if and only if there are real numbers $q_{f,g} \ge 0$, one for each pair of maps $f\colon X \to A$ and $g\colon Y \to B$, such that $\sum_{f,g} q_{f,g} = 1$ and

$$P(a, b \mid x, y) = \sum_{f,g} q_{f,g}\, D_{f,g}(a, b \mid x, y)$$

for all $a \in A$, $b \in B$, $x \in X$ and $y \in Y$. In other words, the set of local behaviours is the convex hull of the finitely many deterministic behaviours.

## Depends on

- [Local behaviours of a two-party experiment](local-behaviours-of-a-two-party-experiment.md): behaviours and local behaviours

## Proof depends on

None.

## Related topics

- [Two-player nonlocal games: classical and entangled values](../two-player-nonlocal-games-classical-and-entangled-values.md): the classical value, taken over deterministic strategies
- [Finite-dimensional quantum behaviours of a two-party experiment](finite-dimensional-quantum-behaviours-of-a-two-party-experiment.md): the behaviours of quantum experiments

## Sources

- N. Brunner, D. Cavalcanti, S. Pironio, V. Scarani and S. Wehner, "Bell nonlocality", Reviews of Modern Physics 86 (2014), 419–478, https://doi.org/10.1103/RevModPhys.86.419, Section II.B.1, equations (17) and (18), p. 426 (with the same numbers of settings and outcomes for both parties; the review credits the equivalence of stochastic and deterministic local models to Fine, 1982).
