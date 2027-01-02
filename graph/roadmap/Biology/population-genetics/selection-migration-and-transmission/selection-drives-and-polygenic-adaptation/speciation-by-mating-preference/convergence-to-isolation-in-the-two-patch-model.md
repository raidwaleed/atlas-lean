# Convergence to isolation in the two-patch mating-preference model

Let $b > 0$, $\beta > 1$, $0 \le d < b$, $c > 0$ and $p > 0$, let $F$ be the field of the [two-patch mating-preference model](two-patch-mating-preference-model.md), with the coordinates of a state in the order $(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$, and put $\zeta = (\beta b - d)/c$. Suppose that

$$
p < p_0 = \frac{\sqrt{b(\beta - 1)\,[\,b(3\beta + 1) - 4d\,]} - b(\beta - 1)}{2}.
$$

Let $\mathcal{D}$ be the set of states with nonnegative coordinates, $z_{A,1} > z_{a,1}$ and $z_{a,2} > z_{A,2}$ (type $A$ is in the majority in patch 1, type $a$ in patch 2), and let $\mathcal{K}_p$ be the set of states of $\mathcal{D}$ whose two patch totals $z_{A,1} + z_{a,1}$ and $z_{A,2} + z_{a,2}$ both lie in the interval

$$
\left[ \frac{b(\beta + 1) - 2d - p}{2c},\ \frac{2b\beta - 2d + p}{2c} \right].
$$

Let $z : \mathbb{R} \to \mathbb{R}^4$ satisfy $z'(t) = F(z(t))$ for every $t \ge 0$.

1. If $z(0) \in \mathcal{D}$, then $z(t) \to (\zeta, 0, 0, \zeta)$ as $t \to \infty$.
2. If $z(0) \in \mathcal{K}_p$, then $z(t) \in \mathcal{K}_p$ for every $t \ge 0$.

See [Forward solution of an autonomous ODE](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md) for this notion of solution, [Equilibria of the two-patch mating-preference model](equilibria-and-isolation-in-the-two-patch-mating-preference-model.md) for the limit, in which type $A$ is alone in patch 1 and type $a$ alone in patch 2, and [Exponential convergence to isolation in the two-patch mating-preference model](exponential-convergence-to-isolation-in-the-two-patch-model.md) for the rate.

## Remarks

The source's claims beyond the statement above. The source states as a conjecture that the convergence in item 1 holds for every migration rate $p > 0$.

Every solution starting in $\mathcal{D}$ converges to the isolated state $(\zeta,0,0,\zeta)$, and for every state of $\mathcal{D}$ there is a solution that starts there and is defined for all $t \ge 0$. The existence is derived here: in each patch the difference of the two densities keeps its sign, and the total stays bounded and decreases at most exponentially, so in finite time a solution does not leave the region where both totals are positive, on which $F$ is smooth.

## Proof sketch

A solution that starts in $\mathcal{D}$ enters $\mathcal{K}_p$ in finite time and then stays there. On $\mathcal{K}_p$ consider the function

$$
V = \ln\frac{z_{A,1} + z_{a,1}}{z_{A,1} - z_{a,1}} + \ln\frac{z_{a,2} + z_{A,2}}{z_{a,2} - z_{A,2}} \ge 0.
$$

Write $[L, U]$ for the interval in the definition of $\mathcal{K}_p$. The hypothesis $p < p_0$ gives $L > 0$ and

$$
C_1 = \frac{b(\beta - 1) + p}{U} - \frac{p}{L} > 0,
$$

and along a solution in $\mathcal{K}_p$ one has $\dot V \le -C_1 (z_{a,1} + z_{A,2})$. Hence $z_{a,1} + z_{A,2}$ has a finite integral over time. Its derivative is bounded, so $z_{a,1}$ and $z_{A,2}$ tend to $0$, and then the total of each patch tends to $\zeta$.

The proof uses [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md).

## Sources

- Camille Coron, Manon Costa, Hélène Leman and Charline Smadi, *A stochastic model for speciation by mating preferences*, J. Math. Biol. 76(6) (2018), 1421–1463. <https://doi.org/10.1007/s00285-017-1175-9> Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1. Locators use the numbering of the preprint arXiv:1603.01027.
