# Infected classes of the SEAIR mobility model below the reproduction threshold

Consider the [SEAIR model on a weighted mobility graph](seair-model-on-a-weighted-mobility-graph.md) with at least one and finitely many cities, weights $\omega(x,y) \ge 0$ with $\omega(x,x) = 0$, and parameters $\beta, \xi, k, \varepsilon \ge 0$, $0 \le \theta \le 1$ and $\sigma, \gamma_A, \gamma_I > 0$. Let $R_0$ be its [next-generation reproduction number](next-generation-reproduction-number-of-an-seair-model-on-a-weighted-mobility-graph.md), and let $S, E, A, I, R$ be a solution for $t \ge 0$ with $S, E, A, I, R \ge 0$ in every city at every time $t \ge 0$.

If $R_0 < 1$, then for every city $x$

$$\lim_{t \to \infty} E(x,t) = \lim_{t \to \infty} A(x,t) = \lim_{t \to \infty} I(x,t) = 0.$$

See [Total population and disease-free equilibrium of the SEAIR mobility model](total-population-and-disease-free-equilibrium-of-the-seair-mobility-model.md) for a condition on the total population that is necessary for convergence to the state $(N^*, 0, 0, 0, 0)$.

## Remarks

Let $N^* \ge 0$ be a function on the cities for which travel is balanced, $\omega(y,x)N^*(x) = \omega(x,y)N^*(y)$ for all $x, y$. If $R_0 < 1$, then the disease-free equilibrium $(N^*, 0, 0, 0, 0)$ is stable for solutions with nonnegative classes: there is a constant $K$, which depends only on the weights and the parameters, such that, for every solution as above and every $t \ge 0$, the distance from this equilibrium at time $t$ is at most $K$ times the distance at time $0$. Such a solution need not converge to it. This is derived here. The source claims global asymptotic stability, which does not hold in general (not read; unverified); see [Next-generation reproduction number of an SEAIR model on a weighted mobility graph](next-generation-reproduction-number-of-an-seair-model-on-a-weighted-mobility-graph.md).

## Depends on

- [SEAIR model on a weighted mobility graph](seair-model-on-a-weighted-mobility-graph.md)
- [Next-generation reproduction number of an SEAIR model on a weighted mobility graph](next-generation-reproduction-number-of-an-seair-model-on-a-weighted-mobility-graph.md)

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Metzler matrices generate nonnegative semigroups](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-nonneg-of-off-diag-nonne.md)
- [Exponential decay of a Hurwitz semigroup](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-norm-exp-smul-mul-vec-le.md)

## Proof sketch

Let $F$ and $V$ be the new-infection and transition matrices of the reproduction number, and put $z = (E, A, I)$ and $J = F - V$. For a nonnegative solution $S \le N$ in every city, so $z' = Jz - q$ with $q \ge 0$ entrywise. The off-diagonal entries of $J$ are nonnegative, so $e^{tJ} \ge 0$ entrywise for $t \ge 0$, and variation of constants gives $0 \le z(t) \le e^{tJ}z(0)$. Since $F \ge 0$ and $V$ is a nonsingular M-matrix, $R_0 < 1$ gives that all eigenvalues of $J$ have negative real part, so $e^{tJ}z(0) \to 0$.

## Sources

- J. Ge, D. He, Z. Lin and H. Zhu, "Four-tier response system and spatial propagation of COVID-19 in China by a network model", arXiv:2008.08152 (2020), Section 3 (Theorem 3.1), <https://doi.org/10.48550/arXiv.2008.08152>.
