# Stability of the disease-free equilibrium of an epidemic model with super-spreaders and hospital transmission

In the [epidemic model with super-spreaders and hospital transmission](epidemic-model-with-super-spreaders-and-hospital-transmission.md) let $N > 0$, and let $R_0$ be the [basic reproduction number of the model](basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md). Call a solution on $[0, \infty)$ *admissible* if its eight numbers are nonnegative at time $0$ and have the sum $N$ there. Let $x^* = (N, 0, \dots, 0)$ be the disease-free equilibrium, and let $\|\cdot\|$ be the maximum norm on $\mathbb R^8$.

**Theorem.**

1. For every nonnegative initial state with the sum $N$ there is exactly one solution on $[0, \infty)$. It stays nonnegative with the sum $N$, and it converges to an equilibrium with $E = I = P = H = 0$.
2. The equilibrium $x^*$ is not asymptotically stable, whatever $R_0$ is: for $0 < \varepsilon \le N$ the state with $S = N - \varepsilon$, $R = \varepsilon$ and the other numbers $0$ is an equilibrium at the distance $\varepsilon$ from $x^*$.
3. If $R_0 \le 1$, then $x^*$ is Lyapunov stable: for every $\varepsilon > 0$ there is $\delta > 0$ such that every admissible solution $x$ with $\|x(0) - x^*\| < \delta$ satisfies $\|x(t) - x^*\| < \varepsilon$ for every $t \ge 0$.
4. If $R_0 < 1$, then the infected numbers decay exponentially: there are $C, \alpha > 0$ such that every admissible solution satisfies $\max(E, I, P, H)(t) \le C e^{-\alpha t}\max(E, I, P, H)(0)$ for every $t \ge 0$.
5. If $R_0 > 1$, then $x^*$ is unstable: for every admissible solution with $E(0) > 0$ there is a time $t$ with $S(t) < N/R_0$, so that $\|x(t) - x^*\| > N(1 - 1/R_0)$, and there are such solutions that start as close to $x^*$ as one likes.

See also [Stability of the infected subsystem in an epidemic model with super-spreaders and hospital transmission](stable-infected-subsystem-with-super-spreaders-and-hospital-transmission.md), [Instability of the infected subsystem in an epidemic model with super-spreaders and hospital transmission](unstable-infected-subsystem-with-super-spreaders-and-hospital-transmission.md) and, for a model in which asymptomatic individuals transmit, [Reproduction number of an SEIPAHRF model with super-spreaders](../../../deterministic-transmission-models/transmission-models-with-super-spreaders-and-asymptomatics/reproduction-number-of-a-seipahrf-model-with-super-spreaders.md).

## Depends on

- [Epidemic model with super-spreaders and hospital transmission](epidemic-model-with-super-spreaders-and-hospital-transmission.md)
- [Basic reproduction number of an epidemic model with super-spreaders and hospital transmission](basic-reproduction-number-of-an-epidemic-model-with-super-spreaders-and-hospital-transmission.md)

## Proof depends on

- [Stability of the infected subsystem in an epidemic model with super-spreaders and hospital transmission](stable-infected-subsystem-with-super-spreaders-and-hospital-transmission.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)
- [Forward invariance of the nonnegative orthant](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/orthant-invariant-of-boundary-nonneg.md)
- [Exponential decay of a Hurwitz semigroup](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-norm-exp-smul-mul-vec-le.md)
- [Metzler matrices generate nonnegative semigroups](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-nonneg-of-off-diag-nonne.md)
- [Variation of constants on a compact interval](../../../../../Analysis/ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md)

## Expansion

- The statement is derived here. A good expansion compares it with Theorem 1 of the source (not read; unverified) and states it in Lean.

## Sources

- F. Ndaïrou, I. Area, J. J. Nieto, D. F. M. Torres, "Mathematical modeling of COVID-19 transmission dynamics with a case study of Wuhan", Chaos, Solitons & Fractals 135 (2020) 109846, Eqs. (1)–(7) for the model (not read; unverified), <https://doi.org/10.1016/j.chaos.2020.109846> (PMC7184012). The statement and its proof are derived here.
