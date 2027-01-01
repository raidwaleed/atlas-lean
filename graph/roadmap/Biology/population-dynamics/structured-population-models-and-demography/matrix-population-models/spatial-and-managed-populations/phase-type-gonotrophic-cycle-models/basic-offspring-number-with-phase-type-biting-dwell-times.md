# Stability of extinction with phase-type biting dwell times

Let $\vec\alpha \in \mathbb{R}^n$ be a probability vector (entries at least $0$ with the sum $1$), let $A$ be a real $n \times n$ matrix with entries $a_{ij} \ge 0$ for $i \ne j$, $a_{jj} < 0$ and row sums at most $0$, and let $\mu > 0$ and $\rho_J, \mu_J, \gamma_V, \gamma_R \ge 0$. Consider the [phase-type gonotrophic cycle model](phase-type-gonotrophic-cycle-model.md) with a recruitment $\varphi(V, J)$ that is continuously differentiable near $(0, 0)$ and has $\varphi(0, 0) = 0$. Let $\phi_V = \partial_V\varphi(0,0)$ and $\phi_J = \partial_J\varphi(0,0)$, and suppose that

$$\phi_V \ge 0 \qquad\text{and}\qquad \phi_J < \rho_J + \mu_J .$$

The state $J = V = R = 0$, $\vec B = 0$ is the *extinction equilibrium*. Let $\mathcal N_0$ be the [basic offspring number](basic-offspring-number-of-the-gonotrophic-cycle-model.md).

**Theorem.**

1. All eigenvalues of the Jacobian matrix at the extinction equilibrium have negative real parts if and only if $\mathcal N_0 < 1$.
2. If $\mathcal N_0 < 1$, the extinction equilibrium is locally asymptotically stable.
3. If $\mathcal N_0 > 1$, the extinction equilibrium is unstable.

See [Positive equilibrium of the phase-type gonotrophic cycle model under logistic recruitment](positive-equilibrium-under-logistic-recruitment.md) and [Positive equilibria of the phase-type gonotrophic cycle model under linear recruitment](positive-equilibria-under-linear-recruitment.md) for the other equilibria.

## Remarks

Under the other hypotheses above, if $\phi_V < 0$ and $\mathcal N_0 > -1$, the extinction equilibrium is locally asymptotically stable.

## Depends on

- [Phase-type gonotrophic cycle model](phase-type-gonotrophic-cycle-model.md)
- [Basic offspring number of the phase-type gonotrophic cycle model](basic-offspring-number-of-the-gonotrophic-cycle-model.md)

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../../../../epidemiology/reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md): part 1.
- [Unstable mode of the infected subsystem exactly when $R_0 > 1$](../../../../../epidemiology/reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/exists-re-pos-iff-one-lt-r0.md): part 3.
- [Lyapunov's indirect method with existence of solutions](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md): part 2.
- [Lyapunov's indirect method, instability](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md): part 3.

## Proof sketch

(outline; not compared with the source's proof)

The threshold comes from the next-generation matrix of the linearization at the origin.

## Expansion

- The theorem is derived here; it corrects the claim that the extinction equilibrium is locally asymptotically stable if and only if $\mathcal N_0 < 1$. A good expansion compares it with Theorem 1 of the source and states it in Lean.

## Sources

- K. J. Dahlin, M. A. Robert, L. M. Childs, "Once bitten, twice shy: a modeling framework for incorporating heterogeneous mosquito biting into transmission models", Bulletin of Mathematical Biology (2025), Eqs. (1)–(2), Proposition 1, Theorem 1 and Corollaries 1–2, <https://doi.org/10.1007/s11538-025-01540-z>, PMCID PMC12528224.
