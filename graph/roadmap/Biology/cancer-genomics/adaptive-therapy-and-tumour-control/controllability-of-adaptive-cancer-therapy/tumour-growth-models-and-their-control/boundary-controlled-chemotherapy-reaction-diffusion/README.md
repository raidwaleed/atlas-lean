# Boundary-controlled chemotherapy in reaction–diffusion models

Morgan, Tang and Yin study a quasilinear reaction–diffusion model for normal, tumour and immune cells and a chemotherapeutic drug injected through the boundary. The injection is switched off when the normal-cell density falls below a prescribed level. The results below separate the model's well-posedness, large-time dynamics and boundary-control problem.

## Well-posedness

- [Global existence of nonnegative bounded weak solutions](../../exists-global-weak-solution.md)
- [Uniqueness of weak solutions for Hölder continuous diffusivities](../../weak-solution-unique.md)
- [A weak solution bounded uniformly in time](../../exists-global-weak-solution-bounded-by.md)

## Large-time dynamics

- [Decay of the drug concentration](../../tendsto-e-lp-norm-drug.md)
- [Eventual positive lower bound of the immune cells](../../immune-eventually-ge.md)
- [Exponential elimination of the tumour](../../tumour-exponential-decay.md)

## Boundary-control optimization

- [Existence of an optimal injection rate](../../exists-is-optimal-rate.md)
- [Linearized system at an optimal injection rate](../../exists-is-linearized-solution.md)

In arXiv:2408.02227v2, Corollary 2.5 calls the solution operators a semigroup and states that it has a maximal attractor under (H1)–(H4) with the constant $A_1$ of (H2) independent of time, although those hypotheses still permit time-dependent coefficients and inputs. In (H5) and the proof of Theorem 2.7, $R_0$ is used both for the terminal-window bound and for the global growth-rate bound of (H1); if those bounds are distinct, the recurrence (13)–(14) retains an additive term. Section 3.2 calls Theorem 3.3 a first-order optimality condition, while the theorem itself asserts only that the linearized system (16)–(17) has a weak solution.

The results use these definitions: [the model](../../model-2.md), its [weak solutions](../../is-weak-solution.md), the [admissible injection rates](../../admissible-rates.md), the [cost](../../cost.md) and [optimal rates](../../is-optimal-rate.md).

Under suitable smoothness and compatibility conditions the weak solution is classical. For time-independent coefficients and inputs, if each nonnegative bounded initial state gives a unique global weak solution, restarting it gives a semigroup on $L^\infty_+(\Omega)^4$. Corollary 2.5 asserts the existence of a maximal attractor; in this autonomous setting that needs continuity of the solution maps at positive times, a bounded absorbing set and asymptotic compactness in this space.

As printed, Theorem 2.7 asserts positive constants $R_*$ and $\tau_*=\tau_*(R_*)$ such that the tumour decays if $R_0$ in (H5) satisfies $R_0<R_*$. This holds with any $R_*\le R_0$, so [Exponential elimination of the tumour](../../tumour-exponential-decay.md) states the threshold $R_*=c_2\gamma_I$ that the proof uses, where $\gamma_I=\liminf_{t\to\infty}\operatorname*{ess\,inf}_{x\in\Omega}I(x,t)$. The proof bounds the growth between windows by $r_2\le R_0$ uniformly in all variables, so both bounds are read as one constant, and the window condition then holds automatically. With a separate, smaller window bound the proof's step $\|T(j\mathsf L)\|_{L^\infty}\le e^{-\delta_*\xi}\|T((j-1)\mathsf L)\|_{L^\infty}+e^{-\delta_*\xi}\omega R_0(\mathsf L-\xi)$ keeps an additive term and does not give decay to $0$.

## Ideas of the proofs

Boundedness comes from an $L^1$ bound plus an Alikakos–Moser type iteration (an $L^\infty$ estimate for subsolutions with nonlinear boundary flux whose constant does not depend on the time horizon). The decay of the drug follows from the vanishing boundary input. Since $R_0<R_*$, the immune kill term $c_2IT$ dominates tumour reproduction at all large times, so $T$ contracts by a fixed factor per period, giving exponential decay. Existence of an optimal control is argued with feasible pairs of a control and a state. The compactness argument must pass to the limit in the state equations and the terminal tumour mass, recover the two integral constraints from a penalty, and use weak-star lower semicontinuity of the control norm. A single-valued control-to-state map would need a separate uniqueness argument.

## Sources

- Jeff Morgan, Bao Quoc Tang, Hong-Ming Yin, "Existence, stability and optimal drug dosage for a reaction-diffusion system arising in a cancer treatment", Communications in Mathematical Sciences 24 (2026), 1543–1561, <https://doi.org/10.4310/cms.260601202610>. Published version of arXiv:2408.02227, cited next; locators there refer to the arXiv version.
- Jeff Morgan, Bao Quoc Tang, Hong-Ming Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Theorem 2.3, Proposition 2.4, Corollary 2.5, (H5), Lemma 2.6, Theorem 2.7 with (12)–(14), Section 3, Lemma 3.2 and Theorems 3.1 and 3.3, <https://doi.org/10.48550/arXiv.2408.02227>.
