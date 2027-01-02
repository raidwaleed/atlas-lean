# Bayes formula for an absolutely continuous change of measure

Let $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$ be a filtered probability space whose filtration satisfies the usual conditions of right continuity and completeness with respect to the $P$-null sets, let $Q$ be a probability measure on $\mathcal{F}_\infty = \sigma(\bigcup_t \mathcal{F}_t)$ that is absolutely continuous with respect to $P$, and let $L_\infty = dQ/dP$ on $\mathcal{F}_\infty$ and $L_t = E[L_\infty \mid \mathcal{F}_t]$ be its *density process*. Let $(\mathcal{Q}_t)$ be the augmentation of $(\mathcal{F}_t)$ by the $Q$-null sets.

**Theorem.** For every $\mathcal{F}_\infty$-measurable, $Q$-integrable random variable $H$ and every $t \ge 0$,

$$
E[L_\infty H \mid \mathcal{F}_t] = L_t \, E_Q[H \mid \mathcal{Q}_t] \quad P\text{-almost surely},
$$

where the right side is evaluated with an $\mathcal{F}_t$-measurable version of $E_Q[H \mid \mathcal{Q}_t]$.

## Proof sketch

One proof uses:

- [Tower property of conditional expectation](tower-property/tower-property.md): for $A\in\mathcal F_t$, bring $\mathbf1_A$ inside the conditional expectations and take expectations under $P$ and $Q$, respectively. Since $L_t$ is the density of $Q$ relative to $P$ on $\mathcal F_t$, both sides integrate over $A$ under $P$ to $E_Q[\mathbf1_A H]$.

## Remarks

The statement uses:

- [Conditional expectation given a σ-field](conditional-expectation-given-a-sigma-field/conditional-expectation.md): conditional expectations under $P$ and $Q$.

## Sources

- P. Collin-Dufresne, R. Goldstein and J. Hugonnier, “A general formula for valuing defaultable securities”, *Econometrica* 72(5) (2004), 1377–1407, <https://doi.org/10.1111/j.1468-0262.2004.00538.x>; published version hosted by the third author's laboratory: <https://www.epfl.ch/labs/sfi-jh/wp-content/uploads/2019/07/formula.pdf>: Appendix A, Lemma A.3, with its proof.
