# One-step recursion for the squared distance of projected TD(0)

In the setting of [the bias of projected linear TD(0) along a Markov trajectory](bias-of-projected-td-along-a-markov-trajectory.md), with $R\ge\lVert\theta^*\rVert_2$, $\lVert\theta_0\rVert_2\le R$ and $G=r_{\max}+2R$, let $\zeta_t=\bigl\langle h_{\theta_t}(O_t)-\bar h(\theta_t),\ \theta_t-\theta^*\bigr\rangle$. Then for every $t\ge0$

$$
\lVert\theta_{t+1}-\theta^*\rVert_2^2\le\lVert\theta_t-\theta^*\rVert_2^2-2\alpha_t(1-\gamma)\lVert\theta_t-\theta^*\rVert_\Sigma^2+2\alpha_t\zeta_t+\alpha_t^2G^2 ,
$$

pointwise, and hence also for the expectations.

## Depends on

- [Bias of projected linear TD(0) along a Markov trajectory](bias-of-projected-td-along-a-markov-trajectory.md)
- [The mean direction of linear TD(0) is a pseudo-gradient](td-mean-direction-is-a-pseudo-gradient.md), for $\Sigma$

## Proof depends on

- [Nonexpansiveness of nearest-point selection](../../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/norm-sub-le-of-is-nearest-point.md)
- [The mean direction of linear TD(0) is a pseudo-gradient](td-mean-direction-is-a-pseudo-gradient.md), its item 1
- [Bias of projected linear TD(0) along a Markov trajectory](bias-of-projected-td-along-a-markov-trajectory.md), for the bound $\lVert h_\theta(O_t)\rVert_2\le G$

## Expansion

- Source check: compare with the recursion in the proof of Theorem 3 of the source below.

## Sources

- J. Bhandari, D. Russo and R. Singal, *A finite time analysis of temporal difference learning with linear function approximation*, Operations Research 69(3), 950-973, 2021, <https://doi.org/10.1287/opre.2020.2024>, Theorem 3 and its proof, with numbering as in arXiv:1806.02450v2 (not read; unverified), as background. The statement in this form and its proof are derived here.
