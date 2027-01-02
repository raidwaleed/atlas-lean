# Strict predictive coding at the forward pass

Consider strict predictive coding as in [Free energy of strict predictive coding](free-energy-of-strict-predictive-coding.md), for a network of depth $L \ge 2$, with the updates $dv_\ell$ and $d\theta_\ell$ defined there. Let $\hat v_\ell$ be the forward pass for the input $x$, $\hat y = \hat v_L$, and let $\delta_\ell$ be the errors of backpropagation, as in [Fixed points of predictive coding and the fixed prediction assumption](fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md), for the squared loss $\mathcal L = \frac12 \lVert \hat y - y \rVert^2$.

**Theorem.** Suppose that the forward pass is a fixed point of inference: for the beliefs $v_\ell = \hat v_\ell$, $\ell = 1, \dots, L-1$, all $dv_\ell$ vanish. Then

$$\delta_\ell = 0, \qquad \frac{\partial \mathcal L}{\partial \theta_\ell} = 0 \qquad (1 \le \ell \le L-1), \qquad d\theta_L = -\frac{\partial \mathcal L}{\partial \theta_L}.$$

See [Strict predictive coding and backpropagation on a two-layer linear network](strict-predictive-coding-and-backpropagation-on-a-two-layer-linear-network.md).

## Remarks

For $L = 1$ there is no hidden layer and $\epsilon_1 = \hat y - y$, so $d\theta_1 = -\partial \mathcal L/\partial \theta_1$ holds as well.

## Sources

- R. Rosenbaum, "On the relationship between predictive coding and backpropagation", PLoS ONE 17(3) (2022) e0266102, Eqs (1)–(12) and the section on strict predictive coding, <https://doi.org/10.1371/journal.pone.0266102>, PMCID PMC8970408.
