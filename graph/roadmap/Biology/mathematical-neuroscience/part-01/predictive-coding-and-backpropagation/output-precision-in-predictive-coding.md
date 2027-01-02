# Output precision in predictive coding

Take the network, the forward pass $\hat v_\ell$ and the output $\hat y$ of [Fixed points of predictive coding and the fixed prediction assumption](fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md), the squared loss $\mathcal L = \frac12 \lVert \hat y - y \rVert^2$ for a label $y \in \mathbb R^{n_L}$, and symmetric matrices $P_1, \dots, P_L$, for instance the precision matrices of the layers. Replace the errors by

$$\tilde\epsilon_\ell = (\hat v_\ell - v_\ell) P_\ell \quad (1 \le \ell \le L-1), \qquad \tilde\epsilon_L = (\hat y - y) P_L.$$

The updates $dv_\ell$ and $d\theta_\ell$ are those of that page with $\tilde\epsilon_\ell$ in place of $\epsilon_\ell$.

**Theorem.** If the beliefs $v_1, \dots, v_{L-1}$ are a fixed point of inference, $dv_\ell = 0$ for $\ell = 1, \dots, L-1$, then

$$d\theta_\ell = -(\hat y - y)\, P_L\, \frac{\partial \hat y}{\partial \theta_\ell} = -\frac{\partial \mathcal L}{\partial \hat y}\, P_L\, \frac{\partial \hat y}{\partial \theta_\ell}, \qquad \ell = 1, \dots, L,$$

where $\partial \hat y/\partial \theta_\ell$ is the Jacobian of the output as a function of $\theta_\ell$, with the other parameters fixed.

See [Hidden-layer precisions in predictive coding](hidden-layer-precisions-in-predictive-coding.md).

## Sources

- R. Rosenbaum, "On the relationship between predictive coding and backpropagation", PLoS ONE 17(3) (2022) e0266102, Eqs (1)–(12) and the section on precision matrices in hidden layers, <https://doi.org/10.1371/journal.pone.0266102>, PMCID PMC8970408.
