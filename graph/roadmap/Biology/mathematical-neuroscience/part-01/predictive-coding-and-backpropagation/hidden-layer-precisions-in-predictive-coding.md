# Hidden-layer precisions in predictive coding

Take the network, the loss, the forward pass $\hat v_\ell$ and the output $\hat y$ of [Fixed points of predictive coding and the fixed prediction assumption](fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md). Let $P_1, \dots, P_{L-1}$ be symmetric matrices, for instance the precision matrices $P_\ell = \Sigma_\ell^{-1}$, where $\Sigma_\ell$ is the covariance matrix of layer $\ell$ in the Gaussian model of [Free energy of strict predictive coding](free-energy-of-strict-predictive-coding.md), and replace the errors by

$$\tilde\epsilon_\ell = (\hat v_\ell - v_\ell) P_\ell \quad (1 \le \ell \le L-1), \qquad \tilde\epsilon_L = \frac{\partial \mathcal L(\hat y, y)}{\partial \hat y}.$$

The updates $dv_\ell$ and $d\theta_\ell$ are those of the page [Fixed points of predictive coding and the fixed prediction assumption](fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md), with $\tilde\epsilon_\ell$ in place of $\epsilon_\ell$.

**Theorem.** If the beliefs $v_1, \dots, v_{L-1}$ are a fixed point of inference, $dv_\ell = 0$ for $\ell = 1, \dots, L-1$, then

$$\tilde\epsilon_\ell = \frac{\partial \mathcal L(\hat y, y)}{\partial \hat v_\ell}, \qquad d\theta_\ell = -\frac{\partial \mathcal L(\hat y, y)}{\partial \theta_\ell}, \qquad \ell = 1, \dots, L.$$

See [Output precision in predictive coding](output-precision-in-predictive-coding.md).

## Proof sketch

(outline; not compared with the source's proof)

Precision weighting changes only the variable in which the recursion is written, not the recursion itself, which is why hidden-layer precisions drop out.

## Sources

- R. Rosenbaum, "On the relationship between predictive coding and backpropagation", PLoS ONE 17(3) (2022) e0266102, Eqs (1)–(12) and the section on precision matrices in hidden layers, <https://doi.org/10.1371/journal.pone.0266102>, PMCID PMC8970408.
