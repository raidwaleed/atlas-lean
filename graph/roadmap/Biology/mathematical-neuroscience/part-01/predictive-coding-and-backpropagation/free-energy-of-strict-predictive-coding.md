# Free energy of strict predictive coding

Let $f_1, \dots, f_L$ with parameters $\theta_1, \dots, \theta_L$ be a feedforward network as in [Fixed points of predictive coding and the fixed prediction assumption](fixed-points-of-predictive-coding-under-the-fixed-prediction-assumption.md), with an input $x$ and a label $y \in \mathbb R^{n_L}$. For beliefs $v_\ell \in \mathbb R^{n_\ell}$, $\ell = 1, \dots, L-1$, put $v_0 = x$ and $v_L = y$. The prediction errors and the free energy of *strict predictive coding* are

$$\epsilon_\ell = f_\ell(v_{\ell-1}; \theta_\ell) - v_\ell \quad (1 \le \ell \le L), \qquad F = \frac12 \sum_{\ell=1}^{L} \lVert \epsilon_\ell \rVert^2.$$

Errors are row vectors, and Jacobians act on them from the right. Inference updates the beliefs by $v_\ell \leftarrow v_\ell + \eta\, dv_\ell$, with a step size $\eta > 0$ and

$$dv_\ell = \epsilon_\ell - \epsilon_{\ell+1} \frac{\partial f_{\ell+1}(v_\ell; \theta_{\ell+1})}{\partial v_\ell} \quad (1 \le \ell \le L-1),$$

and learning uses

$$d\theta_\ell = -\epsilon_\ell\, \frac{\partial f_\ell(v_{\ell-1}; \theta_\ell)}{\partial \theta_\ell} \quad (1 \le \ell \le L).$$

**Theorem.** Both updates are negative partial gradients of the free energy:

$$dv_\ell = -\frac{\partial F}{\partial v_\ell} \quad (1 \le \ell \le L-1), \qquad d\theta_\ell = -\frac{\partial F}{\partial \theta_\ell} \quad (1 \le \ell \le L).$$

See [Fixed points of strict predictive coding](fixed-points-of-strict-predictive-coding.md).

## Remarks

The source's claims beyond the statement above. Predictive coding interprets the network as a hierarchical Gaussian model: given $V_{\ell-1} = v_{\ell-1}$, the variable $V_\ell$ has the density $\mathcal N(v_\ell; f_\ell(v_{\ell-1}; \theta_\ell), \Sigma_\ell)$ at $v_\ell$, with positive definite covariance matrices $\Sigma_\ell$, where $\Sigma_\ell = I$ unless stated otherwise. For $\Sigma_\ell = I$, $F$ is the negative log joint density of $v_1, \dots, v_L$ given $v_0 = x$ in this model, up to a constant. Predictive coding accounts of cortex use it as the free energy of a point estimate of the beliefs.

## Sources

- R. Rosenbaum, "On the relationship between predictive coding and backpropagation", PLoS ONE 17(3) (2022) e0266102, Eqs (1)–(12) and the section on strict predictive coding, <https://doi.org/10.1371/journal.pone.0266102>, PMCID PMC8970408.
