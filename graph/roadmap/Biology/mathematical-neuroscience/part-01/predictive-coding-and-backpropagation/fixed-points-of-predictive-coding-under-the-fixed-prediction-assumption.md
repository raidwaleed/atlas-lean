# Fixed points of predictive coding and the fixed prediction assumption

**Network.** A feedforward network of depth $L \ge 1$ is given by maps $f_\ell(\,\cdot\,;\theta_\ell) : \mathbb R^{n_{\ell-1}} \to \mathbb R^{n_\ell}$, $\ell = 1, \dots, L$, with parameters $\theta_\ell \in \mathbb R^{p_\ell}$. Each map is differentiable in its input and in its parameters. The forward pass for an input $x$ is

$$\hat v_0 = x, \qquad \hat v_\ell = f_\ell(\hat v_{\ell-1}; \theta_\ell), \qquad \hat y = \hat v_L.$$

Let $\mathcal L(\hat y, y)$ be a real loss for a label $y$ that is differentiable in its first argument at $\hat y$. Derivatives of real functions are row vectors, and Jacobians act on them from the right. The derivative $\partial \mathcal L/\partial \hat v_\ell$ is that of the loss as a function of $\hat v_\ell$, with the later layers computed from it, and $\partial \mathcal L/\partial \theta_\ell$ is that of the loss as a function of $\theta_\ell$, with the other parameters fixed. Backpropagation computes

$$\delta_L = \frac{\partial \mathcal L(\hat y, y)}{\partial \hat y}, \qquad \delta_\ell = \delta_{\ell+1}\, \frac{\partial f_{\ell+1}(\hat v_\ell; \theta_{\ell+1})}{\partial \hat v_\ell} \quad (1 \le \ell \le L-1).$$

**Fixed prediction assumption.** For beliefs $v_\ell \in \mathbb R^{n_\ell}$, $\ell = 1, \dots, L-1$, put

$$\epsilon_\ell = \hat v_\ell - v_\ell \quad (1 \le \ell \le L-1), \qquad \epsilon_L = \frac{\partial \mathcal L(\hat y, y)}{\partial \hat y}.$$

The error $\epsilon_L$ is held fixed. Inference updates the beliefs by $v_\ell \leftarrow v_\ell + \eta\, dv_\ell$, with a step size $\eta > 0$ and

$$dv_\ell = \epsilon_\ell - \epsilon_{\ell+1} \frac{\partial f_{\ell+1}(\hat v_\ell; \theta_{\ell+1})}{\partial \hat v_\ell} \quad (1 \le \ell \le L-1),$$

and learning uses

$$d\theta_\ell = -\epsilon_\ell \frac{\partial f_\ell(\hat v_{\ell-1}; \theta_\ell)}{\partial \theta_\ell} \quad (1 \le \ell \le L).$$

**Theorem.** If the beliefs are a fixed point of inference, $dv_\ell = 0$ for $\ell = 1, \dots, L-1$, then

$$\epsilon_\ell = \delta_\ell = \frac{\partial \mathcal L(\hat y, y)}{\partial \hat v_\ell}, \qquad d\theta_\ell = -\frac{\partial \mathcal L(\hat y, y)}{\partial \theta_\ell}, \qquad \ell = 1, \dots, L.$$

See [Hidden-layer precisions in predictive coding](hidden-layer-precisions-in-predictive-coding.md), [Output precision in predictive coding](output-precision-in-predictive-coding.md), [Free energy of strict predictive coding](free-energy-of-strict-predictive-coding.md), [Fixed points of strict predictive coding](fixed-points-of-strict-predictive-coding.md), [Strict predictive coding at the forward pass](strict-predictive-coding-at-the-forward-pass.md) and [Strict predictive coding and backpropagation on a two-layer linear network](strict-predictive-coding-and-backpropagation-on-a-two-layer-linear-network.md).

## Remarks

The source's claims beyond the statement above. Inference is initialized at $v_\ell = \hat v_\ell$. Backpropagation computes the negative gradients $-\delta_\ell\, \partial f_\ell(\hat v_{\ell-1}; \theta_\ell)/\partial \theta_\ell = -\partial \mathcal L/\partial \theta_\ell$.

## Proof sketch

(outline; not compared with the source's proof)

Setting $dv_\ell = 0$ gives the backward recursion $\epsilon_\ell = \epsilon_{\ell+1} J_{\ell+1}$, where $J_{\ell+1}$ is the Jacobian of $f_{\ell+1}$. Under the fixed prediction assumption $J_{\ell+1}$ is evaluated at the forward pass, where $\hat v_{\ell+1} = f_{\ell+1}(\hat v_\ell; \theta_{\ell+1})$ holds, so the chain rule collapses the product and the recursion is literally the backward pass started from the fixed $\epsilon_L = \delta_L$.

## Sources

- R. Rosenbaum, "On the relationship between predictive coding and backpropagation", PLoS ONE 17(3) (2022) e0266102, Eqs (1)–(12) and the section on the fixed prediction assumption, <https://doi.org/10.1371/journal.pone.0266102>, PMCID PMC8970408.
