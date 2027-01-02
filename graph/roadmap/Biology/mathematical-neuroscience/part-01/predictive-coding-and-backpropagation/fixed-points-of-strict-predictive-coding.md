# Fixed points of strict predictive coding

Consider strict predictive coding as in [Free energy of strict predictive coding](free-energy-of-strict-predictive-coding.md), with the prediction errors $\epsilon_\ell$ and the inference updates $dv_\ell$ defined there, and let $\hat v_\ell$ be the forward pass of the network for the input $x$. Let the beliefs $v_1, \dots, v_{L-1}$ be a fixed point of inference, $dv_\ell = 0$ for $\ell = 1, \dots, L-1$.

**Theorem.**

1. The errors satisfy the recursion

    $$\epsilon_\ell = \epsilon_{\ell+1} \frac{\partial f_{\ell+1}(v_\ell; \theta_{\ell+1})}{\partial v_\ell}, \qquad \ell = 1, \dots, L-1.$$

2. If $L \ge 2$, the last hidden error is the gradient of the squared loss of the prediction from $v_{L-1}$,

    $$\epsilon_{L-1} = \frac{\partial}{\partial v_{L-1}}\, \frac12 \lVert f_L(v_{L-1}; \theta_L) - y \rVert^2.$$

3. The beliefs equal the forward pass, $v_\ell = \hat v_\ell$ for $\ell = 1, \dots, L-1$, if and only if the hidden errors $\epsilon_1, \dots, \epsilon_{L-1}$ vanish.

See [Strict predictive coding at the forward pass](strict-predictive-coding-at-the-forward-pass.md).

## Remarks

The beliefs equal the forward pass exactly when all hidden errors vanish. This holds for all beliefs $v_1, \dots, v_{L-1}$, not only at a fixed point of inference: both conditions say that $v_\ell = f_\ell(v_{\ell-1}; \theta_\ell)$ for $\ell = 1, \dots, L-1$, starting from $v_0 = x$.

For $\ell \le L-2$ the product of Jacobians evaluated at the beliefs need not collapse by the chain rule, because in general $v_\ell \ne f_\ell(v_{\ell-1}; \theta_\ell)$.

The source's claims beyond the statement above. In the source's numerical runs, strict predictive coding still learns on MNIST although its updates do not match the gradients (it failed to converge on the 6-layer CIFAR-10 model), and strict updates with a step of $0.5$ or $1$ diverge.

## Sources

- R. Rosenbaum, "On the relationship between predictive coding and backpropagation", PLoS ONE 17(3) (2022) e0266102, Eqs (1)–(12) and the section on strict predictive coding, <https://doi.org/10.1371/journal.pone.0266102>, PMCID PMC8970408.
