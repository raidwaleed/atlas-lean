# Affine bounding parameters of an activation on an interval

Let $\phi : \mathbb{R} \to \mathbb{R}$ be a function, the activation of a neuron, and let $l$ and $u$ be real numbers. **Affine bounding parameters** of $\phi$ on $[l, u]$ are four real numbers $\underline{\alpha}$, $\underline{\beta}$, $\overline{\alpha}$ and $\overline{\beta}$ such that

$$
\underline{\alpha} z + \underline{\beta} \le \phi(z) \le \overline{\alpha} z + \overline{\beta} \qquad \text{for all } z \in [l, u].
$$

If $l > u$, the interval $[l, u]$ is empty, so any four real numbers are affine bounding parameters of $\phi$ on it.

See [CROWN relaxation of an unstable ReLU neuron](crown-relaxation-of-an-unstable-relu-neuron.md) for a choice of these numbers for the ReLU. See [CROWN backward propagation of a linear lower bound](crown-linear-bounding-propagation.md) and [CROWN backward propagation of a linear upper bound](crown-linear-upper-bound-propagation.md) for their use in a network.

## Sources

- H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh, and L. Daniel, *Efficient neural network robustness certification with general activation functions*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 4939–4948, Section 3 and Theorem 3.2. <https://proceedings.neurips.cc/paper_files/paper/2018/hash/d04863f100d59b3eb688a11f95b0ae60-Abstract.html>
- G. Singh, T. Gehr, M. Püschel, and M. Vechev, *An abstract domain for certifying neural networks*, Proceedings of the ACM on Programming Languages 3(POPL) (2019), Article 41, Section 3. <https://doi.org/10.1145/3290354>
