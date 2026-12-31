# CROWN relaxation of an unstable ReLU neuron

Let $l < 0 < u$ be real numbers, the bounds of the pre-activation of an unstable ReLU neuron, and let $0 \le \alpha \le 1$. The **CROWN relaxation** of the ReLU $z \mapsto \max(z, 0)$ on $[l, u]$ with lower slope $\alpha$ consists of the four numbers

$$
\underline{\alpha} = \alpha, \qquad \underline{\beta} = 0, \qquad \overline{\alpha} = \frac{u}{u - l}, \qquad \overline{\beta} = -\frac{u l}{u - l}.
$$

They are [affine bounding parameters](affine-bounding-parameters-of-an-activation.md) of the ReLU on $[l, u]$:

$$
\alpha z \le \max(z, 0) \le \frac{u}{u - l}\, z - \frac{u l}{u - l} \qquad \text{for all } z \in [l, u].
$$

See [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md) for the triangle whose upper side is the graph of the upper affine function on $[l, u]$. See [Adaptive CROWN lower slope for an unstable ReLU neuron](crown-adaptive-lower-slope.md) for a choice of $\alpha$.

## Sources

- H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh, and L. Daniel, *Efficient neural network robustness certification with general activation functions*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 4939–4948, Section 3 and Theorem 3.2. <https://proceedings.neurips.cc/paper_files/paper/2018/hash/d04863f100d59b3eb688a11f95b0ae60-Abstract.html>
- G. Singh, T. Gehr, M. Püschel, and M. Vechev, *An abstract domain for certifying neural networks*, Proceedings of the ACM on Programming Languages 3(POPL) (2019), Article 41, Section 3. <https://doi.org/10.1145/3290354>
