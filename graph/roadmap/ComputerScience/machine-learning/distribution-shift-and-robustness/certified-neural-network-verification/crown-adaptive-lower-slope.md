# Adaptive CROWN lower slope for an unstable ReLU neuron

Let $l < 0 < u$ be real numbers, the bounds of the pre-activation of an unstable ReLU neuron. The **adaptive CROWN lower slope** for these bounds is

$$
\mathbf{1}_{u > -l} = \begin{cases} 1 & \text{if } u > -l, \\ 0 & \text{if } u \le -l. \end{cases}
$$

See [CROWN relaxation of an unstable ReLU neuron](crown-relaxation-of-an-unstable-relu-neuron.md) for the relaxation in which this number can be taken as the lower slope $\alpha$.

## Remarks

Among all slopes $\alpha \in [0, 1]$, the slope $\mathbf{1}_{u > -l}$ minimizes the area between the graphs of $z \mapsto \alpha z$ and $z \mapsto \frac{u}{u - l}(z - l)$ over $[l, u]$.

This is not part of the definition.

## Sources

- H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh, and L. Daniel, *Efficient neural network robustness certification with general activation functions*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 4939–4948, Section 3 and Theorem 3.2. <https://proceedings.neurips.cc/paper_files/paper/2018/hash/d04863f100d59b3eb688a11f95b0ae60-Abstract.html>
- G. Singh, T. Gehr, M. Püschel, and M. Vechev, *An abstract domain for certifying neural networks*, Proceedings of the ACM on Programming Languages 3(POPL) (2019), Article 41, Section 3. <https://doi.org/10.1145/3290354>
