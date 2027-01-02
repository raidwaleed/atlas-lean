# CROWN backward propagation of a linear upper bound

Let $L \ge 1$, let $n_0, n_1, n_2, \dots$ be nonnegative integers, the layer widths, and for $1 \le k \le L$ let $W_k \in \mathbb{R}^{n_k \times n_{k-1}}$ and $b_k \in \mathbb{R}^{n_k}$. Let $\phi : \mathbb{R} \to \mathbb{R}$ be an activation. On an input $x \in \mathbb{R}^{n_0}$ the network computes $x^{(0)} = x$, the pre-activations $z^{(k)} = W_k x^{(k-1)} + b_k$ for $1 \le k \le L$, and $x^{(k)} = \phi(z^{(k)})$, entry by entry, at the hidden layers $1 \le k \le L - 1$. Its output is $f(x) = z^{(L)}$.

For every hidden layer $1 \le k \le L - 1$ and every neuron $1 \le i \le n_k$, let $l^{(k)}_i$ and $u^{(k)}_i$ be real numbers, and let $\underline{\alpha}^{(k)}_i, \underline{\beta}^{(k)}_i, \overline{\alpha}^{(k)}_i, \overline{\beta}^{(k)}_i$ be [affine bounding parameters](affine-bounding-parameters-of-an-activation.md) of $\phi$ on $[l^{(k)}_i, u^{(k)}_i]$. Let $c \in \mathbb{R}^{n_L}$. For a real number $t$, write $t^+ = \max(t, 0)$ and $t^- = \min(t, 0)$.

The **backward propagation of a linear upper bound** for $c^\top f(x)$ defines row vectors $\overline{A}^{(k)} \in \mathbb{R}^{1 \times n_k}$ and real numbers $\overline{d}^{(k)}$ by recursion from $k = L$ down to $k = 0$. It starts from

$$
\overline{A}^{(L)} = c^\top, \qquad \overline{d}^{(L)} = 0,
$$

so that $c^\top f(x) = \overline{A}^{(L)} z^{(L)} + \overline{d}^{(L)}$. For $0 \le k < L$, put

$$
m^{(k)} = \overline{A}^{(k+1)} W_{k+1}, \qquad \delta^{(k)} = \overline{d}^{(k+1)} + \overline{A}^{(k+1)} b_{k+1}.
$$

If $k \ge 1$, every coefficient $m^{(k)}_i$ is split into its nonnegative part, which takes the upper affine function of neuron $i$, and its nonpositive part, which takes the lower one:

$$
\overline{A}^{(k)}_i = (m^{(k)}_i)^+ \overline{\alpha}^{(k)}_i + (m^{(k)}_i)^- \underline{\alpha}^{(k)}_i, \qquad \overline{d}^{(k)} = \delta^{(k)} + \sum_{i=1}^{n_k} \Bigl( (m^{(k)}_i)^+ \overline{\beta}^{(k)}_i + (m^{(k)}_i)^- \underline{\beta}^{(k)}_i \Bigr).
$$

If $k = 0$, then $\overline{A}^{(0)} = m^{(0)}$ and $\overline{d}^{(0)} = \delta^{(0)}$. The result is the affine function $x \mapsto \overline{A}^{(0)} x + \overline{d}^{(0)}$ of the input. For $k > L$, both $\overline{A}^{(k)}$ and $\overline{d}^{(k)}$ are $0$ by convention.

See [CROWN backward propagation of a linear lower bound](crown-linear-bounding-propagation.md) for the other bound. See [Soundness and closed-form dual-norm bounds of CROWN](crown-soundness-and-dominance-over-ibp.md) for the inequality between the affine function and $c^\top f(x)$.

## Sources

- H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh, and L. Daniel, *Efficient neural network robustness certification with general activation functions*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 4939–4948, Section 3 and Theorem 3.2. <https://proceedings.neurips.cc/paper_files/paper/2018/hash/d04863f100d59b3eb688a11f95b0ae60-Abstract.html>
- G. Singh, T. Gehr, M. Püschel, and M. Vechev, *An abstract domain for certifying neural networks*, Proceedings of the ACM on Programming Languages 3(POPL) (2019), Article 41, Section 3. <https://doi.org/10.1145/3290354>
