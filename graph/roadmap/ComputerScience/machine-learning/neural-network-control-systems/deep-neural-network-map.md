# Map computed by a deep neural network

Let $N = (\ell_1, \dots, \ell_L)$ be a [deep neural network with rational weights](deep-neural-network.md) with $L \in \mathbb{N}$ layers and dimensions $d_0, \dots, d_L$. The same letter denotes a neuron, a layer or a network and the map that it computes.

A neuron $\nu$ with weights $c_1, \dots, c_m \in \mathbb{Q}$, bias $b \in \mathbb{Q}$ and activation $\sigma$, the identity or $y \mapsto \max\{y, 0\}$, computes the map $\nu : \mathbb{R}^m \to \mathbb{R}$,

$$
\nu(x) = \sigma\Bigl(\sum_{i=1}^m c_i x_i + b\Bigr).
$$

A layer $\ell = (\nu_1, \dots, \nu_p)$ of neurons with input dimension $m$ computes the map $\ell : \mathbb{R}^m \to \mathbb{R}^p$, $\ell(x) = (\nu_1(x), \dots, \nu_p(x))$. The *map computed by* $N$ is the composition $N : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ of its layers,

$$
N(x) = \ell_L\bigl(\ell_{L-1}(\cdots \ell_1(x) \cdots)\bigr),
$$

which is the identity of $\mathbb{R}^{d_0}$ when $L = 0$.

## Remarks

Equivalently, $N$ is the [forward pass](../supervised-learning/backpropagation/forward.md) through the first $L$ layers of any [feedforward network](../supervised-learning/backpropagation/net.md) whose first $L$ layers are the maps $\ell_1, \dots, \ell_L$. This is not part of the definition.

## Sources

- Christian Schilling and Martin Zimmermann, "The Reachability Problem for Neural-Network Control Systems", Bridging the Gap Between AI and Reality (AISoLA 2023), Lecture Notes in Computer Science, pp. 455–469, Springer, 2024, <https://doi.org/10.1007/978-3-031-73741-1_27>; Definition 1 in Section 2 of arXiv:2407.04988v2, <https://arxiv.org/abs/2407.04988v2>.
