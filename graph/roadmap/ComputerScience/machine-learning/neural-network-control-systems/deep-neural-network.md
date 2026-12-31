# Deep neural networks with rational weights

A *neuron* with input dimension $m \in \mathbb{N}$ consists of rational weights $c_1, \dots, c_m$, a rational bias $b$ and an activation $\sigma : \mathbb{R} \to \mathbb{R}$, which is either the identity $y \mapsto y$ or the [rectified linear unit](../neural-networks/iterated-tent-map-as-a-feedforward-relu-network/relu.md) $y \mapsto \max\{y, 0\}$. A *layer* with input dimension $m$ and output dimension $p \in \mathbb{N}$ is a sequence $(\nu_1, \dots, \nu_p)$ of neurons with input dimension $m$.

Let $L \in \mathbb{N}$ and let $d_0, d_1, \dots$ be natural numbers. A *deep neural network* with $L$ layers and dimensions $d_0, \dots, d_L$ is a sequence $(\ell_1, \dots, \ell_L)$ in which $\ell_i$ is a layer with input dimension $d_{i-1}$ and output dimension $d_i$. For $L = 0$ the sequence is empty.

See [Map computed by a deep neural network](deep-neural-network-map.md) for the function that such a network computes.

See [Neural-network control systems](neural-network-control-systems.md) for systems with such a network as controller.

## Remarks

The source's claims beyond the statement above. A network there has at least one layer, and all its layers except the last are called *hidden*.

## Sources

- Christian Schilling and Martin Zimmermann, "The Reachability Problem for Neural-Network Control Systems", Bridging the Gap Between AI and Reality (AISoLA 2023), Lecture Notes in Computer Science, pp. 455–469, Springer, 2024, <https://doi.org/10.1007/978-3-031-73741-1_27>; Definition 1 in Section 2 of arXiv:2407.04988v2, <https://arxiv.org/abs/2407.04988v2>.
