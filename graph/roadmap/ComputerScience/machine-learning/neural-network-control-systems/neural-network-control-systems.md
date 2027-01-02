# Neural-network control systems

Let $L \in \mathbb{N}$ and let $d_0, d_1, \dots$ be natural numbers. A *neural-network control system* (NNCS) is a pair $(f, N)$ of

- a *plant* $f : \mathbb{R}^{d_0 + d_L} \to \mathbb{R}^{d_0}$, an arbitrary function, and
- a *controller* $N$, a [deep neural network](deep-neural-network.md) with $L$ layers and dimensions $d_0, \dots, d_L$: a sequence of layers of neurons with rational weights, rational biases and identity or ReLU activations. The case $L = 0$, a network without layers, is allowed.

See [Map computed by a deep neural network](deep-neural-network-map.md) for the function $\mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ that the controller computes.

See [States of a neural-network control system](states-of-a-neural-network-control-system.md) for the iteration of plant and controller.

See [Reachability problem for neural-network control systems](nncs-reachability-problem.md) for the decision problem.

## Sources

- Christian Schilling and Martin Zimmermann, "The Reachability Problem for Neural-Network Control Systems", Bridging the Gap Between AI and Reality (AISoLA 2023), Lecture Notes in Computer Science, pp. 455–469, Springer, 2024, <https://doi.org/10.1007/978-3-031-73741-1_27>; Definitions 1 and 2 and Problem 1 in Section 2 of arXiv:2407.04988v2 (the copy read), <https://arxiv.org/abs/2407.04988v2>.
