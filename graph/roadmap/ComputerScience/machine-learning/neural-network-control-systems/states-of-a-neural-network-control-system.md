# States of a neural-network control system

Let $(f, N)$ be a [neural-network control system](neural-network-control-systems.md) with plant $f : \mathbb{R}^{d_0 + d_L} \to \mathbb{R}^{d_0}$ and controller $N$, a deep neural network with $L$ layers and dimensions $d_0, \dots, d_L$. Write $N : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ also for the [map computed by the network](deep-neural-network-map.md), and for $x \in \mathbb{R}^{d_0}$ and $u \in \mathbb{R}^{d_L}$ let $(x, u) \in \mathbb{R}^{d_0 + d_L}$ list the coordinates of $x$ and then those of $u$.

The *states* from an initial state $x_0 \in \mathbb{R}^{d_0}$ are the sequence $x_0, x_1, x_2, \dots$ in $\mathbb{R}^{d_0}$ given for $t \ge 1$ by

$$
u_t = N(x_{t-1}), \qquad x_t = f(x_{t-1}, u_t),
$$

where $u_t \in \mathbb{R}^{d_L}$ is called the control input.

See [Reachability problem for neural-network control systems](nncs-reachability-problem.md) for the decision problem.

## Sources

- Christian Schilling and Martin Zimmermann, "The Reachability Problem for Neural-Network Control Systems", Bridging the Gap Between AI and Reality (AISoLA 2023), Lecture Notes in Computer Science, pp. 455–469, Springer, 2024, <https://doi.org/10.1007/978-3-031-73741-1_27>; Definition 2 in Section 2 of arXiv:2407.04988v2, <https://arxiv.org/abs/2407.04988v2>.
