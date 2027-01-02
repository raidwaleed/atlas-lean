# Reachability problem for neural-network control systems

Let $(f, N)$ be a [neural-network control system](neural-network-control-systems.md) with plant $f : \mathbb{R}^{d_0 + d_L} \to \mathbb{R}^{d_0}$ and controller $N$, a deep neural network with $L$ layers and dimensions $d_0, \dots, d_L$. Write $N : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ also for the [map computed by the network](deep-neural-network-map.md), and let $\Phi : \mathbb{R}^{d_0} \to \mathbb{R}^{d_0}$,

$$
\Phi(x) = f\bigl(x, N(x)\bigr),
$$

be one iteration, where $(x, u) \in \mathbb{R}^{d_0 + d_L}$ lists the coordinates of $x$ and then those of $u$.

A finite set $C$ of pairs $(a, b)$ with $a \in \mathbb{Q}^{d_0}$ and $b \in \mathbb{Q}$ defines the polyhedron

$$
P(C) = \Bigl\{x \in \mathbb{R}^{d_0} : \sum_{i=1}^{d_0} a_i x_i \le b \text{ for all } (a, b) \in C\Bigr\},
$$

which is all of $\mathbb{R}^{d_0}$ when $C$ is empty. Let $C_0$ and $C_T$ be two such sets, with $X_0 = P(C_0)$ the polyhedron of initial states and $T = P(C_T)$ the polyhedron of target states. The instance $(N, f, C_0, C_T)$ is a *yes-instance* when there are $x_0 \in X_0$ and $t \in \mathbb{N}$ with

$$
\Phi^t(x_0) \in T,
$$

where $\Phi^0$ is the identity. The *reachability problem for neural-network control systems* asks whether a given instance is a yes-instance.

An instance with $X_0 \cap T \ne \emptyset$ is a yes-instance: take $t = 0$. This is not part of the definition.

See [States of a neural-network control system](states-of-a-neural-network-control-system.md) for the sequence of states from $x_0$.

See [H-polyhedron](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/h-polyhedron.md) and [Rational polyhedron](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/is-rational-polyhedron.md) for polyhedra given by a matrix and a vector.

See [NNCS reachability with a projection plant](projection-plant-reachability.md) for the plant $f(x, u) = u$.

## Remarks

The source's problem allows any plant. As an input to an algorithm, which reads a finite string, the plant must be given finitely. The network is given by its layers, with the rational weights, the rational bias and the activation of each neuron, and each polyhedron by finitely many rational constraints.

The source's claims beyond the statement above. The undecidability results of the source use the plant $f(x, u) = u$, with $d_L = d_0$.

## Sources

- Christian Schilling and Martin Zimmermann, "The Reachability Problem for Neural-Network Control Systems", Bridging the Gap Between AI and Reality (AISoLA 2023), Lecture Notes in Computer Science, pp. 455–469, Springer, 2024, <https://doi.org/10.1007/978-3-031-73741-1_27>; Problem 1 in Section 2 of arXiv:2407.04988v2, <https://arxiv.org/abs/2407.04988v2>.
