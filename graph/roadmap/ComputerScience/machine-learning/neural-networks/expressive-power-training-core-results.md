# Expressive power, training and generalisation of deep networks: core results

Layered parametric functions trained by gradient methods: what they can represent, how training behaves in wide and deep networks, and why they generalise.

Mathematics Subject Classification (MSC2020): 68T07.

## Depends on

None.

## Proof depends on

None.

## Expansion

These items of the list have a page; the exact statement and its hypotheses are there:

- Gaussian process limit of randomly initialised wide networks: [Infinitely wide neural networks converge to Gaussian processes](wide-network-training-dynamics/infinitely-wide-networks-are-gaussian-processes.md), for fully connected networks with independent Gaussian weights and biases
- Pruned random networks that approximate a given target network: [Strong lottery ticket theorem: pruning random networks suffices](benign-overfitting-collapse-and-pruning/strong-lottery-ticket-theorem.md), for bias-free ReLU target networks with bounded weights
- Scale invariance under batch normalisation and growth of weight norms: [Batch normalisation of a neuron's pre-activations by the mean and the positive variance of the current batch, with no constant added, is invariant under positive scaling of the weights](batch-normalisation-scale-invariance.md) and [Gradient descent on a differentiable scale-invariant loss does not decrease the Euclidean weight norm](weight-norm-growth-for-scale-invariant-losses.md)
- Neural collapse of minimisers with free last-layer features: [Neural collapse in the unconstrained features model](benign-overfitting-collapse-and-pruning/neural-collapse-in-the-unconstrained-features-model.md), for regularised cross-entropy with balanced classes
- Linear instability of a gradient descent fixed point when an eigenvalue of the Hessian exceeds twice the reciprocal step size: [Gradient descent with a positive step size is unstable at a critical point where the gradient is differentiable and the Hessian has an eigenvalue above twice the reciprocal step size](../supervised-learning/regularized-loss-minimization-and-sgd/nonconvex-optimization-and-landscapes/gradient-descent-instability-above-two-over-step-size.md)

A good expansion replaces this node by pages that each state one result and cite the source they follow. At least these are still missing, in this order:

1. Vanishing gradients and orthogonal initialisation in deep linear networks
2. Every local minimum is global for unconstrained deep linear networks trained by squared error
3. Deep equivariant networks and the characterisation of equivariant linear layers
4. Size-independent generalisation bounds by products of layer norms; a part, a special case or a related result is on [Bartlett–Foster–Telgarsky spectrally normalized margin bound](../generalization-bounds-and-concentration/pac-bayes-bounds/information-theoretic-generalization/spectrally-normalized-margin-bound-for-deep-networks.md)

Search the graph for each of them first, and link a page that states it. Before you remove this node, compare the folder with a graduate textbook or a survey of the subject, and leave a node for each part of the subject that has no page.

## Related topics

- [Transformers and language models](../transformers-and-language-models/README.md)
- [Attention and low-rank adaptation](../attention-and-low-rank-adaptation/README.md)
- [Diffusion and flow-based generative models](../diffusion-and-flow-generative-models/README.md)
- [Generalization bounds and concentration](../generalization-bounds-and-concentration/README.md)
- [Approximation theory](../../../Analysis/approximation-theory/README.md)

## Sources

- Associate Editors of Mathematical Reviews and zbMATH, [*MSC2020-Mathematics Subject Classification System*](https://msc2020.org/MSC_2020.pdf), 2020, code 68T07, for the scope of the subject.
