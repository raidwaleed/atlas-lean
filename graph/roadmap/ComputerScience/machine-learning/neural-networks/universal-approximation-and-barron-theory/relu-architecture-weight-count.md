# Weight count of a feedforward ReLU architecture

The *computation units* of an [architecture](yarotsky-relu-architecture.md) are its hidden units and its output unit, that is, the units outside the first layer. The *weight count* of the architecture is the number of its connections plus the number of its computation units, irrespective of the values that are assigned to weights and biases.

See [Unit values of a feedforward ReLU architecture](relu-architecture-unit-values.md) for the role of the weights and biases.

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, [Neural Networks 94 (2017), 103–114](https://doi.org/10.1016/j.neunet.2017.07.002), [arXiv:1610.01145v3](https://arxiv.org/abs/1610.01145v3), §2 and Figure 1, pp. 4–5.
