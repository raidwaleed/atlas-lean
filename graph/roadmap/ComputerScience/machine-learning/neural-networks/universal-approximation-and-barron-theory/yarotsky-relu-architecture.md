# Yarotsky's feedforward ReLU architectures

For a natural number $d$, an *architecture* with $d$ inputs consists of

- a number $D \ge 2$ of layers, called the *depth*;
- for each layer $l \in \{1, \dots, D\}$ a natural number $n_l$ of units, with $n_1 = d$ and $n_D = 1$;
- a set of connections between units, each running from a unit of a layer $k$ to a unit of a layer $l$ with $k \lt l$. For two given units there is at most one connection from the first to the second.

The $d$ units of the first layer are the *input units*, the single unit of the last layer is the *output unit*, and the units of the layers between them are the *hidden units*. The depth counts all layers, including input and output. A hidden unit or the output unit can receive values from any earlier layers, not just the immediately preceding one. A layer between the first and the last may have no units. Real weights are not part of an architecture.

See [Unit values of a feedforward ReLU architecture](relu-architecture-unit-values.md) for the values of the units once weights are assigned.

See [Weight count of a feedforward ReLU architecture](relu-architecture-weight-count.md) for the size measure that counts connections and computation units together.

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, [Neural Networks 94 (2017), 103–114](https://doi.org/10.1016/j.neunet.2017.07.002), read as [arXiv:1610.01145v3](https://arxiv.org/abs/1610.01145v3), §2, Figure 1 and (1), pp. 4–5, and §3.2 before Theorem 1, p. 9.
