# Binary-input memoryless symmetric channels

Let $\mathcal{Y}$ be any set. A *binary-input channel* $W : \{0,1\} \to \mathcal{Y}$ with output alphabet $\mathcal{Y}$ consists of two probability mass functions $W(\cdot \mid 0)$ and $W(\cdot \mid 1)$ on $\mathcal{Y}$: for each input $x \in \{0,1\}$ the masses satisfy $W(y \mid x) \ge 0$ and $\sum_{y \in \mathcal{Y}} W(y \mid x) = 1$. It is *symmetric*, and is then called a *binary-input memoryless symmetric (BMS) channel*, when there is an involution $\pi$ of $\mathcal{Y}$, that is, a map $\pi : \mathcal{Y} \to \mathcal{Y}$ with $\pi(\pi(y)) = y$ for every $y$, such that

$$
W(y \mid 1) = W(\pi(y) \mid 0) \qquad \text{for every } y \in \mathcal{Y}.
$$

See [Symmetric capacity of a binary-input channel](symmetric-capacity-of-a-binary-input-channel.md) and [Bhattacharyya parameter of a binary-input channel](bhattacharyya-parameter.md) for two numbers attached to such a channel, and [Synthesized polar subchannels](synthesized-polar-subchannels.md) for the product law of several uses of it.

## Remarks

The identity is an involution, so a channel with $W(y \mid 0) = W(y \mid 1)$ for every $y$ is symmetric. These remarks are not part of the formal statement.

## Sources

- Erdal Arikan, "Channel polarization: a method for constructing capacity-achieving codes for symmetric binary-input memoryless channels", IEEE Transactions on Information Theory 55(7) (2009); arXiv:0807.3917.
