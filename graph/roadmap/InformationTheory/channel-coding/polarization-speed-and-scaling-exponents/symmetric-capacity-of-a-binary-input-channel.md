# Symmetric capacity of a binary-input channel

Let $W$ be a binary-input channel, that is, two probability mass functions $W(\cdot \mid 0)$ and $W(\cdot \mid 1)$ on a set $\mathcal{Y}$ of outputs, which may be any set. The *symmetric capacity* of $W$, in bits, is

$$
I(W) = \sum_{y \in \mathcal{Y}}\ \sum_{x \in \{0,1\}} \tfrac12\, W(y \mid x) \log_2 \frac{W(y \mid x)}{\tfrac12 W(y \mid 0) + \tfrac12 W(y \mid 1)},
$$

where a term with $W(y \mid x) = 0$ counts as $0$, also when the denominator is $0$. The channel need not be symmetric.

See [Binary-input memoryless symmetric channels](bhattacharyya-parameter-and-symmetric-capacity.md) for the symmetry condition, [Maximum mutual information of symmetric binary-input channels](maximum-mutual-information-of-symmetric-binary-input-channels.md) for the relation with the capacity of a symmetric channel, and [Symmetric Capacity](../binary-polar-transform/symmetric-capacity.md) for the mutual information in bits under a uniform input when $\mathcal{Y}$ is finite.

## Remarks

The sum over $y$ converges absolutely: with $m(y) = \tfrac12 W(y \mid 0) + \tfrac12 W(y \mid 1)$, every term with $W(y \mid x) > 0$ satisfies $\bigl|W(y \mid x) \ln (W(y \mid x)/m(y))\bigr| \le W(y \mid x) \ln 2 + m(y)$.

If $W(y \mid 0) = W(y \mid 1)$ for every $y$, then $I(W) = 0$. If $W(y \mid 0)\, W(y \mid 1) = 0$ for every $y$, then $I(W) = 1$. These remarks are not part of the formal statement.

## Sources

- Erdal Arikan, "Channel polarization: a method for constructing capacity-achieving codes for symmetric binary-input memoryless channels", IEEE Transactions on Information Theory 55(7) (2009); arXiv:0807.3917.
