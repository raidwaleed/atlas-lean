# Bhattacharyya parameter of a binary-input channel

Let $W$ be a binary-input channel, that is, two probability mass functions $W(\cdot \mid 0)$ and $W(\cdot \mid 1)$ on a set $\mathcal{Y}$ of outputs, which may be any set. The *Bhattacharyya parameter* of $W$ is

$$
Z(W) = \sum_{y \in \mathcal{Y}} \sqrt{W(y \mid 0)\, W(y \mid 1)} .
$$

The channel need not be symmetric.

See [Bounds on the Bhattacharyya parameter](bounds-on-the-bhattacharyya-parameter.md) for its range, [Maximum-likelihood error and the Bhattacharyya parameter](maximum-likelihood-error-and-the-bhattacharyya-parameter.md) for its use in decoding, [Binary-input memoryless symmetric channels](bhattacharyya-parameter-and-symmetric-capacity.md) for the symmetry condition, and [The Bhattacharyya coefficient](../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-and-couplings-on-finite-spaces/bhattacharyya-coeff.md) for the same sum formed from two real functions on a finite set.

## Remarks

If $W(y \mid 0) = W(y \mid 1)$ for every $y$, then $Z(W) = 1$. The sum has nonnegative terms, so $Z(W) = 0$ if and only if $W(y \mid 0)\, W(y \mid 1) = 0$ for every $y$. These remarks are not part of the formal statement.

## Sources

- Erdal Arikan, "Channel polarization: a method for constructing capacity-achieving codes for symmetric binary-input memoryless channels", IEEE Transactions on Information Theory 55(7) (2009); arXiv:0807.3917.
