# Maximum mutual information of symmetric binary-input channels

Let $W$ be a [symmetric binary-input channel](bhattacharyya-parameter-and-symmetric-capacity.md) whose output alphabet $\mathcal{Y}$ is finite or countably infinite, with every subset of $\mathcal{Y}$ measurable. For a probability law $P$ on the inputs $\{0,1\}$ let $PW(y) = P(0)\,W(y \mid 0) + P(1)\,W(y \mid 1)$ be the law of the output, and let

$$
I(P; W) = \sum_{x \in \{0,1\}}\ \sum_{y \in \mathcal{Y}} P(x)\, W(y \mid x) \ln \frac{P(x)\, W(y \mid x)}{P(x)\, PW(y)}
$$

be the mutual information of input and output in nats, the Kullback–Leibler divergence of the joint law from the product of the input law and the output law; a term with $P(x)\, W(y \mid x) = 0$ counts as $0$. Then

$$
\max_{P} I(P; W) = I(W) \ln 2,
$$

where $P$ runs over all probability laws on $\{0,1\}$ and $I(W)$ is the [symmetric capacity in bits](symmetric-capacity-of-a-binary-input-channel.md). The maximum is attained by some input law.

See [Maximum mutual information of weakly symmetric channels](../capacity-of-bsc-bec-and-symmetric-channels.md) for a result on finite alphabets under another symmetry condition.

## Remarks

The source's claims beyond the statement above. The symmetric capacity $I(W)$ of a symmetric channel equals its Shannon capacity: with logarithms to base $2$ the mutual information is divided by $\ln 2$, and its largest value over the input laws is $I(W)$ bits. These remarks are not part of the formal statement.

## Sources

- Erdal Arikan, "Channel polarization: a method for constructing capacity-achieving codes for symmetric binary-input memoryless channels", IEEE Transactions on Information Theory 55(7) (2009); arXiv:0807.3917.
