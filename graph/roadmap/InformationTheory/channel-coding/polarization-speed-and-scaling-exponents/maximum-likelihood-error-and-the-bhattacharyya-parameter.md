# Maximum-likelihood error and the Bhattacharyya parameter

Let $W$ be a binary-input channel, that is, two probability mass functions $W(\cdot \mid 0)$ and $W(\cdot \mid 1)$ on any set $\mathcal{Y}$ of outputs, and let $Z(W)$ be its [Bhattacharyya parameter](bhattacharyya-parameter.md). Let $d : \mathcal{Y} \to \{0,1\}$ be a maximum-likelihood decision rule: $W(y \mid x) \le W(y \mid d(y))$ for every input $x$ and every output $y$, with ties broken in any way. Then for each input $x \in \{0,1\}$ the probability that $d$ errs when $x$ is sent satisfies

$$
\sum_{y\,:\, d(y) \ne x} W(y \mid x) \le Z(W).
$$

Hence, when one uniformly random bit is sent over $W$ once, the probability that $d$ errs satisfies

$$
\sum_{x \in \{0,1\}} \tfrac12 \sum_{y\,:\, d(y) \ne x} W(y \mid x) \le Z(W).
$$

See [Bhattacharyya pairwise error bound](../../information-inequalities/hypothesis-testing-hashing-and-typicality/pairwise-error-le.md) for a related inequality on finite alphabets.

## Sources

- Erdal Arikan, "Channel polarization: a method for constructing capacity-achieving codes for symmetric binary-input memoryless channels", IEEE Transactions on Information Theory 55(7) (2009); arXiv:0807.3917.
