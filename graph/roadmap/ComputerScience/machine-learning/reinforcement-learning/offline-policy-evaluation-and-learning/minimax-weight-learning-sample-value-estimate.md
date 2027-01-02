# Sample value estimate of minimax weight learning

Let $S$ and $A$ be finite sets, and let $(s_i,a_i,r_i,s'_i)$, for $i=1,\ldots,n$, be tuples with $s_i,s'_i\in S$, $a_i\in A$ and $r_i\in\mathbb R$. The sample value estimate of minimax weight learning for a weight function $w:S\times A\to\mathbb R$ is

$$
R_{\mathrm w,n}[w]=\frac1n\sum_{i=1}^{n}w(s_i,a_i)\,r_i,
$$

which is $0$ when $n=0$.

See [Value estimate of minimax weight learning](minimax-weight-learning-value-estimate.md) for the version with data weights in place of a sample, and [Minimax weight learning](minimax-weight-learning.md) for the estimator whose weight function is inserted here.

## Sources

- M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy Evaluation*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:9659–9668 (2020). [arXiv:1910.12809v4](https://arxiv.org/abs/1910.12809v4), §4.
