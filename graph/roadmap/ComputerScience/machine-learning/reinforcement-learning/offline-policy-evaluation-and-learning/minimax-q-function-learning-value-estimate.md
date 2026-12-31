# Value estimate of minimax Q-function learning

Let $S$ and $A$ be finite sets, let $\gamma$ be a real number, and let $\pi(a\mid s)$ and $\mu(s)$ be any real numbers for $s\in S$ and $a\in A$. For $q:S\times A\to\mathbb R$ write $q(s,\pi)=\sum_{a\in A}\pi(a\mid s)\,q(s,a)$. The value estimate of minimax Q-function learning for $q$ is

$$
R_{\mathrm q}[q]=(1-\gamma)\sum_{s\in S}\mu(s)\,q(s,\pi).
$$

See [Minimax Q-function learning](minimax-q-function-learning.md) for the estimator whose function $q$ is inserted here, and [Value estimate of minimax weight learning](minimax-weight-learning-value-estimate.md) for the estimate from a weight function.

## Sources

- M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy Evaluation*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:9659–9668 (2020). [arXiv:1910.12809v4](https://arxiv.org/abs/1910.12809v4), §5.
