# Value estimate of minimax weight learning

Let a [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md) have finite sets $S$ of states and $A$ of actions and real rewards $r(s,a)$, and let $d(s,a)$ be any real numbers for $s\in S$ and $a\in A$. The value estimate of minimax weight learning for a weight function $w:S\times A\to\mathbb R$ is

$$
R_{\mathrm w}[w]=\sum_{(s,a)\in S\times A}d(s,a)\,w(s,a)\,r(s,a).
$$

See [Minimax weight learning](minimax-weight-learning.md) for this estimate as an expectation over data, in the setting stated there, and [Sample value estimate of minimax weight learning](minimax-weight-learning-sample-value-estimate.md) for its version on a sample.

## Sources

- M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy Evaluation*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:9659–9668 (2020). [arXiv:1910.12809v4](https://arxiv.org/abs/1910.12809v4), §4.
