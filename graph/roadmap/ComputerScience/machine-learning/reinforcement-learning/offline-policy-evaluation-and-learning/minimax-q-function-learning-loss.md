# Loss of minimax Q-function learning

Let a [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md) have finite sets $S$ of states and $A$ of actions, real rewards $r(s,a)$ and real transition values $P(s'\mid s,a)$, which need not be nonnegative or sum to $1$. Let $\gamma$ be a real number, and let $\pi(a\mid s)$ and $d(s,a)$ be any real numbers for $s\in S$ and $a\in A$. For $q:S\times A\to\mathbb R$ write $q(s,\pi)=\sum_{a\in A}\pi(a\mid s)\,q(s,a)$. For $q,g:S\times A\to\mathbb R$, the loss of minimax Q-function learning is

$$
L_{\mathrm q}(q,g)=\sum_{(s,a)\in S\times A}d(s,a)\,g(s,a)\Big(r(s,a)+\gamma\sum_{s'\in S}P(s'\mid s,a)\,q(s',\pi)-q(s,a)\Big).
$$

See [Minimax Q-function learning](minimax-q-function-learning.md) for this loss as an expectation over data, in the setting stated there, and [Sample loss of minimax Q-function learning](minimax-q-function-learning-sample-loss.md) for its version on a sample.

## Sources

- M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy Evaluation*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:9659–9668 (2020). [arXiv:1910.12809v4](https://arxiv.org/abs/1910.12809v4), §5, Eq. (12).
