# Loss of minimax weight learning

Let a [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md) have finite sets $S$ of states and $A$ of actions and real transition values $P(s'\mid s,a)$, which need not be nonnegative or sum to $1$. Let $\gamma$ be a real number, and let $\pi(a\mid s)$, $\mu(s)$ and $d(s,a)$ be any real numbers for $s\in S$ and $a\in A$. For $f:S\times A\to\mathbb R$ write $f(s,\pi)=\sum_{a\in A}\pi(a\mid s)\,f(s,a)$. For $w,f:S\times A\to\mathbb R$, the loss of minimax weight learning is

$$
L_{\mathrm w}(w,f)=\sum_{(s,a)\in S\times A}d(s,a)\Big(\gamma\,w(s,a)\sum_{s'\in S}P(s'\mid s,a)\,f(s',\pi)-w(s,a)\,f(s,a)\Big)+(1-\gamma)\sum_{s\in S}\mu(s)\,f(s,\pi).
$$

The function $w$ is called the weight function and $f$ the discriminator.

See [Minimax weight learning](minimax-weight-learning.md) for this loss as an expectation over data, in the setting stated there, and [Sample loss of minimax weight learning](minimax-weight-learning-sample-loss.md) for its version on a sample.

## Sources

- M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy Evaluation*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:9659–9668 (2020). [arXiv:1910.12809v4](https://arxiv.org/abs/1910.12809v4), §4, Eqs. (5)–(10).
