# Sample loss of minimax Q-function learning

Let $S$ and $A$ be finite sets, let $\gamma$ be a real number, and let $\pi(a\mid s)$ be any real numbers for $s\in S$ and $a\in A$. For $q:S\times A\to\mathbb R$ write $q(s,\pi)=\sum_{a\in A}\pi(a\mid s)\,q(s,a)$. Let $(s_i,a_i,r_i,s'_i)$, for $i=1,\ldots,n$, be tuples with $s_i,s'_i\in S$, $a_i\in A$ and $r_i\in\mathbb R$. For $q,g:S\times A\to\mathbb R$, the sample loss of minimax Q-function learning is

$$
L_{\mathrm q,n}(q,g)=\frac1n\sum_{i=1}^{n}g(s_i,a_i)\big(r_i+\gamma\,q(s'_i,\pi)-q(s_i,a_i)\big),
$$

which is $0$ when $n=0$.

See [Loss of minimax Q-function learning](minimax-q-function-learning-loss.md) for the version with data weights in place of a sample, and [Minimax Q-function learning](minimax-q-function-learning.md) for the estimator that uses this loss.

## Sources

- M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy Evaluation*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:9659–9668 (2020). [arXiv:1910.12809v4](https://arxiv.org/abs/1910.12809v4), §5.
