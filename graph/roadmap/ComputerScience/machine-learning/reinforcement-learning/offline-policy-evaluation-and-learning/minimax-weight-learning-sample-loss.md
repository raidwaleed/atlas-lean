# Sample loss of minimax weight learning

Let $S$ and $A$ be finite sets, let $\gamma$ be a real number, and let $\pi(a\mid s)$ and $\mu(s)$ be any real numbers for $s\in S$ and $a\in A$. For $f:S\times A\to\mathbb R$ write $f(s,\pi)=\sum_{a\in A}\pi(a\mid s)\,f(s,a)$. Let $(s_i,a_i,r_i,s'_i)$, for $i=1,\ldots,n$, be tuples with $s_i,s'_i\in S$, $a_i\in A$ and $r_i\in\mathbb R$. For $w,f:S\times A\to\mathbb R$, the sample loss of minimax weight learning is

$$
L_{\mathrm w,n}(w,f)=\frac1n\sum_{i=1}^{n}\big(\gamma\,w(s_i,a_i)\,f(s'_i,\pi)-w(s_i,a_i)\,f(s_i,a_i)\big)+(1-\gamma)\sum_{s\in S}\mu(s)\,f(s,\pi),
$$

where the first term is $0$ when $n=0$.

See [Loss of minimax weight learning](minimax-weight-learning-loss.md) for the version with data weights in place of a sample, and [Minimax weight learning](minimax-weight-learning.md) for the estimator that uses this loss.

## Sources

- M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy Evaluation*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:9659–9668 (2020). [arXiv:1910.12809v4](https://arxiv.org/abs/1910.12809v4), §4.
