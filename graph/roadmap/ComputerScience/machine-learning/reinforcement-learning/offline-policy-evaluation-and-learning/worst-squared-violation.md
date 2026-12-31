# Worst squared violation over a class of discriminators

Let $L:X\times Y\to\mathbb R$ be a function on the product of two sets, called the loss, and let $\mathcal F$ be a subset of $Y$, whose elements are called discriminators. The worst squared violation of $x\in X$ over $\mathcal F$ is

$$
\sup_{f\in\mathcal F}L(x,f)^2\in[0,\infty],
$$

which can be $\infty$, and which is $0$ when $\mathcal F$ is empty.

See [Minimax weight learning](minimax-weight-learning.md) and [Minimax Q-function learning](minimax-q-function-learning.md) for estimators that minimize this quantity for two particular losses.

## Sources

- M. Uehara, J. Huang and N. Jiang, *Minimax Weight and Q-Function Learning for Off-Policy Evaluation*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119:9659–9668 (2020). [arXiv:1910.12809v4](https://arxiv.org/abs/1910.12809v4), §4 and §5.
