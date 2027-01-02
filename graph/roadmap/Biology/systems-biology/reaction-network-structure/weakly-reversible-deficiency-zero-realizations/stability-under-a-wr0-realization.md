# Stability of equilibria under a weakly reversible deficiency-zero realization

Let $N$ be a [reaction network](../../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/real-exponent-network.md) with $n$ species and finitely many reactions $y_r \to y'_r$ between complexes in $\mathbb{R}^n$. Let $G$ be a [weakly reversible deficiency-zero E-graph](weakly-reversible-deficiency-zero-e-graph.md) in $\mathbb{R}^n$ such that $N$ is [realizable by](realizability-of-a-reaction-network-by-another.md) $G$, and let $H_G$ be the span of the vectors $y' - y$ for the edges from $y$ to $y'$ of $G$. Let $\kappa_r > 0$ be rate constants on $N$, let

$$
f(x) = \sum_r \kappa_r\, x^{y_r} (y'_r - y_r), \qquad x^y = \prod_{i=1}^n x_i^{y_i} \text{ with real exponents,}
$$

and let $x^\star \in \mathbb{R}^n_{>0}$ satisfy $f(x^\star) = 0$. By a *positive solution* we mean a function $x : \mathbb{R} \to \mathbb{R}^n$ such that for every $t \ge 0$ all coordinates of $x(t)$ are positive and $x$ has the two-sided derivative $\dot x(t) = f(x(t))$. With the maximum norm on $\mathbb{R}^n$, the point $x^\star$ is locally asymptotically stable relative to $x^\star + H_G$ in the following sense:

1. there is $\eta > 0$ such that for every $z \in x^\star + H_G$ with $\|z - x^\star\| < \eta$ there is a positive solution with $x(0) = z$;
2. for every $\varepsilon > 0$ there is $\eta > 0$ such that every positive solution with $x(0) \in x^\star + H_G$ and $\|x(0) - x^\star\| < \eta$ satisfies $\|x(t) - x^\star\| < \varepsilon$ for all $t \ge 0$;
3. there is $\eta > 0$ such that every positive solution with $x(0) \in x^\star + H_G$ and $\|x(0) - x^\star\| < \eta$ converges to $x^\star$ as $t \to \infty$.

See [Positive equilibria of a network realized by a weakly reversible deficiency-zero network](equilibria-under-a-wr0-realization.md) for the existence and uniqueness of $x^\star$ in each class.

## Sources

- N. Buxton, G. Craciun, A. Deshpande, C. Pantea, "Weakly reversible deficiency zero realizations of reaction networks", *Journal of Nonlinear Science* 35(5) (2025), 104, Sections 1 and 6 and Theorem 2.4, <https://doi.org/10.1007/s00332-025-10200-4> (preprint arXiv:2502.17461).

## Related topics

- [Deficiency-zero theorem, local asymptotic stability](../complex-balancing-and-the-deficiency-zero-theore/stability-composition/local-asymptotic-stability.md): for networks with complexes in $\mathbb{N}^S$ that are themselves weakly reversible of deficiency zero.
