# Financially interior plan

In an [economy with collateralized securities](economy-with-collateralized-securities.md), consider a plan $(x, \varphi, \psi)$ of a consumer with utility $u$, with consumption $x$, security purchases $\varphi$ and security sales $\psi$. The plan is *financially interior* if

- at every spot $s = 0, 1, \dots, S$ the bundle $x_s$ is nonnegative and not zero;
- $x_0 \ge \operatorname{Coll}(\psi)$ in every coordinate, and $x_0 \ne \operatorname{Coll}(\psi)$, where $\operatorname{Coll}(\psi) = \sum_j \psi_j c^j$ is the collateral that the sales require;
- $u$ is defined and continuously differentiable on a neighborhood of $x$ in $\mathbb{R}^{L(1+S)}$.

See [Fundamental value of a collateralized security](fundamental-collateral-and-liquidity-values.md).

## Remarks

If $u$ is given only on the consumption set $\mathbb{R}^{L(1+S)}_+$ and a coordinate of $x$ is $0$, the third condition is asked of an extension of $u$ to a neighborhood of $x$.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 4, the maintained assumptions (a)–(c), pp. 456–457.
