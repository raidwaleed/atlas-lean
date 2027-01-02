# Heat kernel of the square of a Dirac operator and its small-time expansion

Let $(M, g)$ be a closed Riemannian manifold of dimension $n \ge 1$ and let $D$ be the [Dirac operator](atiyah-singer-dirac-operator.md) of a complex Dirac bundle $(S, c, \langle\cdot,\cdot\rangle_S, \nabla^S)$, with a Hilbert basis $(\psi_k)$ of $L^2(M, S)$ of smooth eigensections, $D\psi_k = \lambda_k \psi_k$ ([discrete spectrum](dirac-domains-and-spectrum/closed-dirac-spectrum.md)). For $t > 0$ the heat operator $e^{-tD^2}$ is the bounded operator with $e^{-tD^2}\psi_k = e^{-t\lambda_k^2}\psi_k$.

1. **Smooth kernel and trace.** There is a smooth section $k$ over $(0, \infty) \times M \times M$, with $k_t(x, y) \in \operatorname{Hom}(S_y, S_x)$, such that $(e^{-tD^2}\psi)(x) = \int_M k_t(x, y)\, \psi(y)\, d\mathrm{vol}_g(y)$ for every $\psi \in L^2(M, S)$. For each $t > 0$ the operator $e^{-tD^2}$ is trace class, and $\operatorname{Tr} e^{-tD^2} = \sum_k e^{-t\lambda_k^2} = \int_M \operatorname{tr} k_t(x, x)\, d\mathrm{vol}_g(x)$.
2. **Small-time expansion on the diagonal.** There are smooth sections $a_j$ of $\operatorname{End}(S)$, $j \ge 0$, with $a_0 = \mathrm{id}$, such that for every $N \ge 0$ there is a constant $C_N$ with

    $$
    \Bigl| k_t(x, x) - (4\pi t)^{-n/2} \sum_{j=0}^{N} t^j a_j(x) \Bigr| \le C_N\, t^{N + 1 - n/2}
    \qquad (0 < t \le 1,\ x \in M).
    $$

    Each $a_j(x)$ is determined by the jets at $x$ of the metric and of the coefficients of $D^2$.

## Depends on

- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)
- [Discrete spectrum of a closed-manifold Dirac operator](dirac-domains-and-spectrum/closed-dirac-spectrum.md)

## Proof depends on

- [Generalized Bochner–Weitzenböck identity for Dirac bundles](generalized-bochner-weitzenbock-for-dirac-bundles.md)
- [Discrete spectrum of a closed-manifold Dirac operator](dirac-domains-and-spectrum/closed-dirac-spectrum.md)
- [Elliptic Sobolev regularity and a priori estimates](../../../../Analysis/operator-theory/elliptic-pseudodifferential-operators/global-elliptic-sobolev-regularity.md)
- [Embedding of $H^s(\mathbb R^n)$ into $C_\infty^k(\mathbb R^n)$](../../../../Analysis/function-spaces/fourier-sobolev-spaces/embedding-into-classical-functions-vanishing-at-infinity.md)
- [The differential at zero and normal neighbourhoods](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/normal-coordinates/differential-at-zero.md)

## Expansion

A good expansion first compares the statement with the treatment of heat kernels in Berline, Getzler and Vergne and gives the exact theorems and pages. It then states on separate pages: polynomial growth of the eigenvalues $\lambda_k^2$ and polynomial bounds for the derivatives of $\psi_k$, which give the smooth kernel and the trace; the transport equations for the coefficients $a_j$ in normal coordinates; and the comparison, by Duhamel's formula, of the truncated expansion with the true kernel, uniformly on $M$.

## Sources

- The main result is derived here.
- N. Berline, E. Getzler and M. Vergne, [*Heat Kernels and Dirac Operators*](https://doi.org/10.1007/978-3-642-58088-8), Springer, 1992, Chapter 2 (not read; unverified), for background on heat kernels of generalized Laplacians.
