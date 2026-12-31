# The characteristic function of a nondegenerate Wiener functional is a Schwartz function

Let $W$ be an isonormal Gaussian process over a separable real Hilbert space $H$, with $\mathbb P$ the probability measure on the completed space it generates, and let $F=(F^1,\ldots,F^n)$ be [Malliavin nondegenerate](malliavin-nondegeneracy.md). Then the [characteristic function](../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md) of the law of $F$,

$$
\varphi_F(\xi)=\mathbb E\bigl[e^{i\langle\xi,F\rangle}\bigr]\qquad(\xi\in\mathbb R^n),
$$

is a [Schwartz function](../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md): it is infinitely differentiable and $\xi^\alpha\partial^\beta\varphi_F(\xi)$ is bounded on $\mathbb R^n$ for all multi-indices $\alpha,\beta$.

## Depends on

- [Malliavin covariance and nondegeneracy](malliavin-nondegeneracy.md)
- [Characteristic function of a measure](../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Schwartz functions and their seminorm topology](../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): each $F^i$ lies in $\mathbb D^{1,p}\subseteq L^p$ for every finite $p$. For a monomial $F^\gamma$, the $\xi$-derivative of $\xi\mapsto F^\gamma e^{i\langle\xi,F\rangle}$ is the linear map $h\mapsto i\langle h,F\rangle F^\gamma e^{i\langle\xi,F\rangle}$, whose operator norm is at most $|F|^{|\gamma|+1}$, an integrable bound independent of $\xi$; so by induction $\varphi_F$ is infinitely differentiable with $\partial^\beta\varphi_F(\xi)=\mathbb E[(iF)^\beta e^{i\langle\xi,F\rangle}]$. For the empty list of indices this gives directly $|\partial^\beta\varphi_F(\xi)|\le\mathbb E|F^\beta|\le\mathbb E|F|^{|\beta|}<\infty$.
- Products of elements of $\mathbb D^\infty$ lie in $\mathbb D^\infty$: for smooth cylindrical $G,K$ the Leibniz rule gives $D^k(GK)$ as a sum of binomial terms $D^jG\otimes D^{k-j}K$, so by Hölder's inequality $\lVert GK\rVert_{k,p}\le C\lVert G\rVert_{k,2p}\lVert K\rVert_{k,2p}$; approximating $G,K\in\mathbb D^\infty$ by smooth cylindrical functionals in $\mathbb D^{k,2p}$, the products converge in $\mathbb D^{k,p}$ and, $D^k$ being closable, $GK\in\mathbb D^{k,p}$ for all $k,p$. Hence $F^\beta=\prod_i(F^i)^{\beta_i}\in\mathbb D^\infty$ (plain text).
- [Iterated integration by parts for a nondegenerate Wiener functional](iterated-malliavin-integration-by-parts.md): applied with $G=F^\beta$ and a list $\alpha$ of indices to the real test functions $x\mapsto\cos\langle\xi,x\rangle$ and $x\mapsto\sin\langle\xi,x\rangle$, which are bounded with bounded derivatives; combining the two, $i^r\xi_{i_1}\cdots\xi_{i_r}\,\mathbb E[e^{i\langle\xi,F\rangle}F^\beta]=\mathbb E[e^{i\langle\xi,F\rangle}H_\alpha(F,F^\beta)]$, so $|\xi_{i_1}\cdots\xi_{i_r}\,\partial^\beta\varphi_F(\xi)|\le\mathbb E|H_\alpha(F,F^\beta)|<\infty$, as $H_\alpha(F,F^\beta)\in\mathbb D^\infty\subseteq L^1$.

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
