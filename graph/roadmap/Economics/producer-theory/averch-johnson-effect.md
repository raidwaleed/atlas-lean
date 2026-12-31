# Averch–Johnson effect for a firm with a concave revenue function

A firm uses capital $K > 0$ and labour $L > 0$. Its revenue is $R(K, L) = \rho(f(K, L))$, where the production function $f : (0, \infty)^2 \to \mathbb{R}$ is continuously differentiable with $\partial f / \partial K > 0$ and $\partial f / \partial L > 0$, and $\rho$ is a continuously differentiable real function on an open interval that contains all values of $f$. Suppose that $R$ is concave and nonnegative on $(0, \infty)^2$. The price of capital is $r > 0$, the wage is $w > 0$, and the profit is

$$\Pi(K, L) = R(K, L) - rK - wL.$$

A regulator allows the firm a rate of return $s > r$ on its capital: the firm may choose only pairs $(K, L)$ in $(0, \infty)^2$ with

$$R(K, L) - wL \le sK.$$

Let $(K^*, L^*)$ maximise $\Pi$ over the pairs that the regulator allows, and suppose that it does not maximise $\Pi$ over the whole of $(0, \infty)^2$. Then the constraint holds with equality at $(K^*, L^*)$, and at this point

$$\frac{\partial f / \partial K}{\partial f / \partial L} < \frac{r}{w}.$$

Moreover, there is a pair $(K, L)$ in $(0, \infty)^2$ with $K < K^*$, $f(K, L) = f(K^*, L^*)$ and $rK + wL < rK^* + wL^*$: the firm does not produce its output at the least cost, and a cheaper way to produce it uses less capital.

## Expansion

If the constraint were strict at $(K^*, L^*)$, this point would be a local maximiser of the concave function $\Pi$, and so a maximiser over the whole of $(0, \infty)^2$, against the assumption. Where the constraint is an equality, the profit is $(s - r)K$. If the marginal revenue of labour differed from $w$ at $(K^*, L^*)$, one could move along the constraint to a larger $K$, which would raise the profit; so $\partial R / \partial L = w$. Since $R$ is concave and nonnegative, $K^* \, \partial R / \partial K + L^* \, \partial R / \partial L \le R$, which gives $\partial R / \partial K \le s$, and equality would make the constraint hold everywhere. So a little more capital alone is allowed, and as it does not raise the profit, $\partial R / \partial K \le r$; equality would make $(K^*, L^*)$ a maximiser without regulation. Dividing the two marginal revenues gives the inequality, and moving along the curve on which $f$ is constant gives the cheaper pair. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Averch and Johnson for the comparison of the marginal rate of substitution of a regulated firm with the ratio of the factor prices, compare the statement and its assumptions with it and give the place.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [First-order condition for convexity](../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md), applied to $-R$
- [Stationary points of convex functions are global minimizers](../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-of-has-fderiv-at-eq-zero.md), applied to $-\Pi$
- [A convex local minimum is global](../../Analysis/convex-analysis-and-variations/convex-functions/local-and-global-extrema-of-convex-functions/a-convex-local-minimum-is-global.md), applied to $-\Pi$

## Sources

- H. Averch and L. L. Johnson, *Behavior of the firm under regulatory constraint*, American Economic Review 52 (1962), 1052–1069 (not read; unverified).
