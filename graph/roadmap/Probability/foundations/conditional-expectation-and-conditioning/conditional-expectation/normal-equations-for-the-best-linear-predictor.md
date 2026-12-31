# Normal equations for the best linear predictor

Let $X$ and $Y$ be [square-integrable](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) real random variables on one probability space, with [variance](../../../moments/variances-and-covariances/variance-of-a-real-random-variable.md) $\operatorname{Var}(X) > 0$. A linear predictor of $Y$ from $X$ here includes an intercept: it is $a + bX$ with real $a, b$. Write $R = Y - a - bX$.

The pair $(a, b)$ minimizes $E[(Y - u - vX)^2]$ over all real $u, v$ if and only if it solves the two normal equations

$$
E[R] = 0, \qquad E[RX] = 0 .
$$

Exactly one pair $(a, b)$ of real numbers solves them.

See [Population least-squares slope and intercept](../../../linear-models-multivariate/ordinary-least-squares/is-min-on-population-least-squares-iff.md) for the formulas of the minimizing pair; there $X$ is the response and $Y$ the predictor.

## Proof sketch

Write $L(u, v) = E[(Y - u - vX)^2]$ and fix a pair $(a, b)$ with $R = Y - a - bX$. All products of two of the variables $1, X, Y$ are integrable. For real $s, t$,

$$
L(a - s, b - t) = E[(R + s + tX)^2] = E[R^2] + 2s\,E[R] + 2t\,E[RX] + E[(s + tX)^2] .
$$

If $E[R] = 0$ and $E[RX] = 0$, then $L(a - s, b - t) \ge E[R^2] = L(a, b)$ for all $s, t$. Conversely, let $(a, b)$ minimize $L$. With $t = 0$ we get $2s\,E[R] + s^2 \ge 0$ for every real $s$, so $E[R] = 0$. With $s = 0$ we get $2t\,E[RX] + t^2 E[X^2] \ge 0$ for every real $t$, so $E[RX] = 0$.

The equation $E[R] = 0$ says $a = E[Y] - b\,E[X]$. When it holds, $E[RX] = E[RX] - E[R]\,E[X]$ is the [covariance](../../../moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md) of $R$ and $X$, that is, $\operatorname{Cov}(X, Y) - b \operatorname{Var}(X)$. Since $\operatorname{Var}(X) > 0$, the two equations hold exactly for $b = \operatorname{Cov}(X, Y) / \operatorname{Var}(X)$ and $a = E[Y] - b\,E[X]$.

## Sources

The scalar normal-equation characterization is derived here.
