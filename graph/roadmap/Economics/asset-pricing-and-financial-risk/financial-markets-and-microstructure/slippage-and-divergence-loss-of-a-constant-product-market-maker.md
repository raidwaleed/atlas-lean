# Slippage and divergence loss of a constant-product market maker

A *constant-product market maker* without fees is a pool with reserves $x > 0$ of an asset $X$ and $y > 0$ of an asset $Y$. It accepts a trade exactly when the reserves stay positive and their product $x y$ does not change. Its marginal price of $X$ in units of $Y$ is $y / x$.

1. *Slippage.* A trader who pays $a > 0$ units of $X$ into the pool receives $b = \dfrac{a y}{x + a}$ units of $Y$. The average price $b / a$ is below the marginal price $y / x$ before the trade, by the relative amount

    $$
    1 - \frac{b / a}{y / x} = \frac{a}{x + a} .
    $$

2. *Divergence loss.* Suppose that trades take the reserves from $(x, y)$ to $(x', y')$, let $p = y / x$ and $p' = y' / x'$ be the marginal prices before and after, and let $\rho = p' / p$. At the price $p'$, the value $p' x' + y'$ of the reserves and the value $p' x + y$ of the old reserves, had they been kept, satisfy

    $$
    \frac{p' x' + y'}{p' x + y} = \frac{2 \sqrt{\rho}}{1 + \rho} \le 1 ,
    $$

    with equality if and only if $\rho = 1$.

## Expansion

The first part solves $(x + a)(y - b) = x y$ for $b$. For the second part, $x' y' = x y$ and $y' / x' = p'$ give $x' = x / \sqrt{\rho}$ and $y' = y \sqrt{\rho}$, and the inequality is $(1 - \sqrt{\rho})^2 \ge 0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Angeris, Kao, Chiang, Noyes and Chitra for the constant-product rule, the price of a trade and the return of the liquidity providers, compare the statement with it and give the places.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Angeris, H.-T. Kao, R. Chiang, C. Noyes and T. Chitra, "An analysis of Uniswap markets", arXiv:1911.03380, 2019 (not read; unverified).
