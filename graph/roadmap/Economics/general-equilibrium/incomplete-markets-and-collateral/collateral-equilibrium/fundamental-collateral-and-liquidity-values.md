# Fundamental value of a collateralized security

Consider a collateral equilibrium of an [economy with collateralized securities](economy-with-collateralized-securities.md), with commodity prices $p$, security prices $q$ and plans $(x^i, \varphi^i, \psi^i)$, and a consumer $i$ whose plan is [financially interior](financially-interior-plan.md).

- *Marginal utility of income in a state.* For a state $s \ge 1$ and a commodity $k$ let $MU^i_{sk} = \partial u_i(x^i)/\partial x_{sk}$. The marginal utility of income in state $s$ is $\mu^i_s = MU^i_{s\ell}/p_{s\ell}$ for a commodity $\ell$ with $x^i_{s\ell} > 0$.
- *Marginal utility of income at date 0.* The marginal utility of the date-$0$ good $0k$ is

    $$
    MU^i_{0k} = \frac{\partial u_i(x^i)}{\partial x_{0k}} + \sum_{s=1}^S \mu^i_s\, p_s \cdot F_s(\delta_{0k}),
    $$

    where $\delta_{0k}$ is one unit of commodity $k$ at date $0$. The marginal utility of income at date $0$ is $\mu^i_0 = MU^i_{0\ell}/p_{0\ell}$ for a commodity $\ell$ with $x^i_{0\ell} > \operatorname{Coll}(\psi^i)_\ell$.
- *Marginal utility of a security.* For a security $(A^j, c^j)$ of the economy it is

    $$
    MU^i_{(A^j, c^j)} = \sum_{s=1}^S \mu^i_s \operatorname{Del}((A^j, c^j), s, p).
    $$

The *fundamental value* of the security $(A^j, c^j)$ to consumer $i$ is

$$
FV^i_{(A^j, c^j)} = \frac{MU^i_{(A^j, c^j)}}{\mu^i_0},
$$

read as $0$ if $\mu^i_0 = 0$.

See [Fundamental value of a date-0 bundle](fundamental-value-of-a-date-0-bundle.md) and [Liquidity value of a collateralized security](liquidity-value-of-a-collateralized-security.md).

## Remarks

The source states that the definitions of $\mu^i_s$ and $\mu^i_0$ do not depend on the commodity $\ell$ chosen. This follows from the consumer's first-order conditions at an optimum.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 4, the definitions of marginal utilities and of the fundamental value of a security, after Fostel and Geanakoplos (2008), pp. 457–458.
