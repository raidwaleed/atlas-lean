# Moving from Nash to efficient emissions can make a country worse off without transfers

There are $n \ge 2$ countries. Country $i$ chooses emissions $x_i$ in a nonempty open interval $U_i$ of real numbers and gets the benefit $B_i(x_i)$, where $B_i$ is differentiable on $U_i$ with a strictly decreasing derivative $B_i'$ there. Global emissions $X = \sum_i x_i$ cause country $i$ the damage $\alpha_iX$, with $\alpha_i > 0$. So country $i$'s [net benefit](../net-benefit.md) at the emissions $x$ is $B_i(x_i) - \alpha_iX$, and the [aggregate surplus](../surplus.md) is the sum of the net benefits of all countries. Write $X_{-i} = \sum_{j \neq i} x_j$ for the emissions of the countries other than $i$.

Let $x^\ast$ be efficient emissions: $x_i^\ast \in U_i$ for every $i$, and $x^\ast$ maximizes the aggregate surplus among all emissions $x$ with $x_i \in U_i$ for every $i$. Let $\hat x$ be a Nash equilibrium, in pure strategies, of the [emissions game](../emissions-game.md), in which each country $i$ chooses its emissions in $U_i$ and receives its net benefit. Both are assumed to exist. Let $v_i^\ast = B_i(x_i^\ast) - \alpha_iX^\ast$ and $\hat v_i = B_i(\hat x_i) - \alpha_i\hat X$ be country $i$'s net benefits at $x^\ast$ and at $\hat x$.

**Theorem.**

1. *(Decomposition.)* For every $i$,

    $$
    v_i^\ast - \hat v_i = \alpha_i\big(\hat X_{-i} - X_{-i}^\ast\big) + \Big(\alpha_i(\hat x_i - x_i^\ast) - \int_{x_i^\ast}^{\hat x_i}B_i'(z)\, dz\Big).
    $$

    The first term is positive and the second is negative.

2. *(Identical countries.)* If all countries have the same benefit $B$, the same $\alpha$ and the same interval $U$ of emissions, then all of them emit the same amount $x^\ast$ at the efficient emissions and the same amount $\hat x$ in the Nash equilibrium, and the change in net benefit of each country is

    $$
    v^\ast - \hat v = \alpha n(\hat x - x^\ast) - \int_{x^\ast}^{\hat x}B'(z)\, dz > 0.
    $$

3. *(Transfers.)* In general $\sum_i(v_i^\ast - \hat v_i) > 0$, and there are transfers $\tau_1, \dots, \tau_n$ with $\sum_i\tau_i = 0$ and $v_i^\ast - \hat v_i + \tau_i > 0$ for every $i$.

4. *(A country that loses.)* Take two countries with $U_1 = U_2 = (0, \infty)$, benefits $B_1(x) = 6\log x$ and $B_2(x) = 12\log x$, and marginal damages $\alpha_1 = 1$ and $\alpha_2 = 2$. Then $\hat x = (6, 6)$ is a Nash equilibrium, $x^\ast = (2, 4)$ are efficient emissions, and

    $$
    v_1^\ast - \hat v_1 = 6(1 - \log 3) < 0, \qquad v_2^\ast - \hat v_2 = 12\big(1 - \log\tfrac32\big) > 0.
    $$

See [Global and domestic social costs of carbon in efficient and Nash emissions](global-and-domestic-social-costs-of-carbon-in-efficient-and-nash-emissions.md) for the conditions on the marginal benefits that characterize $x^\ast$ and $\hat x$.

## Remarks

In part 2 it is enough that the intervals $U_i$ have a common point, with the same $B$ and $\alpha$: the amounts are then equal and lie in the intersection of the intervals, to which part 2 applies. This is not part of the formal statement.

The source's claims beyond the statement above. The sign of the total in part 1 can go either way for heterogeneous countries; part 4 gives an example.

Parts 1 to 3 are the source's equations (5)–(8) and its observation on transfers. The source's simulation with fifteen regions (Figure 2) is not restated here.

## Proof sketch

(outline; not compared with the source's proof)

*Part 1.*

$$
v_i^\ast - \hat v_i = \alpha_i(\hat X - X^\ast) - \big(B_i(\hat x_i) - B_i(x_i^\ast)\big),
$$

and $\hat X - X^\ast = (\hat X_{-i} - X_{-i}^\ast) + (\hat x_i - x_i^\ast)$. The first term is positive since $\hat x_j > x_j^\ast$ for every $j$. On $(x_i^\ast, \hat x_i)$, $B_i'(z) > B_i'(\hat x_i) = \alpha_i$ by strict concavity, so the bracket is negative.

*Part 2.* By symmetry, $\hat X - X^\ast = n(\hat x - x^\ast)$, and $B'(z) < B'(x^\ast) = \alpha n$ on $(x^\ast, \hat x)$. So the integral is less than $\alpha n(\hat x - x^\ast)$.

*Part 3.* $x^\ast$ uniquely maximizes the aggregate surplus $\sum_iv_i$, and $\hat x \neq x^\ast$, so $G = \sum_i(v_i^\ast - \hat v_i) > 0$. Take $\tau_i = G/n - (v_i^\ast - \hat v_i)$.

## Sources

- M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the Association of Environmental and Resource Economists* 5(3):673–694, 2018, <https://doi.org/10.1086/697241>; version of record (author-hosted copy of the published article): equations (5)–(8) and the transfer argument, printed pp. 679–681.
