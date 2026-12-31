# Supply in a hedonic market

In a [hedonic market](hedonic-market.md) with producer types $Y$, producer cost $v$ and qualities $Z_0$, let $Z=Z_0\cup\{\emptyset_d,\emptyset_s\}$, where $\emptyset_d$ (a consumer stays out) and $\emptyset_s$ (a producer stays out) are two different points outside $Z_0$. Put $v(y, \emptyset_s) = 0$ and $v(y, \emptyset_d) = 1$ for every $y \in Y$. Let $p : Z \to \mathbb{R}$ be a [price system](price-system-demand-and-supply.md). For $y \in Y$, producers of type $y$ *supply* the set

$$
S(y) = \operatorname{arg\,min}_{z \in Z} \bigl(v(y, z) - p(z)\bigr)
$$

of all $z \in Z$ such that $v(y, z) - p(z) \le v(y, z') - p(z')$ for every $z' \in Z$.

See [Demand in a hedonic market](demand-in-a-hedonic-market.md) for the choices of consumers, and [Supply distributions in a hedonic market](supply-distributions.md) for measures carried by the graph of $S$.

## Sources

- I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with multidimensional types", *Economic Theory* 42:275–315, 2010, <https://doi.org/10.1007/s00199-008-0427-8>: Section 2.3, Definition 3, with the extensions (2) and (3) of Section 2.2.
